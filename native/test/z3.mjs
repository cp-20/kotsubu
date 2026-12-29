// The solver z3 for the proofs: terms, and questions about them.
//
// This is the npm package z3-solver, which has z3 as WebAssembly. Its own interface answers later, in promises, but
// symbolic.mjs asks in the middle of what it does. So this calls the functions of z3 directly.
//
// The names are those of z3's interface for Python, as its manuals and many examples use them. JavaScript has no
// operators for objects. So terms have methods for them, whose numbers have a sign like those of the operators there:
//
//   a.add(b)  a.sub(b)  a.mul(b)  a.div(b)  a.neg()    a + b   a - b   a * b   a / b   -a
//   a.and(b)  a.or(b)   a.xor(b)  a.not()              a & b   a | b   a ^ b   ~a
//   a.shl(b)  a.shr(b)                                 a << b  a >> b
//   a.eq(b)   a.ne(b)   a.lt(b)   a.le(b)   ...        a == b  a != b  a < b   a <= b
//
// An operand can also be a number or a BigInt. Numbers with a fraction, or too large for one, are refused.
//
// The same term is always the same object, so === compares terms. All of them live until forget().
import { readFileSync } from "node:fs";
import { createRequire } from "node:module";

const load = createRequire(import.meta.url);

// The functions of the module itself. Those that the package has around them check their arguments each time.
let z3;
const { HEAPU8, HEAPU32, UTF8ToString, PThread } = await load("z3-solver/build/z3-built.js")({
    async instantiateWasm(imports, ready) {
        const { instance, module } = await WebAssembly.instantiate(readFileSync(load.resolve("z3-solver/build/z3-built.wasm")), imports);
        z3 = instance.exports;
        // z3 looks a function up in this table for each call that can fail. That takes a third of its time if nobody keeps
        // the answers. They never change.
        const table = z3.__indirect_function_table, found = Array(table.length).fill(null);
        table.get = i => found[i] ??= WebAssembly.Table.prototype.get.call(table, i);
        ready(instance, module);
    },
    // It has no memory left, or something like that. What it was doing never ends, so it still has its locks, and any call that
    // needs one would wait forever. Whoever cleans up on the way out has nothing to do anymore, and the others hear why.
    onAbort(reason) {
        const isCleaning = name => name === "free" || name.endsWith("_dec_ref");
        z3 = new Proxy({}, { get: (_, name) => () => { if (!isCleaning(name)) throw new WebAssembly.RuntimeError(`z3 has ended: ${reason}`); } });
    },
});
PThread.terminateAllThreads(); // They would only be for questions that are answered later.

/** What the operation of a term can be, such as Op.BADD */
export const Op = Object.fromEntries(Object.entries(load("z3-solver/build/low-level/types.__GENERATED__.js").Z3_decl_kind)
    .filter(([name]) => name.startsWith("Z3_OP_")).map(([name, value]) => [name.slice(6), value]));
export const VERSION = UTF8ToString(z3.Z3_get_full_version());

/* ---- Numbers and texts for z3 ---- */

const room = z3.malloc(8), lists = { at: z3.malloc(4096), size: 1024 };

function text(value, use) {
    const bytes = Buffer.from(`${value}\0`), at = z3.malloc(bytes.length);
    HEAPU8.set(bytes, at);
    try {
        return use(at);
    } finally {
        z3.free(at);
    }
}

// The addresses of terms, for a function that takes several ones
function list(terms, start = 0) {
    if (start + terms.length > lists.size) {
        z3.free(lists.at);
        lists.size = 2 * (start + terms.length);
        lists.at = z3.malloc(4 * lists.size);
    }
    for (let i = 0; i < terms.length; i++) HEAPU32[(lists.at >>> 2) + start + i] = terms[i].at;
    return lists.at + 4 * start;
}

/* ---- Terms ---- */

let context, terms, sorts, names, simplifiers, probe, clearing = [];

/** A map from terms to what is known about them, up to forget() */
export function cache() {
    const map = new Map();
    clearing.push(map);
    return map;
}

/** Start again without any terms. Otherwise, they need more and more memory. */
export function forget() {
    if (context) z3.Z3_del_context(context);
    const settings = z3.Z3_mk_config();
    context = z3.Z3_mk_context(settings);
    z3.Z3_del_config(settings);
    z3.set_noop_error_handler(context);
    z3.Z3_set_ast_print_mode(context, 2); // SMT-LIB 2 with "let" for what is there several times. Texts are huge without it.
    [terms, sorts, names, simplifiers, probe] = [new Map(), new Map(), new Map(), new Map(), undefined];
    for (const map of clearing) map.clear();
}

function failure() {
    return new Error(`z3 says: ${UTF8ToString(z3.Z3_get_error_msg(context, z3.Z3_get_error_code(context)))}`);
}

function symbol(name) {
    if (!names.has(name)) names.set(name, text(name, at => z3.Z3_mk_string_symbol(context, at)));
    return names.get(name);
}

// What kind of values a term has: numbers with `size` bits, floats, conditions, or something else
class Sort {
    constructor(at) {
        const kind = z3.Z3_get_sort_kind(context, at);
        this.at = at;
        this.size = kind === 4 ? z3.Z3_get_bv_sort_size(context, at) : 0;
        this.isBool = kind === 1;
        this.isFloat = kind === 9;
        this.isRounding = kind === 10;
    }

    toString() {
        return this.size ? `BitVec(${this.size})` : UTF8ToString(z3.Z3_sort_to_string(context, this.at));
    }
}

function sortAt(at) {
    at >>>= 0;
    if (!sorts.has(at)) sorts.set(at, new Sort(at));
    return sorts.get(at);
}

export const BitVecSort = bits => sortAt(z3.Z3_mk_bv_sort(context, bits));
export const Float32 = () => sortAt(z3.Z3_mk_fpa_sort_32(context));

export class Term {
    #at; #context; #kind; #parts; #params; #value; #name;

    constructor(at) {
        this.#at = at;
        this.#context = context;
        this.sort = sortAt(z3.Z3_get_sort(context, at));
        this.size = this.sort.size; // in bits, or 0 if this isn't a number with bits
    }

    /** The address in the memory of z3 */
    get at() {
        if (this.#context !== context) throw new Error("this term is from before forget()");
        return this.#at;
    }

    get kind() {
        return this.#kind ??= z3.Z3_get_decl_kind(context, z3.Z3_get_app_decl(context, this.at));
    }

    get parts() {
        return this.#parts ??= Array.from({ length: z3.Z3_get_app_num_args(context, this.at) }, (_, i) => termAt(z3.Z3_get_app_arg(context, this.at, i)));
    }

    /** Numbers that belong to the operation, such as the highest and the lowest bit of Extract() */
    get params() {
        if (!this.#params) {
            const decl = z3.Z3_get_app_decl(context, this.at);
            this.#params = Array.from({ length: z3.Z3_get_decl_num_parameters(context, decl) }, (_, i) => z3.Z3_get_decl_int_parameter(context, decl, i));
        }
        return this.#params;
    }

    /** The number without a sign, as a BigInt, if this is a constant. Otherwise null */
    get value() {
        if (this.#value === undefined) {
            if (this.kind !== Op.BNUM) this.#value = null;
            else if (this.size <= 32 && z3.Z3_get_numeral_uint(context, this.at, room)) this.#value = BigInt(HEAPU32[room >>> 2]);
            else this.#value = BigInt(UTF8ToString(z3.Z3_get_numeral_string(context, this.at)));
        }
        return this.#value;
    }

    /** The same with a sign */
    get signed() {
        return this.value === null ? null : BigInt.asIntN(this.size, this.value);
    }

    /** The name of a variable, or of the operation */
    get name() {
        return this.#name ??= UTF8ToString(z3.Z3_get_symbol_string(context, z3.Z3_get_decl_name(context, z3.Z3_get_app_decl(context, this.at))));
    }

    get isVariable() {
        return this.kind === Op.UNINTERPRETED && !this.parts.length;
    }

    toString() {
        return UTF8ToString(z3.Z3_ast_to_string(context, this.at));
    }

    add(b) { return made(z3.Z3_mk_bvadd(context, this.at, like(b, this).at)); }
    sub(b) { return made(z3.Z3_mk_bvsub(context, this.at, like(b, this).at)); }
    mul(b) { return made(z3.Z3_mk_bvmul(context, this.at, like(b, this).at)); }
    div(b) { return made(z3.Z3_mk_bvsdiv(context, this.at, like(b, this).at)); }
    neg() { return made(z3.Z3_mk_bvneg(context, this.at)); }
    and(b) { return made(z3.Z3_mk_bvand(context, this.at, like(b, this).at)); }
    or(b) { return made(z3.Z3_mk_bvor(context, this.at, like(b, this).at)); }
    xor(b) { return made(z3.Z3_mk_bvxor(context, this.at, like(b, this).at)); }
    not() { return made(z3.Z3_mk_bvnot(context, this.at)); }
    shl(b) { return made(z3.Z3_mk_bvshl(context, this.at, like(b, this).at)); }
    shr(b) { return made(z3.Z3_mk_bvashr(context, this.at, like(b, this).at)); }
    eq(b) { return made(z3.Z3_mk_eq(context, this.at, like(b, this).at)); }
    ne(b) { return made(z3.Z3_mk_distinct(context, 2, list([this, like(b, this)]))); }
    lt(b) { return made(z3.Z3_mk_bvslt(context, this.at, like(b, this).at)); }
    le(b) { return made(z3.Z3_mk_bvsle(context, this.at, like(b, this).at)); }
    gt(b) { return made(z3.Z3_mk_bvsgt(context, this.at, like(b, this).at)); }
    ge(b) { return made(z3.Z3_mk_bvsge(context, this.at, like(b, this).at)); }
}

function termAt(at) {
    at >>>= 0;
    let term = terms.get(at);
    if (!term) terms.set(at, term = new Term(at));
    return term;
}

// What z3 has made, or why it refuses to
function made(at) {
    if (!at) throw failure();
    return termAt(at);
}

/** Whether something is a term, and not a number */
export const isTerm = x => x instanceof Term;

// An operand as a term with the sort of another one
function like(x, other) {
    if (x instanceof Term) return x;
    if (other.size) return BitVecVal(x, other.size);
    if (typeof x === "boolean" && other.sort.isBool) return BoolVal(x);
    throw new TypeError(`${x} is no operand`);
}

/* ---- Constants and variables ---- */

export function BitVecVal(value, bits) {
    if (typeof value === "number") {
        if (!Number.isSafeInteger(value)) throw new RangeError(`${value} is no whole number`);
        // Up to 32 bits, there is a shorter way.
        if (bits === 32 && value >= -(2 ** 31) && value < 2 ** 32) return made(z3.Z3_mk_unsigned_int(context, value >>> 0, BitVecSort(32).at));
        value = BigInt(value);
    }
    if (typeof value !== "bigint") throw new TypeError(`${value} is no number`);
    value = BigInt.asUintN(bits, value);
    const { at } = BitVecSort(bits);
    if (bits <= 32) return made(z3.Z3_mk_unsigned_int(context, Number(value), at));
    return made(text(String(value), start => z3.Z3_mk_numeral(context, start, at)));
}

export const BoolVal = value => made(value ? z3.Z3_mk_true(context) : z3.Z3_mk_false(context));
export const Const = (name, sort) => made(z3.Z3_mk_const(context, symbol(name), sort.at));
export const BitVec = (name, bits) => Const(name, BitVecSort(bits));

/** A variable with a name that no other one has */
export const FreshConst = (sort, name = "c") => made(text(name, at => z3.Z3_mk_fresh_const(context, at, sort.at)));

export const isTrue = x => x.kind === Op.TRUE;
export const isFalse = x => x.kind === Op.FALSE;

/* ---- Conditions ---- */

const single = values => values.length === 1 && Array.isArray(values[0]) ? values[0] : values;
const condition = x => typeof x === "boolean" ? BoolVal(x) : like(x);

export function And(...values) {
    values = single(values).map(condition);
    return made(z3.Z3_mk_and(context, values.length, list(values)));
}

export function Or(...values) {
    values = single(values).map(condition);
    return made(z3.Z3_mk_or(context, values.length, list(values)));
}

export const Not = x => made(z3.Z3_mk_not(context, condition(x).at));
export const Implies = (a, b) => made(z3.Z3_mk_implies(context, condition(a).at, condition(b).at));

export function If(x, yes, no) {
    const [a, b] = yes instanceof Term ? [like(yes), like(no, yes)] : [like(yes, no), like(no)];
    return made(z3.Z3_mk_ite(context, condition(x).at, a.at, b.at));
}

/* ---- Numbers with bits ---- */

// Two operands, one of which can be a number
const both = f => (a, b) => {
    const [x, y] = a instanceof Term ? [like(a), like(b, a)] : [like(a, b), like(b)];
    return made(f(context, x.at, y.at));
};
export const ULT = both(z3.Z3_mk_bvult), ULE = both(z3.Z3_mk_bvule), UGT = both(z3.Z3_mk_bvugt), UGE = both(z3.Z3_mk_bvuge);
export const LShR = both(z3.Z3_mk_bvlshr), UDiv = both(z3.Z3_mk_bvudiv), URem = both(z3.Z3_mk_bvurem), SRem = both(z3.Z3_mk_bvsrem);
export const RotateLeft = both(z3.Z3_mk_ext_rotate_left), RotateRight = both(z3.Z3_mk_ext_rotate_right);

export const Extract = (high, low, x) => made(z3.Z3_mk_extract(context, high, low, like(x).at));
export const ZeroExt = (bits, x) => made(z3.Z3_mk_zero_ext(context, bits, like(x).at));
export const SignExt = (bits, x) => made(z3.Z3_mk_sign_ext(context, bits, like(x).at));

/** The first one has the highest bits. */
export const Concat = (...values) => single(values).reduce((a, b) => made(z3.Z3_mk_concat(context, like(a).at, like(b).at)));
export const Sum = (...values) => single(values).reduce((a, b) => a instanceof Term ? a.add(b) : b.add(a));
export const Product = (...values) => single(values).reduce((a, b) => a instanceof Term ? a.mul(b) : b.mul(a));

/* ---- Floats ---- */

export const RNE = () => made(z3.Z3_mk_fpa_rne(context)), RTZ = () => made(z3.Z3_mk_fpa_rtz(context));
/** The float that is nearest to a number */
export const FPVal = x => made(z3.Z3_mk_fpa_numeral_float(context, Math.fround(x), Float32().at));

const round = f => (rounding, ...values) => made(f(context, rounding.at, ...values.map(x => like(x).at)));
const plain = f => (...values) => made(f(context, ...values.map(x => like(x).at)));
export const fpAdd = round(z3.Z3_mk_fpa_add), fpSub = round(z3.Z3_mk_fpa_sub), fpMul = round(z3.Z3_mk_fpa_mul), fpDiv = round(z3.Z3_mk_fpa_div);
export const fpSqrt = round(z3.Z3_mk_fpa_sqrt), fpNeg = plain(z3.Z3_mk_fpa_neg), fpAbs = plain(z3.Z3_mk_fpa_abs);
export const fpLT = plain(z3.Z3_mk_fpa_lt), fpLEQ = plain(z3.Z3_mk_fpa_leq), fpGT = plain(z3.Z3_mk_fpa_gt), fpGEQ = plain(z3.Z3_mk_fpa_geq);
export const fpEQ = plain(z3.Z3_mk_fpa_eq), fpNEQ = (a, b) => Not(fpEQ(a, b));
export const fpIsNaN = plain(z3.Z3_mk_fpa_is_nan), fpIsInf = plain(z3.Z3_mk_fpa_is_infinite), fpIsNegative = plain(z3.Z3_mk_fpa_is_negative);
/** The float with these 32 bits, and the bits of a float */
export const fpBVToFP = x => made(z3.Z3_mk_fpa_to_fp_bv(context, like(x).at, Float32().at));
export const fpToIEEEBV = plain(z3.Z3_mk_fpa_to_ieee_bv);
/** The nearest float of a whole number, and the other way round */
export const fpSignedToFP = (rounding, x) => made(z3.Z3_mk_fpa_to_fp_signed(context, rounding.at, like(x).at, Float32().at));
export const fpUnsignedToFP = (rounding, x) => made(z3.Z3_mk_fpa_to_fp_unsigned(context, rounding.at, like(x).at, Float32().at));
export const fpToSBV = (rounding, x, bits) => made(z3.Z3_mk_fpa_to_sbv(context, rounding.at, like(x).at, bits));
export const fpToUBV = (rounding, x, bits) => made(z3.Z3_mk_fpa_to_ubv(context, rounding.at, like(x).at, bits));

export const isFloatNumber = x => x.sort.isFloat && !!z3.Z3_is_numeral_ast(context, x.at);
export const isNaNumber = x => isFloatNumber(x) && !!z3.Z3_fpa_is_numeral_nan(context, x.at);

/* ---- Other forms of terms ---- */

function settings(values) {
    const all = z3.Z3_mk_params(context);
    z3.Z3_params_inc_ref(context, all);
    for (const [name, value] of Object.entries(values)) {
        if (value === true) z3.Z3_params_set_bool(context, all, symbol(name), true);
        else z3.Z3_params_set_uint(context, all, symbol(name), value);
    }
    return all;
}

/** An equal term that is simpler, or a constant if it has no variables. The names of options are those of z3. */
export function simplify(x, options) {
    if (!options) return made(z3.Z3_simplify(context, like(x).at));
    if (!simplifiers.has(options)) simplifiers.set(options, settings(options));
    return made(z3.Z3_simplify_ex(context, like(x).at, simplifiers.get(options)));
}

/** The term with others instead of some parts: pairs of the old and the new one */
export function substitute(x, pairs) {
    pairs = [...pairs];
    if (!pairs.length) return x;
    const from = pairs.map(pair => like(pair[0])), to = pairs.map(pair => like(pair[1]));
    list(to, from.length); // This one is longer, so it can move the list.
    const start = list(from);
    return made(z3.Z3_substitute(context, like(x).at, from.length, start, start + 4 * from.length));
}

/** Whether a condition is only about numbers with bits, and has no floats */
export function onlyBits(x) {
    if (!probe) z3.Z3_probe_inc_ref(context, probe = text("is-qfbv", at => z3.Z3_mk_probe(context, at)));
    const goal = z3.Z3_mk_goal(context, false, false, false);
    z3.Z3_goal_inc_ref(context, goal);
    z3.Z3_goal_assert(context, goal, x.at);
    const answer = z3.Z3_probe_apply(context, probe, goal);
    z3.Z3_goal_dec_ref(context, goal);
    return answer !== 0;
}

/* ---- Questions ---- */

/** Finds values for which conditions are true. The logic says what they are about: "QF_BV" is only for numbers with
 * bits, and "QF_BVFP" also for floats. After `limit` steps, it gives up. Declare it with `using`. */
export class Solver {
    constructor(logic, limit) {
        this.at = logic ? z3.Z3_mk_solver_for_logic(context, symbol(logic)) : z3.Z3_mk_solver(context);
        if (!this.at) throw failure();
        z3.Z3_solver_inc_ref(context, this.at);
        if (!limit) return;
        const all = settings({ rlimit: limit });
        z3.Z3_solver_set_params(context, this.at, all);
        z3.Z3_params_dec_ref(context, all);
    }

    add(...conditions) {
        for (const x of conditions) z3.Z3_solver_assert(context, this.at, condition(x).at);
    }

    /** "sat" if there are such values, "unsat" if not, or "unknown". Some conditions can be for this question only. */
    check(...assumed) {
        assumed = assumed.map(condition);
        const answer = z3.Z3_solver_check_assumptions(context, this.at, assumed.length, list(assumed));
        const error = z3.Z3_get_error_code(context);
        if (error) throw failure();
        return ["unsat", "unknown", "sat"][answer + 1];
    }

    /** The value of a term for the values that the last check() has found */
    value(x) {
        const model = z3.Z3_solver_get_model(context, this.at);
        if (!model) throw failure();
        z3.Z3_model_inc_ref(context, model);
        const found = z3.Z3_model_eval(context, model, x.at, true, room) ? made(HEAPU32[room >>> 2]) : null;
        z3.Z3_model_dec_ref(context, model);
        return found;
    }

    [Symbol.dispose]() {
        z3.Z3_solver_dec_ref(context, this.at);
    }
}

forget();
