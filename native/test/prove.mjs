// Prove for all samples that functions of the package compute what formulas.mjs says. prove-all.mjs runs all of these proofs.
//
// A directory has the subjects of kernels.c as text, from wasm-dis, and maps of their static variables, from the linker. A
// proof is about the compiled code, for the sizes used here. It shows that
//
// - every result is what its formula says, for all inputs,
// - there is a formula for each byte that the function writes, except for those which formulas.mjs calls scratch. So it
//   writes nowhere else,
// - it reads only inputs, constants, and what formulas.mjs calls a margin, on which nothing depends,
// - all proofs of a function together go each way at each branch. So sizes only decide how often the same steps are
//   repeated. never.mjs has the ways that nothing leads to. prove.sh looks at this before the first proof, because it
//   needs much less time.
//
// What makes this trustworthy:
//
// - faults.mjs has wrong functions and wrong formulas. They are refused first.
// - In every proof, a formula which is wrong for a single input is refused, too.
// - The numbers from the formulas for some inputs go to runs.json. replay.mjs then checks that a real engine gets the
//   same, and changes nothing else in memory.
// - terms.mjs and instructions.mjs check how symbolic.mjs treats each instruction, and ranges.mjs what it knows about the
//   range of numbers.
//
// Where a definition has real numbers, reals.mjs proves how far away from them a result can be, instead of z3. The
// examples then have to be as near as it says.
//
// twins.mjs uses this file, too, to compare assembly with C code.
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import { receiveMessageOnPort } from "node:worker_threads";
import { Fraction } from "./fraction.mjs";
import { KNOWN } from "./instructions.mjs";
import * as random from "./random.mjs";
import { Meaning, Near, Unclear } from "./reals.mjs";
import { ABOVE, IN, LAST, MORE, Machine, Module, OUT, Stuck, isKnown, join, keepLimits, most, run, setRange, span, split, term } from "./symbolic.mjs";
import {
    And, BitVec, BitVecVal, BoolVal, Concat, Const, Extract, FreshConst, If, Not, Op, Solver, ULE, cache, forget, isTerm, isFalse, isTrue, onlyBits, simplify, substitute, ZeroExt,
} from "./z3.mjs";

export const LIMIT = 100_000_000; // steps of z3 for each question: a minute or so, 6 times what the hardest one needs
const SHORT_LIMIT = 3_000_000; // when the answer should be easy
const CASE_LIMIT = 4_000_000; // before a question is divided into cases
const SAMPLES = 12; // If two values are equal for so many inputs, they are probably always equal.

const CALCULATIONS = new Set([Op.BADD, Op.BSUB, Op.BMUL, Op.BASHR, Op.BLSHR]);
const NORMAL = cache(), VARIABLES = cache();

/** Why something is no proof */
export class Refused extends Error {}

/* ---- Terms ---- */

const POLYNOMIALS = { som: true, sort_sums: true };

/** Polynomials that are equal get the same form. */
export function normal(term) {
    if (!NORMAL.has(term)) NORMAL.set(term, simplify(term, POLYNOMIALS));
    return NORMAL.get(term);
}

/** A term and what it consists of, without what is inside of parts that should not be entered */
function partsOf(term, enter = () => true) {
    const seen = new Set([term]), todo = [term];
    while (todo.length) {
        const part = todo.pop();
        if (!enter(part)) continue;
        for (const x of part.parts) {
            if (seen.has(x)) continue;
            seen.add(x);
            todo.push(x);
        }
    }
    return [...seen];
}

/** All variables of some terms, as a Set */
export function variablesOf(...terms) {
    const all = terms.map(whole => {
        if (!VARIABLES.has(whole)) VARIABLES.set(whole, new Set(partsOf(whole).filter(x => x.isVariable)));
        return VARIABLES.get(whole);
    });
    return all.length === 1 ? all[0] : new Set(all.flatMap(found => [...found]));
}

/** The values of the variables that some terms have */
function valuesIn(values, ...terms) {
    return [...variablesOf(...terms)].filter(x => values.has(x)).map(x => [x, values.get(x)]);
}

/** What terms are for these values of variables, as BigInts */
export function numbers(terms, values) {
    const found = new Map(), different = [...new Set(terms)];
    while (different.length) {
        // Many at once, because they often have parts in common. But a very large number takes long, too.
        const some = [];
        let size = 0n, bits = 0;
        while (different.length && bits < 8000) {
            some.push(different.pop());
            bits += some.at(-1).size;
        }
        const all = simplify(substitute(Concat(some), values)), number = all.value;
        if (number === null) throw new Error(`nobody knows what ${String(all).slice(0, 300)} is`);
        for (const x of some.reverse()) {
            found.set(x, BigInt.asUintN(x.size, number >> size));
            size += BigInt(x.size);
        }
    }
    return terms.map(x => found.get(x));
}

/** The same for bytes of symbolic.mjs, most of which can be numbers already */
function bytesOf(parts, values) {
    const found = numbers(parts.filter(part => !isKnown(part)).map(part => term(join([part]), 8)), values).values();
    return parts.map(part => isKnown(part) ? part : Number(found.next().value));
}

/* ---- Questions for the solver ---- */

/** A variable for any number in the range of a term */
function anythingLike(x) {
    const variable = FreshConst(x.sort);
    if (x.size) setRange(variable, span(x), most(x));
    return variable;
}

/** A term with any numbers instead of earlier results. before: what an earlier result depends on, the result, and a
 * variable for it */
function withoutResults(term, before) {
    const variables = variablesOf(term);
    return substitute(term, before.filter(([needs]) => needs.isSubsetOf(variables)).map(([, result, variable]) => [result, variable]));
}

function inRange(variable) {
    const [low, high] = span(variable);
    return And(variable.ge(low), variable.le(high), ULE(variable, most(variable)));
}

/** Two terms, where what is calculated in both of them can be any number. The ranges of these numbers come first. */
function apart(a, b) {
    const isCalculated = x => CALCULATIONS.has(x.kind), forms = [a, b].map(term => new Set(partsOf(term).filter(isCalculated).map(normal)));
    const common = forms[0].intersection(forms[1]), variables = new Map();
    const results = [a, b].map(term => {
        const replaced = [], isCommon = x => isCalculated(x) && common.has(normal(x));
        for (const x of partsOf(term, x => !isCommon(x))) {
            if (!isCommon(x)) continue;
            if (!variables.has(normal(x))) variables.set(normal(x), anythingLike(x));
            replaced.push([x, variables.get(normal(x))]);
        }
        return substitute(term, replaced);
    });
    return [And(...[...variables.values()].map(inRange)), ...results];
}

/** The condition that two terms differ. What is calculated in both of them can be any number in its range: this is more
 * than necessary, but simple. */
function different(a, b) {
    const [ranges, first, second] = apart(a, b);
    return And(ranges, first.ne(second));
}

/** The same for a condition and what has to follow from it. The solver would change the calculation in the condition, and
 * then not see that it's the same one. */
function follows(condition, wrong) {
    const [ranges, whole, rest] = apart(condition, wrong), variables = variablesOf(rest);
    return [And(ranges, ...conditionsOf(whole).filter(x => !variablesOf(x).isDisjointFrom(variables))), rest];
}

/** The goal with any bits instead of those that are calculated with floats. If that has no solution, the goal has none. */
function withoutFloats(goal) {
    goal = normal(goal); // The same calculation has to get the same bits.
    if (onlyBits(goal)) return goal;
    const usesFloats = x => x.parts.some(part => part.sort.isFloat || part.sort.isRounding);
    return substitute(goal, partsOf(goal, x => !usesFloats(x)).filter(usesFloats).map(x => [x, FreshConst(x.sort)]));
}

/** The goal with numbered variables, so that similar ones become equal. The names have their types, so the text of a
 * goal says everything about it. */
function renamed(goal) {
    return substitute(goal, [...variablesOf(goal)].map((x, i) => [x, Const(`${x.sort} ${i}`, x.sort)]));
}

// Shapes of terms, as numbers. All variables with the same type and range have the same shape.
const SHAPES = new Map(), SHAPE_OF = cache(), COMMUTATIVE = new Set([Op.AND, Op.OR, Op.EQ, Op.BADD, Op.BMUL, Op.BAND, Op.BOR, Op.BXOR]);

/** What one node of a term is, without its parts */
const nodeOf = x => x.isVariable ? `${x.sort} ${x.size ? [...span(x), most(x)] : ""}` : x.parts.length ? `${x.kind} ${x.params} ${x.sort}` : `${x} ${x.sort}`;

/** The parts of a term, in an order that only depends on shapes if any order is the same */
function inShape(x) {
    return COMMUTATIVE.has(x.kind) ? [...x.parts].sort((a, b) => shapeOf(a) - shapeOf(b)) : x.parts;
}

function shapeOf(x) {
    if (!SHAPE_OF.has(x)) {
        const text = `${nodeOf(x)} ${inShape(x).map(shapeOf)}`;
        if (!SHAPES.has(text)) SHAPES.set(text, SHAPES.size);
        SHAPE_OF.set(x, SHAPES.get(text));
    }
    return SHAPE_OF.get(x);
}

/** A text for terms, which says everything but the names of variables. Terms that have the same one are the same question. */
function questionOf(terms) {
    const numbers = new Map(), lines = [];
    const visit = x => {
        if (!numbers.has(x)) {
            const parts = inShape(x).map(visit);
            lines.push(`${nodeOf(x)} ${parts}`);
            numbers.set(x, numbers.size);
        }
        return numbers.get(x);
    };
    lines.push(terms.map(visit).join());
    return createHash("sha256").update(lines.join("\n")).digest("base64");
}

/** All that has to be true together */
function conditionsOf(path) {
    return path.kind === Op.AND ? path.parts.flatMap(conditionsOf) : [path];
}

const PRODUCTS = cache();

/** Whether there is a product in a condition. Such ones are hard, and keep the solver busy even if it doesn't need them. */
function hasProduct(condition) {
    if (!PRODUCTS.has(condition)) PRODUCTS.set(condition, partsOf(condition).some(part => part.kind === Op.BMUL));
    return PRODUCTS.get(condition);
}

// Goals without any solution that took many steps. All threads share them.
const HARD = new Set(), others = new BroadcastChannel("hard goals");
others.unref();

/** What the solver says about a goal */
function ask(goal, limit) {
    const name = limit > SHORT_LIMIT ? createHash("sha256").update(String(goal)).digest("base64") : null;
    if (name) {
        for (let news; (news = receiveMessageOnPort(others));) HARD.add(news.message);
        if (HARD.has(name)) return "unsat";
    }
    using solver = new Solver("QF_BV", limit);
    solver.add(goal);
    const found = solver.check();
    if (name && found === "unsat") {
        HARD.add(name);
        others.postMessage(name);
    }
    return found;
}

/** Whether a result is what its formula says. known: goals without any solution, which prove something. This gets the new
 * one. */
export function proven([path, result, formula, before], known, limit = LIMIT) {
    const whole = And(path, result.eq(formula));
    if (known.has(whole) || isTrue(normal(result.eq(formula)))) return true;
    // Prove more than necessary first: for any value of earlier results, and only with those conditions that are about
    // nothing else.
    const [here, a, b] = [path, result, formula].map(x => withoutResults(x, before));
    const variables = variablesOf(a, b), ranges = [...variables].filter(x => x.size).map(inRange);
    const about = conditionsOf(path).filter(x => variablesOf(x).isSubsetOf(variables));
    const differ = different(a, b);
    const alone = [And(about), differ], usual = [here, differ], plain = [here, a.ne(b)], exact = [path, result.ne(formula)];
    // Most conditions of a long way are about other results, and the last one may be enough.
    const last = [And(...conditionsOf(here).slice(-1)), a.ne(b)];
    // With products in the conditions, first try what the proof assumes about its inputs, no condition at all, and numbers
    // instead of the products. Each question changes how long z3 takes for the next ones, so others don't get these.
    const isHard = conditionsOf(here).some(hasProduct), light = about.filter(x => !hasProduct(x));
    const first = light.length < about.length ? [[And(light), differ]] : [], more = isHard ? [[BoolVal(true), a.ne(b)], follows(here, a.ne(b))] : [];
    // What is hard in the first way is often the same for many results. So this has as many steps as the others, when none
    // of them is easy.
    const asked = new Map();
    for (const [steps, ways] of [[Math.min(SHORT_LIMIT, limit), [...first, alone, ...more, usual, last]], [limit, [alone, usual, plain, exact]]]) {
        for (const [way, wrong] of ways) {
            const goal = renamed(normal(withoutFloats(And(...ranges, way, wrong))));
            if ((asked.get(goal) ?? 0) >= steps) continue;
            const found = known.has(goal) ? "unsat" : ask(goal, steps);
            if (found === "unsat") {
                known.add(goal).add(whole);
                return true;
            }
            asked.set(goal, found === "unknown" ? steps : LIMIT);
        }
    }
    // Cutting at the bits of a float loses relations such as two
    // identical sums on opposite sides of a branch. Ask about the
    // original path and both results with the full floating types.
    if (!onlyBits(whole)) {
        using solver = new Solver("QF_BVFP", limit);
        solver.add(path, result.ne(formula));
        if (solver.check() === "unsat") {
            known.add(whole);
            return true;
        }
    }
    return false;
}

/** If this is hard, prove it for each value of a variable that has only a few, and so on. cases: variables with their first
 * and last values */
function provenInCases([path, result, formula], cases, known, limit) {
    const variables = variablesOf(path, result, formula), [first, ...others] = cases.filter(x => variables.has(x.variable));
    if (proven([path, result, formula, []], known, first ? CASE_LIMIT : limit)) return true;
    if (!first) return false;
    for (let value = first.low; value <= first.high; value++) {
        const now = [path, result, formula].map(x => simplify(substitute(x, [[first.variable, BitVecVal(value, first.variable.size)]])));
        if (!isFalse(now[0]) && !provenInCases(now, others, known, limit)) return false;
    }
    return true;
}

/** The same for a long calculation, which a proof has divided with cuts. These are values on the way, in groups that follow
 * each other. A cut has a term, and low and high if it is in this range. Others depend on those. high can be a term. With
 * same, it's still known behind the cut that the term is equal to this one. few: see provenInCases()
 *
 *  With local, two terms must agree even without the condition of this path. In a large sum, accidentally
 *  matching a smaller term inside a summand should not make the solver try to establish it using the whole sum.
 * The code may calculate a value in another way. So this looks for all parts of the result that are equal to it for some
 * inputs, and proves that they always are. Then it goes on with any value in the range. That is more than necessary, but
 * nothing of what is in front of a cut is left. The same happens in the condition for this way through the function. */
export function provenInParts([path, result, formula], groups, known, limit = LIMIT) {
    const question = `${limit} ${questionOf([path, result, formula, ...groups.flat().flatMap(({ term, low = 0, high = 0, same = term }) => [term, low, high, same]).map(x => isTerm(x) ? x : BitVecVal(x, 32))])}`;
    if (known.has(question)) return true;
    const conditions = [], ranges = [], swaps = [], cases = [];
    const later = x => swaps.reduce((x, swap) => substitute(x, [swap]), x), size = x => partsOf(x).length;
    const fit = (x, bits) => x.size === bits ? x : x.size > bits ? Extract(bits - 1, 0, x) : ZeroExt(bits - x.size, x);
    for (const group of groups) {
        const cuts = group.map(({ term, low, high, same, few, local }) => ({ term: later(term), same: same && later(same), low, few, local, high: high === undefined ? null : isTerm(high) ? later(high) : BitVecVal(high, term.size) }))
            .filter(({ term }) => !term.isVariable); // It has been cut already.
        const own = new Set(cuts.flatMap(({ term }) => partsOf(term).slice(1)));
        const parts = [...new Set([path, result].flatMap(x => partsOf(x)))].filter(x => x.size >= 4 && x.size <= 64 && !x.isVariable && x.value === null && !own.has(x));
        const some = Array.from({ length: SAMPLES }, () => {
            const values = new Map([...variablesOf(path, result, ...cuts.map(x => x.term), ...ranges.map(x => x.high))].map(x => [x, BitVecVal(random.bits(x.size), x.size)]));
            for (const { variable, low, high } of ranges) values.set(variable, BitVecVal(random.between(low, Number(numbers([high], values)[0])), variable.size));
            return numbers([...cuts.map(x => x.term), ...parts], values);
        });
        const replaced = new Map(), here = And(path, ...conditions), next = [];
        for (const [k, { term, low, high, same, few, local }] of cuts.entries()) {
            parts.forEach((part, i) => {
                if (replaced.has(part) || !some.every(values => values[cuts.length + i] === values[k])) return;
                if (proven([local ? BoolVal(true) : here, part, fit(term, part.size), []], known, limit)) replaced.set(part, fit(term, part.size));
            });
            if (!high) continue;
            const inside = And(ULE(BitVecVal(low, term.size), term), ULE(term, high));
            if (!proven([here, inside, BoolVal(true), []], known, limit)) throw new Refused("a value on the way can be outside of its range");
            const top = high.value ?? (1n << BigInt(term.size)) - 1n;
            // With the same names each time, similar results lead to the same questions.
            const variable = Const(`cut ${swaps.length + next.length} ${low} ${top}`, term.sort);
            setRange(variable, top >> BigInt(term.size - 1) ? [-(1n << BigInt(term.size - 1)), (1n << BigInt(term.size - 1)) - 1n] : [BigInt(low), top], top);
            if (same && !proven([here, term, same, []], known, limit)) throw new Refused("a value on the way can be something else");
            next.push({ term, variable, low, high, same });
            if (few) cases.push({ variable, low, high: Number(high.value) });
        }
        // Large parts are first, so that others inside of them don't matter.
        const replace = swap => [path, result] = [path, result].map(x => substitute(x, [swap]));
        [...replaced].sort(([a], [b]) => size(b) - size(a)).forEach(replace);
        // A limit or an equal value can be made of other terms of this group.
        const inTerms = (term, x) => next.reduce((x, y) => y.term === term ? x : substitute(x, [[y.term, y.variable]]), x);
        for (const { term, variable, low, high: limit } of next.sort((a, b) => size(b.term) - size(a.term))) {
            const high = inTerms(term, limit);
            swaps.push([term, variable]);
            ranges.push({ variable, low, high });
            conditions.push(ULE(BitVecVal(low, term.size), variable), ULE(variable, high));
            replace([term, variable]);
        }
        // The term itself can be the same as the other one, so it isn't replaced there.
        for (const { term, variable, same } of next) if (same) conditions.push(variable.eq(inTerms(term, same)));
        formula = later(formula);
    }
    if (!provenInCases([And(path, ...conditions), result, formula], cases, known, limit)) return false;
    known.add(question);
    return true;
}

/** A statement with or without cuts */
const isRight = ([path, result, formula, before, cuts], known, limit) => cuts ? provenInParts([path, result, formula], cuts, known, limit) : proven([path, result, formula, before], known, limit);

/** Inputs for which the formula is wrong, or null if z3 doesn't find any */
export function exampleAgainst([path, result, formula]) {
    const goal = And(path, result.ne(formula));
    using solver = new Solver(onlyBits(goal) ? "QF_BV" : "QF_BVFP", LIMIT);
    solver.add(goal);
    if (solver.check() !== "sat") return null;
    return [...variablesOf(path, result, formula)].map(x => [x.name, solver.value(x)]).filter(([, value]) => value.value).map(([name, value]) => `${name} = ${value.value}`).join(", ") || "zeros";
}

/* ---- Numbers for a run ---- */

/** A run that remembers how it has started */
export class Recorder extends Machine {
    call(name, ...values) {
        if (this.local === null) this.start = { name: name.slice(1), arguments: values, memory: new Map(this.memory) };
        return super.call(name, ...values);
    }

    atFirst(address) {
        return this.start.memory.get(address) ?? this.untouched(address);
    }
}

const isMet = (condition, values) => isTrue(simplify(substitute(condition, values)));

/** Those that have to be true wherever a condition holds, in its simple form */
const equations = condition => conditionsOf(simplify(condition)).filter(x => x.kind === Op.EQ);

/** These values, and then the same with some variables changed so that they are equal to what this way wants. Some code
 * looks at whether a result is what was there before. */
function* tries(values, wanted) {
    yield values;
    const result = new Map(values);
    for (const { parts: [a, b] } of wanted) {
        const found = [[a, b], [b, a]].find(([x, other]) => result.has(x) && !variablesOf(other).has(x));
        if (found) result.set(found[0], simplify(substitute(found[1], values)));
    }
    yield result;
}

/** Up to so many times values which lead this way through the function. The first ones are special numbers. There are none
 * if it's impossible to get here. */
function inputsFor(path, variables, count) {
    const found = [], wanted = equations(path);
    for (let i = 0; i < 100 * count && found.length < count && (i <= 20 || found.length); i++) {
        const special = i % 100 < 50 && found.length < 2;
        const values = new Map([...variables].map(x => {
            const top = 1n << BigInt(x.size - 1);
            return [x, BitVecVal(special ? random.one([0n, 1n, top - 1n, top, -1n]) : random.bits(x.size), x.size)];
        }));
        const fitting = tries(values, wanted).find(x => isMet(path, x));
        if (fitting) found.push(fitting);
    }
    if (found.length) return found;
    using solver = new Solver(null, LIMIT);
    solver.add(path);
    const answer = solver.check();
    if (answer === "unknown") throw new Refused("nobody knows whether this way is possible");
    return answer === "sat" ? [new Map([...variables].map(x => [x, solver.value(x)]))] : [];
}

/** The same with the numbers that a proof has chosen. Others stay random. */
function examplesFor(machine, variables, count) {
    const found = [], assumed = And(machine.assumed), wanted = equations(machine.condition());
    const isRight = values => machine.assumptions.every(x => x.holds(numbers(x.terms(), values))) && isMet(assumed, values);
    for (let i = 0; i < 100 * count && found.length < count; i++) {
        const chosen = machine.choose();
        const values = new Map([...variables].map(x => [x, BitVecVal(chosen[x.name] ?? random.bits(x.size), x.size)]));
        if (!isRight(values)) throw new Refused("an example is not what the proof assumes");
        const fitting = tries(values, wanted).find(x => isMet(machine.condition(), x) && isRight(x));
        if (fitting) found.push(fitting);
    }
    if (machine.assumptions.length && !found.length) {
        // Only the simple assumptions can show that it's impossible to get here.
        if (!inputsFor(machine.condition(), variables, 1).length) return [];
        throw new Refused("no example leads here");
    }
    return found.length ? found : inputsFor(machine.condition(), variables, 1);
}

const inOrder = addresses => [...addresses].sort((a, b) => a - b);

/** Some values for the inputs of a run, with what is in memory after it */
export function rehearse(machine, count = 4) {
    const addresses = inOrder(machine.written.difference(machine.module.stack));
    const results = addresses.map(i => machine.memory.get(i)), returned = machine.returned === null ? [] : [machine.returned];
    const path = machine.condition(), first = [...machine.given.union(machine.wanted)].map(i => machine.atFirst(i));
    const inputs = [...[...first, ...results].filter(part => !isKnown(part)).map(part => part.term), ...machine.start.arguments.filter(isTerm)];
    const variables = variablesOf(path, ...inputs, ...returned);
    if (machine.assumptions.length && !machine.choose) throw new Refused("nobody says which numbers are examples");
    if (!variables.size) count = 1;
    machine.inputs = variables;
    machine.rehearsals = (machine.choose ? examplesFor(machine, variables, count) : inputsFor(path, variables, count)).map(values => {
        const after = bytesOf(results, values);
        return { values, after: new Map(addresses.map((address, i) => [address, after[i]])), returned: numbers(returned, values)[0] ?? null };
    });
}

/** The same for replay.mjs, if the whole function was executed */
export function recorded(machine, subject) {
    if (!machine.isReal) return [];
    const { stack, constants } = machine.module, { name, arguments: values } = machine.start;
    const addresses = inOrder(machine.given.union(machine.wanted).difference(constants).difference(stack));
    const before = addresses.map(i => machine.atFirst(i)), given = values.map(x => term(x, 32));
    // What nobody looks at can have something that was on the stack before, or in a margin.
    const isOld = x => x.name.startsWith("memory ") && [stack, machine.margins].some(places => places.has(Number(x.name.slice(7))));
    const open = inOrder(machine.leftovers.intersection(machine.written)).filter(i => !isKnown(machine.memory.get(i)) && [...variablesOf(machine.memory.get(i).term)].some(isOld));
    // A CPU may choose some bits, see symbolic.mjs. If all of these change, each byte that depends on them does, too.
    const isFree = x => x.name.startsWith("free"), chosen = [...machine.written.difference(stack)].filter(i => !isKnown(machine.memory.get(i)) && [...variablesOf(machine.memory.get(i).term)].some(isFree));
    const another = values => bytesOf(chosen.map(i => machine.memory.get(i)), new Map([...values].map(([x, value]) => [x, isFree(x) ? simplify(value.not()) : value])));
    return machine.rehearsals.map(({ values, after, returned }) => {
        const first = bytesOf(before, values), others = another(values);
        return {
            subject, name, arguments: numbers(given, values).map(Number), stack: [stack.start, stack.end], before: addresses.map((address, i) => [address, first[i]]),
            after: [...after], open: [...open, ...chosen.filter((address, i) => others[i] !== after.get(address))], returned: returned === null ? null : Number(returned),
        };
    });
}

/* ---- Proofs ---- */

/** Addresses in words */
export function named(module, addresses) {
    const places = [["address 0", 0], ...Object.entries({ IN, ABOVE, MORE, OUT, LAST }), ...module.variables.entries().map(([name, { start }]) => [name, start])];
    const words = inOrder(addresses).slice(0, 5).map(i => {
        const [name, start] = places.filter(([, start]) => start <= i).reduce((a, b) => b[1] > a[1] ? b : a);
        return `${name} + ${i - start}`;
    });
    const count = [...addresses].length;
    return words.join(", ") + (count > 5 ? ` and ${count - 5} more` : "");
}

/** The code reads only what it may read, and all branches depend on that. symbolic.mjs knows what each instruction does. */
function checkReads(machine) {
    const { module } = machine, unknown = machine.used.difference(KNOWN);
    if (unknown.size) throw new Refused(`instructions.mjs has no definition of ${[...unknown].join(", ")}`);
    const strange = machine.strange(machine.wanted).difference(module.stack);
    if (strange.size) throw new Refused(`it reads ${named(module, strange)}, which is no input`);
    if ([...variablesOf(And(machine.path))].some(x => x.name.startsWith("memory "))) throw new Refused("a branch depends on something that is no input");
}

/** Which results of a run have a statement about them. Changing one of them has to make a statement wrong, for the numbers
 * of a rehearsal. A formula may only have results which had such a statement before. */
class Coverage {
    covered = new Set();

    constructor(machine) {
        this.machine = machine;
        // The variable for each result, with its address or with null for what the function returns
        this.results = new Map();
        for (const i of machine.written.difference(machine.module.stack).difference(machine.leftovers)) {
            const variable = BitVec(`result ${i}`, 8);
            this.results.set(variable, i);
            machine.memory.set(i, split(variable, 1)[0]);
        }
        if (machine.returned !== null) this.results.set(machine.returned = BitVec("returned", 32), null);
    }

    add(result, formula) {
        let others = [formula];
        if (result instanceof Near) {
            if (result.error.gt(64)) throw new Refused("this allows too many results");
            [result, ...others] = result.terms();
        }
        if ([...variablesOf(...others)].some(x => this.results.has(x) && !this.covered.has(x))) throw new Refused("a formula has a result which nothing has proven before");
        const used = [...variablesOf(result)].filter(x => this.results.has(x));
        for (const { values, after, returned } of this.machine.rehearsals) {
            const inputs = valuesIn(values, result);
            const found = new Map(used.map(x => [x, BitVecVal(this.results.get(x) === null ? returned : after.get(this.results.get(x)), x.size)]));
            const value = numbers => simplify(substitute(result, [...inputs, ...numbers])), usual = value(found);
            for (const [x, number] of found) {
                if (!this.covered.has(x) && value(new Map(found).set(x, simplify(number.xor(128)))) !== usual) this.covered.add(x);
            }
        }
    }

    finish() {
        const missing = [...this.results].filter(([x]) => !this.covered.has(x)).map(([, address]) => address);
        if (missing.length) throw new Refused(`nothing says what ${missing.includes(null) ? "it returns" : named(this.machine.module, missing)} should be`);
    }
}

/** Go through the statements again, with unknown results. */
function checkWrites(f, values, groups) {
    const rest = groups.values(), coverage = [];
    function* execute() {
        for (const machine of rest.next().value) {
            if (!machine.rehearsals.length) continue;
            coverage.push(new Coverage(machine));
            yield machine;
        }
    }
    for (const [result, formula] of statements(f(execute, ...values))) coverage.at(-1)?.add(result, formula);
    for (const x of coverage) x.finish();
}

/** Pairs of results and formulas, which can be numbers. Cuts can follow, see provenInParts(). A condition has to be true, and
 * a Near has everything in itself. */
function* statements(results) {
    for (const x of results) yield isTerm(x) ? [x, BoolVal(true)] : x instanceof Near ? [x, null] : [x[0], term(x[1], x[0].size), x[2]];
}

/** The values of all rehearsals, and some more that the proof has chosen: four of them can have the same sign by chance. */
function examplesOf(machine) {
    if (!machine.examples) {
        machine.examples = machine.rehearsals.map(({ values }) => values);
        const isRight = values => machine.assumptions.every(x => x.holds(numbers(x.terms(), values))) && isMet(machine.condition(), values);
        for (let i = 0; machine.choose && i < 300 && machine.examples.length < 16; i++) {
            const chosen = machine.choose(), values = new Map([...machine.inputs].map(x => [x, BitVecVal(chosen[x.name] ?? random.bits(x.size), x.size)]));
            if (isRight(values)) machine.examples.push(values);
        }
    }
    return machine.examples;
}

/** How far a result can be from a real number */
function checkNear(near, machine, known) {
    // A single example against a claim is enough. The solver could need long to find one. Many results have the same claims.
    const isWrong = claim => examplesOf(machine).some(values => isFalse(simplify(substitute(claim, values))));
    const certain = claim => {
        if (machine.refuted.has(claim)) return false;
        if (!isWrong(claim) && proven([machine.condition(), claim, BoolVal(true), []], known)) return true;
        machine.refuted.add(claim);
        return false;
    };
    let most;
    // The solver only has to look at this if it's true for some numbers.
    const isNothing = ({ values }) => {
        const [result, ...others] = numbers(near.terms(), values);
        return result === 0n || near.where !== null && others.at(-1) === 0n;
    };
    try {
        machine.meanings ??= new Meaning(machine.assumptions.flatMap(x => x.known));
        if (machine.rehearsals.every(isNothing) && near.isNothing(machine.meanings, certain)) return Fraction.of(0);
        most = near.largestError(machine.meanings, certain);
    } catch (reason) {
        if (reason instanceof Unclear) throw new Refused(`nobody knows how large the error can be: ${reason.message}`);
        throw reason;
    }
    return most;
}

/** The solver and reals.mjs have to be right about numbers. claims: all results of a run, each with its number, and with
 * its formula or its largest error */
function checkExamples(claims, values) {
    const exact = claims.filter(([, result]) => !(result instanceof Near)).map(([i, result, formula]) => [i, result.eq(formula)]);
    if (!isMet(And(exact.map(([, claim]) => claim)), values)) throw new Refused(`result ${exact.find(([, claim]) => !isMet(claim, values))[0]} is not what its formula says for ${[...values].slice(0, 40).map(([x, value]) => `${x.name} = ${value.value}`).join(", ")}`);
    const near = claims.filter(([, result]) => result instanceof Near).map(([i, result, most]) => [i, result, most, result.terms()]);
    const found = numbers(near.flatMap(([, , , terms]) => terms), values);
    let at = 0;
    for (const [i, result, most, terms] of near) {
        if (result.errorFor(found.slice(at, at += terms.length)).gt(most)) throw new Refused(`result ${i} is further away from its formula than reals.mjs says`);
    }
}

/** The solver has to refuse a formula which is wrong for one input only. */
export function checkDoubt([path, result, formula, before, cuts], machine) {
    const here = And(valuesIn(random.one(machine.rehearsals).values, path, result, formula).map(([x, value]) => x.eq(value)));
    const wrong = formula.sort.isBool ? And(formula, Not(here)) : If(here, formula.xor(1), formula);
    if (isRight([path, result, wrong, before, cuts], new Set(), SHORT_LIMIT)) throw new Refused("the solver accepts a wrong formula, too");
}

/** A split proof numbers its paths afresh for each call. Coverage must
 * use the same partition, including when just one part is missing. */
function* casesOf(module, name, prepare, values) {
    let way = 0;
    for (const machine of run(module, name, prepare, decisions => new Recorder(module, decisions))) {
        if (!values.part || way++ % values.part[1] === values.part[0]) yield machine;
    }
}

/** The machines after all runs, without any proof */
export function follow(module, name, f, values) {
    const machines = [];
    function* execute(prepare) {
        for (const machine of casesOf(module, name, prepare, values)) {
            if (machine.returned !== null) machine.returned = term(machine.returned, 32);
            rehearse(machine, values.part ? 4 : 1);
            machines.push(machine);
            yield machine;
        }
    }
    for (const _ of f(execute, ...values)); // The formulas prepare the next run.
    return machines;
}

/** Only compare results with their formulas for `count` random inputs on each way, without any proof. replay.mjs then compares the
 * formulas with the compiled function. Returns how many comparisons there were, and the machines after all runs. */
function sample(module, name, f, values, count) {
    const machines = [];
    let compared = 0;
    function* execute(prepare) {
        for (const machine of casesOf(module, name, prepare, values)) {

            if (machine.returned !== null) machine.returned = term(machine.returned, 32);
            machine.claims = [];
            rehearse(machine, count);
            machines.push(machine);
            yield machine;
        }
    }
    for (const [result, formula] of statements(f(execute, ...values))) {
        // What a formula says before the first run is only about its own numbers.
        machines.at(-1)?.claims.push([compared, result, result instanceof Near ? result.error : formula]);
        compared++;
    }
    for (const { claims, rehearsals } of machines) for (const { values } of rehearsals) if (claims.length) checkExamples(claims, values);
    if (!machines.some(machine => machine.rehearsals.length)) throw new Refused("nothing was executed");
    return { compared, machines };
}

/** Check the full statement on this path, including any answers supplied to
 * calls. A disagreement on intermediate values alone does not refute it. */
function refuseExample([path, result, formula], machine, i) {
    if (isTrue(normal(result.eq(formula)))) return;
    for (const { values } of machine.rehearsals) {
        if (!isMet(result.ne(formula), values) || !isMet(path, values)) continue;
        const inputs = valuesIn(values, path, result, formula);
        throw new Refused(`result ${i} is wrong for ${inputs.map(([x, v]) => `${x.name} = ${v.value}`).join(", ") || "zeros"}`);
    }
}

/** Returns the statements, and the machines after all runs. */
function prove(module, name, f, values) {
    const groups = [], unfinished = new Set(), known = new Set(), proof = [];
    let worst = null; // of the results that are further away from a real number than the proof says
    function* execute(prepare) {
        const group = [];
        groups.push(group);
        unfinished.add(group);
        for (const machine of casesOf(module, name, prepare, values)) {

            Object.assign(machine, { before: [], meanings: null, claims: [], refuted: new Set() });
            if (machine.returned !== null) machine.returned = term(machine.returned, 32);
            checkReads(machine);
            rehearse(machine);
            group.push(machine);
            yield machine;
        }
        unfinished.delete(group);
    }
    for (const [result, formula, cuts] of statements(f(execute, ...values))) {
        const machine = groups.at(-1)?.at(-1);
        if (result instanceof Near) {
            if (machine.rehearsals.length) { // Without them, it's impossible to get here.
                const most = checkNear(result, machine, known);
                machine.claims.push([proof.length, result, most]);
                if (most.gt(result.error) && (!worst || most.sub(result.error).gt(worst.most.sub(worst.error)))) worst = { most, error: result.error };
            }
            proof.push([null, machine]);
            continue;
        }
        if (machine?.assumptions.length) throw new Refused("only reals.mjs knows what the proof assumes");
        const statement = [machine ? machine.condition() : BoolVal(true), result, formula, machine ? [...machine.before] : [], cuts];
        // For calls replaced by functions of their inputs, different answers can make
        // a wrong choice immediately visible, even on a path too large to solve at once.
        if (machine && !machine.isReal) refuseExample(statement, machine, proof.length);
        if (!isRight(statement, known)) {
            if (machine?.isReal) refuseExample(statement, machine, proof.length);
            const example = exampleAgainst(statement);
            throw new Refused(example === null ? `z3 didn't decide whether result ${proof.length} is right` : `result ${proof.length} is wrong for ${example}`);
        }
        if (machine) {
            machine.claims.push([proof.length, result, formula]);
            if (result.parts.length) machine.before.push([variablesOf(result), result, anythingLike(result)]);
        }
        proof.push([statement, machine]);
    }
    if (worst) throw new Refused(`can be wrong by ${worst.most.toNumber().toFixed(4)}, not only by ${worst.error.toNumber().toFixed(4)}`);
    if (unfinished.size) throw new Refused("there are more ways than those that it looks at");
    if (!groups.length || !groups.every(group => group.some(machine => machine.rehearsals.length))) throw new Refused("nothing was executed");
    for (const machine of groups.flat()) for (const { values } of machine.rehearsals) checkExamples(machine.claims, values);
    const checked = proof.filter(([statement, machine]) => statement && machine?.rehearsals.length);
    if (checked.length) checkDoubt(...random.one(checked));
    return { proof, groups };
}

/* ---- Ways through the code ---- */

/** All instructions that decide where to go: their function, their number in it, the ways that need a proof, and what they
 * depend on */
export function branches(module) {
    const found = new Map();
    for (const [name, body] of module.all) {
        let count = 0;
        // sizes has the variables that belong to flags, see sizeIn().
        const sizes = new Map(), enter = items => items.forEach((item, i) => {
            if (!Array.isArray(item)) return;
            if (["if", "br_if", "br_table"].includes(item[0])) {
                let ways = item[0] === "br_table" ? new Set(item.slice(1).filter(x => typeof x === "string")) : new Set([true, false]);
                const parts = item.slice(1).filter(x => Array.isArray(x) && x[0] !== "result");
                const [condition, after] = item[0] === "if" ? [parts[0], parts[1].slice(1)] : [parts.at(-1), items.slice(i + 1)];
                const length = after[0]?.at(-1), size = sizeIn(condition, sizes);
                // The other way only skips zero bytes.
                if (["memory.copy", "memory.fill"].includes(after[0]?.[0]) && length[0] === "local.get" && length[1] === size) ways = new Set([item[0] === "if"]);
                found.set(item, [name, count++, ways, condition]);
            }
            enter(item);
            if (item[0] !== "local.set" && item[0] !== "local.tee") return;
            // Forget everything about the variable that has changed.
            for (const [flag, size] of [...sizes]) if (item[1] === flag || item[1] === size) sizes.delete(flag);
            const size = item[2][0] === "i32.eqz" ? sizeIn(item[2], sizes) : null;
            if (size) sizes.set(item[1], size);
        });
        enter(body);
    }
    return found;
}

/** The variable that a condition compares with zero. sizes has the ones that belong to flags. */
function sizeIn(condition, sizes) {
    while (condition[0] === "i32.eqz" || condition[0] === "local.tee" && condition[2][0] === "i32.eqz") condition = condition.at(-1);
    return condition[0] === "local.tee" || condition[0] === "local.get" ? sizes.get(condition[1]) ?? condition[1] : null;
}

const textOf = item => typeof item === "string" ? item : `(${item.map(textOf).join(" ")})`;

/** Where machines have gone at the branches of a subject. A way is a list: the subject, the function, the number of the
 * branch, and what it has chosen. */
export function waysOf(subject, machines) {
    const places = branches(moduleOf(subject)), all = [];
    for (const machine of machines) {
        for (const [item, ways] of machine.ways) if (places.has(item)) for (const way of ways) all.push([subject, ...places.get(item).slice(0, 2), way]);
    }
    return all;
}

/** The ways which no proof goes, at branches that some proof reaches. All other branches are behind one of these ways. */
export function* unseen(ways) {
    const gone = new Set(ways.map(way => way.join())), reached = new Set(ways.map(way => way.slice(0, 3).join()));
    for (const subject of [...new Set(ways.map(([subject]) => subject))].sort()) {
        for (const [name, place, possible, condition] of branches(moduleOf(subject)).values()) {
            if (!reached.has([subject, name, place].join())) continue;
            for (const way of [...possible].sort()) if (!gone.has([subject, name, place, way].join())) yield [name.slice(1), `${way}: ${textOf(condition)}`, subject];
        }
    }
}

/* ---- One proof ---- */

const MODULES = new Map();
let directory;

/** Where the subjects are */
export function useDirectory(name) {
    directory = name;
}

export function moduleOf(subject) {
    if (!MODULES.has(subject)) MODULES.set(subject, new Module(readFileSync(`${directory}/${subject}.wat`, "latin1"), readFileSync(`${directory}/${subject}.map`, "utf8")));
    return MODULES.get(subject);
}

/** One proof in a thread of its own: either why it's refused, or how many results there are, its time in seconds, the runs
 * for replay.mjs, the ways that it has seen, and the functions that it has looked at. For the kind "ways", it's only the
 * ways, and for "sample" only the results and the runs, with other numbers for each SEED. file: where the formulas of this proof are, and nothing else (see slices.mjs). */
export async function work({ kind, file, title }, folder) {
    useDirectory(folder);
    const { PROOFS, FAULTS } = await import(file), found = (FAULTS ?? PROOFS).filter(x => x.title === title);
    if (found.length !== 1) throw new Error(`${file} has ${found.length} proofs with the name ${title}`);
    const [{ subject, name, f, values, limits = false }] = found;
    random.seed(kind === "sample" ? `${title} ${process.env.SEED ?? 1}` : title);
    forget();
    keepLimits(limits);
    const module = moduleOf(subject), start = process.threadCpuUsage();
    module.seen.clear();
    try {
        // Nothing leads to a way without an example.
        const waysIn = machines => waysOf(subject, machines.filter(machine => machine.rehearsals.length));
        if (kind === "ways") return { ways: waysIn(follow(module, name, f, values)) };
        if (kind === "sample") {
            const { compared, machines } = sample(module, name, f, values, Number(process.env.COUNT ?? 4)), { user, system } = process.threadCpuUsage(start);
            return { results: compared, seconds: (user + system) / 1e6, runs: machines.flatMap(machine => recorded(machine, subject)) };
        }
        const { proof, groups } = prove(module, name, f, values), machines = groups.flat(), runs = machines.flatMap(machine => recorded(machine, subject));
        checkWrites(f, values, groups);
        const { user, system } = process.threadCpuUsage(start);
        return { results: proof.length, seconds: (user + system) / 1e6, runs, ways: waysIn(machines), called: [...module.seen].sort() };
    } catch (reason) {
        // z3 has no memory left, or something like that. Nobody can use this thread anymore.
        if (reason instanceof WebAssembly.RuntimeError) throw reason;
        // Everything else is a fault in these tools, whose place helps to find it.
        const isUsual = reason instanceof Refused || reason instanceof Stuck;
        return { refused: `${title}: ${isUsual ? reason.message : reason.stack}`.slice(0, 2000) };
    }
}
