// Prove for all samples that functions of the package compute what formulas.mjs says.
//
//     prove.mjs DIRECTORY [NAME...]
//     prove.mjs --subjects [NAME...]    which subjects of kernels.c this needs
//     prove.mjs --ways DIRECTORY        only whether all proofs together go everywhere
//
// The directory has these as text, from wasm-dis, and maps of their static variables, from the linker. A proof is about
// the compiled code, for the sizes used here. It shows that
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
//
// prove.sh keeps proven.json. Proofs in there aren't repeated as long as the compiled code of their subject, all
// formulas and these tools stay the same.
import { createHash } from "node:crypto";
import { existsSync, readFileSync, writeFileSync } from "node:fs";
import { join as path } from "node:path";
import { receiveMessageOnPort } from "node:worker_threads";
import { FAULTS, UNSEEN } from "./faults.mjs";
import { ABOVE, IN, KEEP_LIMITS, LAST, MORE, OUT, PROOFS, RELIES } from "./formulas.mjs";
import { KNOWN } from "./instructions.mjs";
import { NEVER, TESTED } from "./never.mjs";
import { answers } from "./pool.mjs";
import * as random from "./random.mjs";
import { Meaning, Near, Unclear } from "./reals.mjs";
import { Machine, Module, Stuck, isKnown, join, keepLimits, most, run, setRange, span, split, term } from "./symbolic.mjs";
import {
    And, BitVec, BitVecVal, BoolVal, Concat, Const, Extract, FreshConst, If, Not, Op, Solver, ULE, VERSION, cache, forget, isTerm, isFalse, isTrue, onlyBits, simplify, substitute, ZeroExt,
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

/** The condition that two terms differ. What is calculated in both of them can be any number in its range: this is more
 * than necessary, but simple. */
function different(a, b) {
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
    return And(...[...variables.values()].map(inRange), results[0].ne(results[1]));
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
    // What is hard in the first way is often the same for many results. So this has as many steps as the others, when none
    // of them is easy.
    const asked = new Map();
    for (const [steps, ways] of [[Math.min(SHORT_LIMIT, limit), [alone, usual]], [limit, [alone, usual, plain, exact]]]) {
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
        const cuts = group.map(({ term, low, high, same, few }) => ({ term: later(term), same: same && later(same), low, few, high: high === undefined ? null : isTerm(high) ? later(high) : BitVecVal(high, term.size) }))
            .filter(({ term }) => !term.isVariable); // It has been cut already.
        const own = new Set(cuts.flatMap(({ term }) => partsOf(term).slice(1)));
        const parts = [...new Set([path, result].flatMap(x => partsOf(x)))].filter(x => x.size >= 4 && x.size <= 64 && !x.isVariable && x.value === null && !own.has(x));
        const some = Array.from({ length: SAMPLES }, () => {
            const values = new Map([...variablesOf(path, result, ...cuts.map(x => x.term), ...ranges.map(x => x.high))].map(x => [x, BitVecVal(random.bits(x.size), x.size)]));
            for (const { variable, low, high } of ranges) values.set(variable, BitVecVal(random.between(low, Number(numbers([high], values)[0])), variable.size));
            return numbers([...cuts.map(x => x.term), ...parts], values);
        });
        const replaced = new Map(), here = And(path, ...conditions), next = [];
        for (const [k, { term, low, high, same, few }] of cuts.entries()) {
            parts.forEach((part, i) => {
                if (replaced.has(part) || !some.every(values => values[cuts.length + i] === values[k])) return;
                if (proven([here, part, fit(term, part.size), []], known, limit)) replaced.set(part, fit(term, part.size));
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

/** Inputs for which the formula is wrong */
function exampleAgainst([path, result, formula]) {
    using solver = new Solver("QF_BV", LIMIT);
    solver.add(withoutFloats(And(path, result.ne(formula))));
    if (solver.check() !== "sat") return "some input, which z3 did not find";
    return [...variablesOf(result, formula)].map(x => [x.name, solver.value(x)]).filter(([, value]) => value.value).map(([name, value]) => `${name} = ${value.value}`).join(", ") || "zeros";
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

/** How far a result can be from a real number */
function checkNear(near, machine, known) {
    const certain = claim => proven([machine.condition(), claim, BoolVal(true), []], known);
    let most;
    try {
        machine.meanings ??= new Meaning(machine.assumptions.flatMap(x => x.known));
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
    if (!isMet(And(exact.map(([, claim]) => claim)), values)) throw new Refused(`result ${exact.find(([, claim]) => !isMet(claim, values))[0]} is not what the solver says`);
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

/** The machines after all runs, without any proof */
function follow(module, name, f, values) {
    const machines = [];
    function* execute(prepare) {
        for (const machine of run(module, name, prepare, decisions => new Recorder(module, decisions))) {
            if (machine.returned !== null) machine.returned = term(machine.returned, 32);
            rehearse(machine, 1);
            machines.push(machine);
            yield machine;
        }
    }
    for (const _ of f(execute, ...values)); // The formulas prepare the next run.
    return machines;
}

/** Returns the statements, and the machines after all runs. */
function prove(module, name, f, values) {
    const groups = [], unfinished = new Set(), known = new Set(), proof = [];
    let worst = null; // of the results that are further away from a real number than the proof says
    function* execute(prepare) {
        const group = [];
        let way = 0;
        groups.push(group);
        unfinished.add(group);
        for (const machine of run(module, name, prepare, decisions => new Recorder(module, decisions))) {
            if (values.part && way++ % values.part[1] !== values.part[0]) continue; // Another part of this case proves it.
            Object.assign(machine, { before: [], meanings: null, claims: [] });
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
        if (!isRight(statement, known)) throw new Refused(`result ${proof.length} is wrong for ${exampleAgainst(statement)}`);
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

/* ---- Everything ---- */

/** All instructions that decide where to go: their function, a number, the ways that need a proof, and what they depend
 * on */
export function branches(module) {
    const found = new Map();
    for (const [name, body] of module.functions) {
        // sizes has the variables that belong to flags, see sizeIn().
        const sizes = new Map(), enter = items => items.forEach((item, i) => {
            if (!Array.isArray(item)) return;
            if (["if", "br_if", "br_table"].includes(item[0])) {
                let ways = item[0] === "br_table" ? new Set(item.slice(1).filter(x => typeof x === "string")) : new Set([true, false]);
                const parts = item.slice(1).filter(x => Array.isArray(x) && x[0] !== "result");
                const [condition, after] = item[0] === "if" ? [parts[0], parts[1].slice(1)] : [parts.at(-1), items.slice(i + 1)];
                const count = after[0]?.at(-1), size = sizeIn(condition, sizes);
                // The other way only skips zero bytes.
                if (["memory.copy", "memory.fill"].includes(after[0]?.[0]) && count[0] === "local.get" && count[1] === size) ways = new Set([item[0] === "if"]);
                found.set(item, [name, found.size, ways, condition]);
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
 * for replay.mjs, and the ways that it has seen. For the kind "ways", it's only these. */
export function work({ kind, number }, folder) {
    useDirectory(folder);
    const { title, subject, name, f, values } = (kind === "fault" ? FAULTS : PROOFS)[number];
    random.seed(title);
    forget();
    keepLimits(KEEP_LIMITS.has(f.name));
    const module = moduleOf(subject), start = process.threadCpuUsage();
    try {
        // Nothing leads to a way without an example.
        const waysIn = machines => waysOf(subject, machines.filter(machine => machine.rehearsals.length));
        if (kind === "ways") return { ways: waysIn(follow(module, name, f, values)) };
        const { proof, groups } = prove(module, name, f, values), machines = groups.flat(), runs = machines.flatMap(machine => recorded(machine, subject));
        checkWrites(f, values, groups);
        const { user, system } = process.threadCpuUsage(start);
        return { results: proof.length, seconds: (user + system) / 1e6, runs, ways: waysIn(machines) };
    } catch (reason) {
        // z3 has no memory left, or something like that. Nobody can use this thread anymore.
        if (reason instanceof WebAssembly.RuntimeError) throw reason;
        // Everything else is a fault in these tools, whose place helps to find it.
        const isUsual = reason instanceof Refused || reason instanceof Stuck;
        return { refused: `${title}: ${isUsual ? reason.message : reason.stack}`.slice(0, 2000) };
    }
}

/** A pattern where * is anything, and ? any character */
const patternOf = text => new RegExp(`^${text.replace(/[.+^${}()|[\]\\]/g, "\\$&").replaceAll("*", ".*").replaceAll("?", ".")}$`, "s");

/** Whether all proofs together go everywhere, and never.mjs names the other ways */
function checkWays(ways) {
    const open = [...unseen(ways)], named = new Set(), problems = [];
    // Each of the functions has to need it, not only one of them.
    for (const [names, pattern] of NEVER) {
        for (const name of names.split(" ")) {
            const found = open.filter(([other, way]) => other === name && patternOf(pattern).test(way));
            found.forEach(item => named.add(item));
            if (!found.length) problems.push(`never.mjs has ${pattern} for ${name}, but nothing like that is left.`);
        }
    }
    for (const [name, , patterns] of TESTED) {
        for (const [pattern, { length }] of Map.groupBy(patterns, x => x)) {
            const found = open.filter(([other, way]) => other === name && patternOf(pattern).test(way.replace(/\$\d+/g, "$")));
            found.forEach(item => named.add(item));
            if (found.length !== length) problems.push(`never.mjs has ${pattern} for ${name} ${length} times, but the code has it ${found.length} times.`);
        }
    }
    problems.push(...open.filter(item => !named.has(item)).map(([name, way]) => `${name}: no proof goes where this is ${way}`.slice(0, 300)));
    problems.forEach(problem => console.log(problem));
    return !problems.length;
}

function stop(reason) {
    console.error(reason);
    process.exit(1);
}

/** Everything in faults.mjs has to have the right answer. */
async function checkFaults() {
    const ways = [];
    for await (const [number, answer] of answers(import.meta.url, FAULTS.map((_, number) => ({ kind: "fault", number })), directory)) {
        const { reason, title } = FAULTS[number];
        if (reason === null ? answer.refused : !answer.refused?.includes(reason)) {
            stop(`faults.mjs says about ${title} "${reason ?? "this is right"}", but the answer was ${answer.refused ?? `${answer.results} results`}`);
        }
        ways.push(...answer.ways ?? []);
    }
    const names = new Set([...unseen(ways)].map(([name]) => name));
    if (!UNSEEN.every(name => names.has(name))) stop(`${UNSEEN} in faults.mjs has a way that no proof goes, and nobody has noticed it`);
    console.log(`${FAULTS.filter(({ reason }) => reason !== null).length} wrong functions and formulas are refused.`);
}

/** The code that some formulas rely on */
function checkSources() {
    const plain = text => text.replace(/\s+/g, "");
    for (const [name, file, text] of RELIES) {
        if (!plain(readFileSync(path(import.meta.dirname, "..", file), "utf8")).includes(plain(text))) stop(`${name} in formulas.mjs is only right if ${file} has this: ${text}`);
    }
}

/** What earlier runs have proven: for each proof, what that depended on, its time, how many results it has, and the ways
 * that it has seen */
class Proven {
    static FAULTS = "faults.mjs";
    #keys = new Map();

    constructor(file) {
        this.entries = file && existsSync(file) ? JSON.parse(readFileSync(file)) : {};
        const tools = ["prove", "formulas", "symbolic", "reals", "fraction", "random", "z3", "pool", "worker", "instructions", "faults", "replay"];
        this.tools = [VERSION, process.version, ...tools.map(name => readFileSync(path(import.meta.dirname, `${name}.mjs`)))];
    }

    key(subject) {
        if (!this.#keys.has(subject)) {
            const hash = createHash("sha256");
            // The map has the paths of its files, which may be temporary.
            const files = ["wat", "map"].map(kind => readFileSync(`${directory}/${subject}.${kind}`, "latin1").replaceAll(directory, ""));
            for (const part of [...this.tools, ...files]) hash.update(createHash("sha256").update(part).digest());
            this.#keys.set(subject, hash.digest("hex"));
        }
        return this.#keys.get(subject);
    }

    /** The entry if nothing has changed since then */
    get(name, subject) {
        const entry = this.entries[name];
        return entry?.key === this.key(subject) ? entry : null;
    }

    add(name, subject, { seconds = 0, results = 0, ways = [] } = {}) {
        this.entries[name] = { key: this.key(subject), seconds, results, ways };
    }

    /** How long a proof took the last time */
    seconds(name) {
        return this.entries[name]?.seconds ?? Infinity;
    }

    write() {
        const names = new Set([Proven.FAULTS, ...PROOFS.map(({ title }) => title)]);
        writeFileSync(`${directory}/proven.json`, JSON.stringify(Object.fromEntries(Object.entries(this.entries).filter(([name]) => names.has(name)))));
    }
}

/** The ways that these proofs go */
async function waysOfAll(proofs) {
    const ways = [], refused = [];
    for await (const [, answer] of answers(import.meta.url, proofs.map(({ number }) => ({ kind: "ways", number })), directory)) {
        if (answer.refused) refused.push(answer.refused);
        else ways.push(...answer.ways);
    }
    // All at once: this takes minutes.
    if (refused.length) stop(refused.join("\n"));
    return ways;
}

async function main([folder, ...names]) {
    const onlyWays = folder === "--ways";
    if (onlyWays) folder = names.shift();
    const proofs = PROOFS.map((proof, number) => ({ ...proof, number })).filter(({ title, name }) => !names.length || names.includes(title) || names.includes(name));
    if (!proofs.length) stop("There is no such proof.");
    if (folder === "--subjects") return console.log([...new Set(proofs.map(({ subject }) => subject))].sort().join(" "));
    useDirectory(folder);
    checkSources();
    const before = new Proven(process.env.PROVEN), ways = [], runs = [], totals = new Map(), todo = [];
    const refused = [];
    for (const proof of proofs) {
        const found = before.get(proof.title, proof.subject);
        if (found) ways.push(...found.ways);
        else todo.push(proof);
    }
    if (todo.length < proofs.length) console.log(`${proofs.length - todo.length} cases are proven already for the same code and formulas.`);
    // Start with the slowest ones, so that no CPU has to wait for them at the end.
    todo.sort((a, b) => before.seconds(b.title) - before.seconds(a.title) || 0);
    for (const { name } of todo) totals.set(name, { left: (totals.get(name)?.left ?? 0) + 1, cases: 0, refused: 0, results: 0, seconds: 0 });
    if (onlyWays) {
        if (!checkWays([...ways, ...await waysOfAll(todo)])) stop("So nothing was proven. More cases in formulas.mjs can go there, or never.mjs says why nothing does.");
        return console.log("The proofs together go each way of the code.");
    }
    if (!before.get(Proven.FAULTS, "FAULTS")) {
        await checkFaults();
        before.add(Proven.FAULTS, "FAULTS");
    }
    for await (const [i, answer] of answers(import.meta.url, todo.map(({ number }) => ({ kind: "proof", number })), folder)) {
        const { title, subject, name } = todo[i], total = totals.get(name);
        total.left--;
        total.cases++;
        if (answer.refused) {
            console.log(answer.refused);
            refused.push(answer.refused);
            total.refused++;
        } else {
            before.add(title, subject, answer);
            total.results += answer.results;
            total.seconds += answer.seconds;
            runs.push(...answer.runs);
            ways.push(...answer.ways);
        }
        if (!total.left) console.log(total.refused ? `${name}: ${total.refused} of ${total.cases} cases REFUSED` : `${name}: ${total.cases} cases, ${total.results} results, ${total.seconds.toFixed(1)} s`);
    }
    before.write();
    writeFileSync(`${folder}/runs.json`, JSON.stringify(runs));
    // prove.sh repeats this at its end. Nobody knows which ways the refused cases go, so there is nothing to say about that.
    writeFileSync(`${folder}/refused.txt`, refused.length ? `REFUSED cases: ${refused.length}\n${refused.map(text => `${text.slice(0, 300)}\n`).join("")}` : "");
    process.exitCode = refused.length || (!names.length && !checkWays(ways)) ? 1 : 0;
}

if (import.meta.main) await main(process.argv.slice(2));
