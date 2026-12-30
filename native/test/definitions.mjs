// Are the formulas for WebP and PNG those of the definitions in Lean?
//
//     node native/test/definitions.mjs [NAME...]
//
// formulas.mjs says what the compiled code has to compute, and native/proofs/Spec what a file means. The program
// native/proofs/Terms.lean turns parts of the definition into terms with a few operations only, and definitions.txt has
// them:
//
//     cd native/proofs && lake exe terms > ../test/definitions.txt
//
// Here, z3 proves for all inputs that the formulas yield the same. The proofs about the code use exactly these
// functions of formulas.mjs.
import { readFileSync } from "node:fs";
import { join } from "node:path";
import {
    ADD_GREEN, FILTERS, JPEG_PLACES, LOSSLESS_MODES, MODES, averageColumns, averageRows, columnsOf, crossedPixel, difference, edges, jpegBack, jpegBehind, jpegFile, jpegFirst, jpegSecond, jpegWritten, limitsFor, losslessPrediction, low8, many, neighbours, pixel, predicted, predictionAt, predictionFor, range, rowsOf, shareOf, smoothed,
    subblock, unfiltered, whole,
} from "./formulas.mjs";
import { proven, provenInParts } from "./prove.mjs";
import { turned } from "./reals.mjs";
import { LANES, lowest } from "./symbolic.mjs";
import { And, BitVec, BitVecVal, BoolVal, Extract, If, Not, Or, SignExt, UDiv, ZeroExt, substitute } from "./z3.mjs";

/* ---- Terms of Lean ---- */

const LEAST = -(2n ** 31n), MOST = 2n ** 31n - 1n;
const smallest = values => values.reduce((a, b) => a < b ? a : b), largest = values => values.reduce((a, b) => a > b ? a : b);

/** A number of Lean, which has no limits, as 32 bits with a sign. That is only right as long as it's in their range. */
function numberOf(term, low, high) {
    if (low < LEAST || high > MOST) throw new Error(`a number can be from ${low} to ${high}`);
    return { term, low, high };
}

/** What an operation says about its parts. Numbers know their range. Conditions have only a term. */
const OPERATIONS = {
    "+": (a, b) => numberOf(a.term.add(b.term), a.low + b.low, a.high + b.high),
    "-": (a, b) => numberOf(a.term.sub(b.term), a.low - b.high, a.high - b.low),
    "neg": a => numberOf(a.term.neg(), -a.high, -a.low),
    "*": (a, b) => {
        const products = [a.low * b.low, a.low * b.high, a.high * b.low, a.high * b.high];
        return numberOf(a.term.mul(b.term), smallest(products), largest(products));
    },
    "/": (a, b) => {
        if (a.low < 0n || b.low !== b.high || b.low <= 0n) throw new Error("only numbers from 0 on can be divided, by a constant one");
        const places = b.low.toString(2).length - 1, isPower = b.low === 1n << BigInt(places);
        return numberOf(isPower ? a.term.shr(places) : UDiv(a.term, b.term), a.low / b.low, a.high / b.low);
    },
    ">>": (a, b) => {
        if (b.low !== b.high || b.low < 0n || b.low > 31n) throw new Error("nobody knows how far this is shifted");
        return numberOf(a.term.shr(b.term), a.low >> b.low, a.high >> b.low);
    },
    // As the division by such a number, this rounds down.
    "%": (a, b) => {
        if (b.low !== b.high || b.low <= 0n || b.low & b.low - 1n) throw new Error("nobody needs this remainder");
        return a.low >= 0n && a.high < b.low ? a : numberOf(a.term.and(b.term.sub(1)), 0n, b.low - 1n);
    },
    // Half of a number, rounded towards zero
    "tdiv": (a, b) => {
        if (b.low !== 2n || b.high !== 2n) throw new Error("only halves are rounded like this");
        return numberOf(If(a.term.lt(0), a.term.neg().shr(1).neg(), a.term.shr(1)), a.low / 2n, a.high / 2n);
    },
    // A limit that is never reached isn't there.
    "min": (a, b) => a.high <= b.low ? a : b.high <= a.low ? b : numberOf(If(a.term.lt(b.term), a.term, b.term), smallest([a.low, b.low]), smallest([a.high, b.high])),
    "max": (a, b) => a.low >= b.high ? a : b.low >= a.high ? b : numberOf(If(a.term.lt(b.term), b.term, a.term), largest([a.low, b.low]), largest([a.high, b.high])),
    "abs": a => numberOf(If(a.term.lt(0), a.term.neg(), a.term), a.low > 0n ? a.low : a.high < 0n ? -a.high : 0n, largest([-a.low, a.high])),
    // A negative number becomes 0.
    "toNat": a => numberOf(If(a.term.lt(0), 0, a.term), largest([a.low, 0n]), largest([a.high, 0n])),
    "if": (condition, a, b) => numberOf(If(condition.term, a.term, b.term), smallest([a.low, b.low]), largest([a.high, b.high])),
    "<=": (a, b) => ({ term: a.term.le(b.term) }),
    "<": (a, b) => ({ term: a.term.lt(b.term) }),
    "==": (a, b) => ({ term: a.term.eq(b.term) }),
    "and": (a, b) => ({ term: And(a.term, b.term) }),
    "or": (a, b) => ({ term: Or(a.term, b.term) }),
    "not": a => ({ term: Not(a.term) }),
};

/** The results of a definition as 32 bits. inputs: lists of numbers with 32 bits, their lowest and their highest value */
function resultsOf(lines, inputs) {
    const found = [];
    for (const line of lines) {
        const [name, ...rest] = line.split(" ");
        if (name === "->") return rest.map(i => found[i].term);
        if (name === "=") found.push(numberOf(BitVecVal(Number(rest[0]), 32), BigInt(rest[0]), BigInt(rest[0])));
        else if (name === "in") {
            const [values, low, high] = inputs[rest[0]];
            found.push(numberOf(values[rest[1]], BigInt(low), BigInt(high)));
        } else found.push(OPERATIONS[name](...rest.map(i => found[i])));
    }
    throw new Error("a definition has no results");
}

const blocksIn = text => Object.fromEntries(text.trim().split("\n\n").map(block => {
    const [name, ...lines] = block.split("\n");
    return [name, lines];
}));

/* ---- What they are compared with ---- */

const bytes = (name, count) => many(count, i => BitVec(`${name}${i}`, 8));
const words = (name, count) => many(count, i => BitVec(`${name}${i}`, 16));
const samples = list => [list.map(whole), 0, 255];
const shorts = list => [list.map(x => SignExt(16, x)), -32768, 32767];
const byRows = list => many(list.length / 4, y => list.slice(4 * y, 4 * y + 4));
const fits = x => And(x.ge(-32768), x.le(32767));

/** The loop filter at one place of an edge. old: samples, less 128 */
function edge(old, limits, outer) {
    const seen = ["used", "rough", "change"].map(name => BitVec(name, 8)), out = bytes("out", 8);
    const found = new Map(smoothed(old, seen, out, limits, outer));
    // What the code finds out first is in what it does then.
    const swaps = [];
    for (const x of seen) swaps.push([x, substitute(found.get(x), swaps)]);
    return out.map(x => whole(substitute(found.get(x), swaps)));
}

/** Eight samples less 128, as inputs of a definition, and what is known about them */
function atEdge() {
    const old = many(8, i => BitVec(`x${i}`, 32));
    return { old, x: [old.map(x => x.add(128)), 0, 255], known: And(old.flatMap(x => [x.ge(-128), x.le(127)])) };
}

/** Pixels as lists of bytes, by their names */
const pixels = (...names) => Object.fromEntries(names.map(name => [name, bytes(name, 4)]));
const inputsOf = lists => Object.fromEntries(Object.entries(lists).map(([name, list]) => [name, samples(list)]));

/** A byte on the way, see provenInParts() */
const byte = term => ({ term, low: 0, high: 255 });

/** The distances of two pixels to another one, for the prediction that compares their sums. convert: how the formula writes a byte */
const distances = (left, above, corner, convert) => [[...left, ...above].map((x, i) => byte(difference(convert(x), convert(corner[i % 4]))))];

const near = () => ({ above: bytes("above", 8), left: bytes("left", 4), corner: bytes("corner", 1) });

/** For each definition, its inputs, what the formulas say, and what has to be true for the inputs. The last item can have values on the
 * way, see provenInParts(). Words in parentheses tell apart those that are about the same definition. */
const COMPARED = {
    ...Object.fromEntries([["mbFilter", 1], ["subblockFilter", 0]].map(([name, outer]) => [name, () => {
        const { old, x, known } = atEdge(), limit = bytes("limit", 3);
        // The code compares with a number that is larger by one. The largest ones are those that thresholds() can give, see below.
        return [{ x, limit: samples(limit) }, edge(old, [limit[0], limit[1], limit[2].add(1)], outer), () => And(known, whole(limit[0]).le(193), whole(limit[2]).le(2))];
    }])),
    // The simple filter is the other one without the second limit, and as if all edges were rough.
    ...Object.fromEntries([["inside", 0], ["between macroblocks", 1]].map(([where, outer]) => [`simpleSegment (${where})`, () => {
        const { old, x, known } = atEdge(), limit = bytes("limit", 1);
        return [{ x, limit: samples(limit) }, edge(old, [limit[0], BitVecVal(255, 8), BitVecVal(0, 8)], outer), () => And(known, whole(limit[0]).le(193))];
    }])),
    "thresholds": () => {
        const level = BitVec("level", 6);
        return [{ level: [[ZeroExt(26, level)], 0, 63], limit: null }, range(0, 8).flatMap(sharpness => {
            const [outer, inner, interior, rough] = limitsFor(level, sharpness, 0).map(whole);
            return [outer, inner, interior, rough.sub(1)];
        })];
    },
    "clamp255": () => {
        const x = words("x", 1);
        return [{ x: shorts(x) }, [whole(pixel(SignExt(16, x[0])))]];
    },
    ...Object.fromEntries(MODES.map(mode => [`subblock ${mode.toLowerCase()}`, () => {
        const { above, left, corner } = near();
        return [{ above: samples(above), left: samples(left), corner: samples(corner) }, subblock(mode, left.map(whole), whole(corner[0]), above.map(whole)).flat()];
    }])),
    ...Object.fromEntries([8, 16].flatMap(n => [["dc", 0, 0], ["dc", 1, 0], ["dc", 0, 1], ["dc", 1, 1], ["tm", 1, 1], ["v", 1, 1], ["h", 1, 1]].map(([mode, up, side]) => [`large ${n} ${mode} ${up} ${side}`, () => {
        const above = bytes("above", n), left = bytes("left", n), corner = bytes("corner", 1);
        const all = predicted(["dc", "tm", "v", "h"].indexOf(mode), above.map(whole), left.map(whole), whole(corner[0]), up, side);
        return [{ above: samples(above), left: samples(left), corner: samples(corner) }, all.flat()];
    }]))),
    "neighbours": () => {
        const [above, right, left, corner, inside] = [["above", 16], ["right", 4], ["left", 16], ["corner", 1], ["inside", 256]].map(([name, count]) => bytes(name, count).map(whole));
        const all = range(0, 16).map(k => neighbours(above, right, left, corner[0], (column, row) => inside[16 * row + column], k));
        const known = Object.entries({ above, right, left, corner, inside }).map(([name, list]) => [name, [list, 0, 255]]);
        return [Object.fromEntries(known), all.flatMap(x => [...x.above, ...x.left, x.corner])];
    },
    "edges": () => [{}, [8, 16].flatMap(n => range(0, 8).flatMap(k => edges(n, k & 4, k & 2, k & 1))).flatMap(e => [e.outer, e.vertical, e.at]).map(x => BitVecVal(x, 32))],
    // Between the two halves of a transform, all numbers have to fit into 16 bits. The definition refuses other files.
    ...Object.fromEntries([["dct", columnsOf, rowsOf], ["wht", averageColumns, averageRows]].flatMap(([name, columns, rows]) => [
        [`${name} columns`, () => {
            const x = words("x", 16);
            return [{ x: shorts(x) }, turned(columns(byRows(name === "dct" ? x : x.map(x => SignExt(16, x))))).flat(), fits];
        }],
        [`${name} rows`, () => {
            const x = words("x", 16);
            return [{ x: shorts(x) }, rows(turned(byRows(x.map(x => SignExt(16, x))))).flat().map(x => name === "dct" ? x.shr(3) : x)];
        }],
    ])),
    ...Object.fromEntries(range(0, 14).map(mode => [`lossless ${mode}`, () => {
        const all = pixels("left", "above", "right", "corner"), [left, above, right, corner] = Object.values(all).map(x => x.map(whole));
        return [inputsOf(all), predictionFor(mode, left, above, corner, right), () => BoolVal(true), mode === 11 ? distances(left, above, corner, x => low8(x).not()) : null];
    }])),
    ...Object.fromEntries(LOSSLESS_MODES.map(mode => [`lossless ${mode} (writing)`, () => {
        const all = pixels("left", "above", "right", "corner"), [left, above, , corner] = Object.values(all).map(x => x.map(whole));
        return [inputsOf(all), losslessPrediction(mode, left, above, corner), () => BoolVal(true), mode === 11 ? distances(left, above, corner, low8) : null];
    }])),
    ...Object.fromEntries(range(0, 6).map(i => [`lossless place ${i}`, () => {
        const all = pixels(..."abcde".slice(0, i)), done = Object.values(all).map(x => x.map(whole));
        return [inputsOf(all), predictionAt(10, i % 3, done.slice(i - i % 3), i < 3 ? null : done.slice(0, 3))];
    }])),
    "jpeg written": () => {
        const [strength, ...tables] = ["strength", "factor", "shift", "none", "weak"].map((name, i) => i ? many(64, k => ZeroExt(17, BitVec(`${name}${k}`, 15))) : words(name, 64).map(x => SignExt(16, x)));
        const [factors, shifts, nones, weaks] = tables, { levels, stays } = jpegWritten({ strengths: strength, factors, shifts, nones, weaks }), upTo15 = list => [list, 0, 32767];
        return [{ strength: [strength, -32768, 32767], factor: upTo15(factors), shift: upTo15(shifts), none: upTo15(nones), weak: upTo15(weaks) }, [...levels, ...stays.map(x => If(x, BitVecVal(1, 32), BitVecVal(0, 32)))]];
    },
    ...(() => {
        const any = (name, count = 64) => words(name, count).map(x => SignExt(16, x)), some = (name, bits, count = 64) => many(count, k => ZeroExt(32 - bits, BitVec(`${name}${k}`, bits)));
        const oneIf = x => If(x, BitVecVal(1, 32), BitVecVal(0, 32)), limits = some("limits", 31, 2), [rest, mean] = limits, all = { level: any("level"), kept: many(64, k => SignExt(30, BitVec(`kept${k}`, 2))), strength: any("strength"), waves: any("waves"), first: any("first"), behind: any("behind"),
            scale: some("scale", 15), eight: some("eight", 15), half: some("half", 15) };
        const inputs = (...names) => Object.fromEntries(names.map(name => [name, [all[name], ...(name === "kept" ? [-2, 1] : ["scale", "eight", "half"].includes(name) ? [0, 32767] : [-32768, 32767])]]));
        const given = { levels: all.level, kept: all.kept, strengths: all.strength, scales: all.scale, eights: all.eight, halves: all.half, rest, mean, waves: all.waves, first: all.first, behind: all.behind };
        // What the waves lose, and then the sums of its squares
        const cuts = (lost, sums) => [lost.map(term => ({ term, low: 0, high: 4095 })), sums.map(term => ({ term, low: 0, high: 2 ** 32 - 1 }))];
        return {
            "jpeg stays file": () => { const x = jpegFile(all.level, all.kept, all.eight); return [inputs("level", "kept", "eight"), JPEG_PLACES.map(at => x[at])]; },
            "jpeg stays back": () => { const x = many(8, i => SignExt(17, BitVec(`x${i}`, 15))); return [{ x: [x, -16384, 16383] }, jpegBack(x)]; },
            "jpeg stays behind": () => { const value = any("value", 1); return [{ value: [value, -32768, 32767] }, [jpegBehind(value[0])]]; },
            "jpeg stays first": () => {
                // Lean has all products with 32 bits, and gets numbers from 0 to 65535 from them. The code only calculates their lowest 16 bits.
                const x = jpegFirst(given), products = all.level.map((level, k) => LANES.mul(lowest(level, 16), lowest(all.eight[k], 16))), shifted = products.map(product => ZeroExt(16, product.add(0x8000)));
                const within = term => substitute(term, products.map((product, k) => [product, Extract(15, 0, shifted[k]).sub(0x8000)]));
                return [{ ...inputs("level", "kept", "strength", "scale", "eight", "half"), limits: [limits, 0, 2 ** 31 - 1] }, [within(oneIf(x.right))], () => BoolVal(true), [shifted.map(term => ({ term, low: 0, high: 65535 })), ...cuts(x.lost.map(within), [within(x.sum)])]]; },
            "jpeg stays second": () => { const x = jpegSecond(given); return [{ ...inputs("strength", "scale", "half", "waves", "first", "behind"), limits: [limits, 0, 2 ** 31 - 1] }, [oneIf(x.right)], () => BoolVal(true), cuts([...x.lost, ...x.other], x.sums)]; },
        };
    })(),
    "lossless crossed": () => {
        const { element, x } = pixels("element", "x"), all = crossedPixel(x, element, null);
        const cuts = [[byte(all[2])], [byte(shareOf(element[1], x[1])), byte(shareOf(element[2], all[2]))]];
        return [inputsOf({ element, x }), all.map(whole), () => BoolVal(true), cuts];
    },
    "lossless green": () => {
        const { x } = pixels("x");
        return [inputsOf({ x }), crossedPixel(x, null, ADD_GREEN).map(whole)];
    },
    ...Object.fromEntries(range(0, 5).flatMap(filter => [[`png filter ${filter}`, () => {
        const near = { a: bytes("a", 1), b: bytes("b", 1), c: bytes("c", 1) };
        return [inputsOf(near), [FILTERS[filter](near.a[0], near.b[0], near.c[0])]];
    }], [`png row ${filter}`, () => {
        const x = bytes("x", 3), above = bytes("above", 3);
        return [inputsOf({ x, above }), unfiltered(x, above, null, 2, filter).map(whole)];
    }]])),
};

const definitionFor = name => name.replace(/ \(.*\)$/, "");

function compare(definitions, names) {
    let failed = 0;
    for (const [name, make] of Object.entries(COMPARED)) {
        const lines = definitions[definitionFor(name)];
        if (names.length && !names.some(x => name.startsWith(x))) continue;
        const [inputs, formulas, condition = () => BoolVal(true), cuts = null] = make(), results = resultsOf(lines, inputs), known = new Set(), begin = performance.now();
        const isRight = (...statement) => cuts ? provenInParts(statement, cuts, known) : proven([...statement, []], known);
        const wrong = range(0, Math.max(results.length, formulas.length)).filter(i => !results[i] || !formulas[i] || !isRight(condition(results[i]), results[i], formulas[i]));
        // A formula that is wrong for a single value of an input must not be right.
        const [first] = Object.values(inputs).filter(Boolean), other = first && If(first[0][0].eq(1), formulas[0].add(1), formulas[0]);
        const isBlind = first && isRight(condition(results[0]), results[0], other);
        console.log(`${name}: ${wrong.length ? `${wrong} aren't the same, or this is too hard` : isBlind ? "A WRONG FORMULA WAS ACCEPTED" : `${results.length} numbers are the same, ${((performance.now() - begin) / 1000).toFixed(1)} s`}`);
        failed ||= wrong.length || isBlind ? 1 : 0;
    }
    return failed;
}

const definitions = blocksIn(readFileSync(join(import.meta.dirname, "definitions.txt"), "utf8"));
const missing = Object.keys(definitions).filter(name => !Object.keys(COMPARED).some(x => definitionFor(x) === name));
if (missing.length) console.log(`nothing is compared with ${missing}`);
process.exitCode = compare(definitions, process.argv.slice(2)) || missing.length ? 1 : 0;
