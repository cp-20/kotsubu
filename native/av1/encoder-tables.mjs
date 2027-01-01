// Prints encoder-tables.h from the text of the AV1 specification
// (https://github.com/AOMediaCodec/av1-spec, version 1.0.0 with errata 1):
// node native/av1/encoder-tables.mjs FOLDER > native/av1/encoder-tables.h
import { strict as assert } from "node:assert";
import { readFileSync } from "node:fs";

const text = ["08.decoding.process.md", "10.additional.tables.md"]
    .map((file) => readFileSync(`${process.argv[2]}/${file}`, "utf8"))
    .join("\n");
const lines = [];
const print = (line) => lines.push(line);

/** All numbers of a table, in order. It ends where all braces are closed. */
function numbers(name) {
    const head = new RegExp(`^${name}\\s*\\[[^=;]*\\]\\s*=\\s*{`, "m").exec(text);
    const start = head.index + head[0].length;
    let end = start;
    for (let depth = 1; depth; end++) {
        if (text[end] === "{") depth++;
        if (text[end] === "}") depth--;
    }
    const body = text.slice(start, end).replace(/\/\/[^\n]*|\/\*[^]*?\*\//g, "");
    return [...body.matchAll(/(-?\d+)(?: *\* *(\d+))?/g)].map(([, a, b]) => a * (b ?? 1));
}

function rows(values, indent, width) {
    let line = indent;
    for (const value of values) {
        if (line.length + ` ${value},`.length > width) {
            print(line);
            line = indent;
        }
        line += line === indent ? `${value},` : ` ${value},`;
    }
    print(line);
}

function show(kind, name, values, comment, alignment) {
    print("");
    if (comment) print(`/* ${comment} */`);
    const aligned = alignment ? ` __attribute__((aligned(${alignment})))` : "";
    print(`static const ${kind} ${name}[${values.length}]${aligned} = {`);
    rows(values, "\t", 98);
    print("};");
}

/** The numbers which matter of tables for this many symbols, without the end and the counter */
function tables(name, symbols) {
    const values = numbers(name);
    assert.equal(values.length % (symbols + 1), 0, name);
    const found = [];
    for (let at = 0; at < values.length; at += symbols + 1) {
        assert.deepEqual(values.slice(at + symbols - 1, at + symbols + 1), [32768, 0], name);
        found.push(values.slice(at, at + symbols - 1));
    }
    return found;
}

// Name in the encoder, number of symbols, names in the specification, and which tables are needed: blocks
// always have the same width and height, and those with a palette have 8 x 8 pixels
const MODES = [
    ["SPLIT8", 4, ["Partition_W8"]],
    ["SPLIT16", 10, ["Partition_W16", "Partition_W32", "Partition_W64"]],
    ["SKIP", 2, ["Skip"]],
    ["MODE", 13, ["Intra_Frame_Y_Mode"]],
    ["COLOR_MODE", 13, ["Uv_Mode_Cfl_Not_Allowed"]],
    ["COLOR_MODE_LUMA", 14, ["Uv_Mode_Cfl_Allowed"]],
    ["ANGLE", 7, ["Angle_Delta"]],
    ["LUMA_SIGNS", 8, ["Cfl_Sign"]],
    ["LUMA_FACTOR", 16, ["Cfl_Alpha"]],
    ["DEPTH8", 2, ["Tx_8x8"]],
    ["DEPTH16", 3, ["Tx_16x16", "Tx_32x32", "Tx_64x64"]],
    ["TYPE", 7, ["Intra_Tx_Type_Set1"]],
    ["TYPE16", 5, ["Intra_Tx_Type_Set2"]],
    ["PALETTE", 2, ["Palette_Y_Mode"], (i) => i % 6 < 3],
    ["PALETTE_COLOR", 2, ["Palette_Uv_Mode"]],
    ["PALETTE_SIZE", 7, ["Palette_Y_Size", "Palette_Uv_Size"], (i) => i % 7 === 0 || i % 7 === 2],
    ...[2, 3, 4, 5, 6, 7, 8].map((n) => [
        `INDEX${n}`,
        n,
        [`Palette_Size_${n}_Y_Color`, `Palette_Size_${n}_Uv_Color`],
    ]),
    ["SEGMENT", 8, ["Segment_Id"]],
    ["CHANGE", 4, ["Delta_Q"]],
    // In frames of an animation after the first one: modes, transforms of the difference from the last one, and whether
    // it is split. These depend on the size: 4, 8, 16 and 32, but the latter are never split.
    ["MODE_LATER", 13, ["Y_Mode"]],
    ["TYPE_LATER", 16, ["Inter_Tx_Type_Set1"]],
    ["TYPE_LATER16", 12, ["Inter_Tx_Type_Set2"]],
    ["TYPE_LATER32", 2, ["Inter_Tx_Type_Set3"], (i) => i === 3],
    ["PARTS_LATER", 2, ["Txfm_Split"], (i) => i > 5 && i % 6 < 3],
    // and the same for the quarters of a block of 16 x 16 pixels
    ["PARTS_INSIDE", 2, ["Txfm_Split"], (i) => i > 14 && i < 18],
    // Blocks with a vector of their own: is it one of the likely ones, is there one at all, and which one it is
    ["NEW", 2, ["New_Mv"]],
    ["STILL", 2, ["Zero_Mv"]],
    ["NEAR", 2, ["Ref_Mv"]],
    ["FURTHER", 2, ["Drl_Mode"]],
    // The difference of a new one: which of its two axes have one, and for both of them its sign, class and bits
    ["AXES", 4, ["Mv_Joint"]],
    ["DISTANCE", 11, ["Mv_Class"]],
    ["DISTANCE_SIGN", 2, ["Mv_Sign", "Mv_Sign"]],
    ["DISTANCE_FIRST", 2, ["Mv_Class0_Bit", "Mv_Class0_Bit"]],
    ["DISTANCE_BIT", 2, ["Mv_Bit", "Mv_Bit"]],
    ["DISTANCE_PART_FIRST", 4, ["Mv_Class0_Fr"]],
    ["DISTANCE_PART", 4, ["Mv_Fr"]],
    // For blocks of all shapes, which only the smallest files have: palettes by the size of the block
    ["PALETTE_OF_ALL", 2, ["Palette_Y_Mode"]],
    ["PALETTE_SIZE_OF_ALL", 7, ["Palette_Y_Size", "Palette_Uv_Size"]],
];
// Name, number of symbols, name in the specification, and which tables of each quantizer are needed:
// those of square transforms up to 32 x 32. Only the brightness of blocks up to 8 x 8 has transforms along one direction, whose
// tables are LINES.
const LEVELS = [
    ["ZERO", 2, "Txb_Skip", (i) => i < 4 * 13],
    ["END16", 5, "Eob_Pt_16", (i) => i % 2 === 0],
    ["END64", 7, "Eob_Pt_64", (i) => i % 2 === 0],
    ["END256", 9, "Eob_Pt_256", (i) => i % 2 === 0],
    ["END1024", 11, "Eob_Pt_1024"],
    ["END16_LINES", 5, "Eob_Pt_16", (i) => i === 1],
    ["END64_LINES", 7, "Eob_Pt_64", (i) => i === 1],
    ["END_BIT", 2, "Eob_Extra", (i) => i < 4 * 2 * 9],
    ["DC_SIGN", 2, "Dc_Sign"],
    ["LAST", 3, "Coeff_Base_Eob", (i) => i < 4 * 2 * 4],
    ["BASE", 4, "Coeff_Base", (i) => i < 4 * 2 * 42 && (i % 42 < 11 || (i % 42 > 20 && i % 42 < 26))],
    ["BASE_LINES", 4, "Coeff_Base", (i) => i < 4 * 42 && i % 84 >= 26 && i % 84 < 41],
    ["MORE", 4, "Coeff_Br", (i) => i < 4 * 2 * 21],
    // For transforms of all shapes: the brightness with waves in both directions and in one, then the same for the colors
    // The first two rows or columns along the longer side have contexts of their own. Prices are read for 16 of them at once, so this isn't the end.
    ["BASE_SIDES", 4, "Coeff_Base", (i) => i >= 2 * 42 && i < 4 * 2 * 42 && i % 42 > 10 && i % 42 < 21],
    ["BASE_LINES16", 4, "Coeff_Base", (i) => i >= 4 * 42 + 26 && i < 4 * 42 + 41],
    ["END32", 6, "Eob_Pt_32"],
    ["END128", 8, "Eob_Pt_128"],
    ["END512", 10, "Eob_Pt_512"],
];

/** For a counter, symbols - 1 numbers and a zero: one vector, or an even number of them */
const vectors = (symbols) => (symbols < 8 ? 1 : 2 * Math.ceil((symbols + 1) / 16));

const modes = [];
const levels = [[], [], [], []];
const groups = [];
const names = [];
let place = 2;
function group(name, count, symbols) {
    // The coder finds the symbol of a table with several vectors from its place.
    if (symbols > 7) place += place % 2;
    groups.push(`{ ${count}, ${symbols} },`);
    names.push(`\tAT_${name} = ${place},`);
    place += count * vectors(symbols);
}
for (const [name, symbols, sources, needed = () => true] of MODES) {
    const all = sources.flatMap((source) => tables(`Default_${source}_Cdf`, symbols)).filter((_, i) => needed(i));
    group(name, all.length, symbols);
    modes.push(...all.flat());
}
const modeGroups = groups.length;
for (const [name, symbols, source, needed = () => true] of LEVELS) {
    const all = tables(`Default_${source}_Cdf`, symbols);
    const size = all.length / 4;
    const parts = levels.map((_, k) => all.slice(k * size, k * size + size).filter((_, i) => needed(i)));
    group(name, parts[0].length, symbols);
    levels.forEach((level, k) => level.push(...parts[k].flat()));
}

print(`/* Tables of AV1 which the encoder needs: section 7 and 9.3 of its specification.
 * Generated by encoder-tables.mjs. Do not edit. */
#pragma once
#include <stdint.h>

/* Where the encoder has the tables of probabilities, in vectors of 8 numbers.
 * A table for n symbols has a counter, n - 1 numbers and a zero. Those for 8
 * or more start at an even place and have an even number of vectors. */
enum {
${names.join("\n")}
\tPROBABILITY_VECTORS = ${place},
\tMODE_GROUPS = ${modeGroups},
\tGROUPS = ${groups.length},
};

/* Tables which follow each other and have the same number of symbols */
static const struct {
\tuint16_t tables, symbols;
} probability_groups[GROUPS] = {`);
for (let i = 0; i < groups.length; i += 8) print(`\t${groups.slice(i, i + 8).join(" ")}`);
print("};");
show("uint16_t", "mode_probabilities", modes, "Probabilities that a symbol is at most 0, 1, ... in 1 / 32768");
print(`
/* The same for coefficients, by the quantizer: up to 20, 60, 120 and more */
static const uint16_t level_probabilities[4][${levels[0].length}] = {`);
for (const part of levels) {
    print("\t{");
    rows(part, "\t\t", 94);
    print("\t},");
}
print("};");
const differences = (values) => values.map((x, i) => x - (i ? values[i - 1] : 0));
show("uint8_t", "dc_steps", differences(numbers("Dc_Qlookup").slice(0, 256)), "How much larger the step of each quantizer is than the one before it, for the first coefficient and the others");
show("uint8_t", "ac_steps", differences(numbers("Ac_Qlookup").slice(0, 256)));

// The weights of the waves in 1 / 32: for the levels that encoder-choices.h uses, those of the brightness or of the
// colors, for all sizes after each other. They are the same in both directions.
const LUMA = [3, 5, 7, 9], COLORS = [1, 3];
const weights = numbers("Quantizer_Matrix"), all = 3344, chosen = [];
assert.equal(weights.length, 15 * 2 * all);
for (const set of [...LUMA.map((level) => 2 * level), ...COLORS.map((level) => 2 * level + 1)])
    for (const [n, start] of [[4, 0], [8, 16], [16, 80], [32, 336]]) {
        const at = (x, y) => weights[set * all + start + y * n + x], kept = Math.min(n, 16);
        for (let x = 0; x < kept; x++) for (let y = 0; y < kept; y++) {
            assert.equal(at(x, y), at(y, x));
            chosen.push(at(x, y));
        }
    }
// The same for transforms with different sides, each first with the longer side down and then the other way round
const sides = [];
for (const set of [...LUMA.map((level) => 2 * level), ...COLORS.map((level) => 2 * level + 1)])
    for (const [w, h, start] of [[4, 8, 1360], [8, 16, 1424], [16, 32, 1680], [4, 16, 2704], [8, 32, 2832]])
        for (let x = 0; x < w; x++) for (let y = 0; y < Math.min(h, 16); y++) {
            const weight = weights[set * all + start + y * w + x];
            assert.equal(weight, weights[set * all + start + w * h + x * h + y]);
            sides.push(weight);
        }
print(`
/* Where the weights of a side of 2^log start, and how many there are of all sizes */
enum { WEIGHTS4 = 0, WEIGHTS8 = 16, WEIGHTS16 = 80, WEIGHTS32 = 336, ALL_WEIGHTS = 592 };
/* The first weights of a level, for the brightness (${LUMA.join(", ")}) or the colors (${COLORS.join(", ")}) */
#define WEIGHTS_AT(level, colors) (((colors) ? ${LUMA.length} + (level) / 2 : (level) / 2 - 1) * ALL_WEIGHTS)`);
show("uint8_t", "wave_weights", chosen, "Weights of the steps for each wave in 1 / 32");
show("uint8_t", "side_weights", sides, "The same for transforms with different sides: 4 x 8, 8 x 16, 16 x 32, 4 x 16 and 8 x 32, one column after the other");

// prepare_orders() in encoder-quantizer.h relies on this order of the waves: along diagonals, and every second one
// the other way round.
for (const n of [4, 8, 16, 32]) {
    const places = [];
    for (let sum = 0; sum < 2 * n - 1; sum++)
        for (let i = 0; i <= sum; i++) {
            const across = sum % 2 ? sum - i : i, down = sum - across;
            if (across < n && down < n) places.push(down * n + across);
        }
    assert.deepEqual(numbers(`Default_Scan_${n}x${n}`), places);
}

// The pixels of a block with a palette, from the second one on: along diagonals, each from its upper
// right end
const diagonals = [];
for (let sum = 1; sum < 15; sum++) for (let across = Math.min(sum, 7); across >= Math.max(0, sum - 7); across--) diagonals.push(8 * (sum - across) + across);
show("uint8_t", "diagonals8", [...diagonals, 255], "Pixels in the order of a file, for blocks with a palette", 16);

// A block that is the same along one direction only has waves in the other one. These are
// 1024 times the factors from the sums (first part) and differences (second part) of pixels
// at both ends to the even and to the odd waves: for each pair of pixels 4 waves.
for (const n of [8, 16, 32]) {
    const values = [];
    for (const odd of [0, 1])
        for (let pair = 0; pair < n / 4; pair++)
            for (let i = 0; i < Math.min(n, 16) / 2; i++)
                for (const x of [2 * pair, 2 * pair + 1]) {
                    const wave = 2 * i + odd;
                    const factor = wave ? Math.SQRT2 * Math.cos(((2 * x + 1) * wave * Math.PI) / (2 * n)) : 1;
                    values.push(Math.round((n === 32 ? 4096 : 8192) * factor));
                }
    show("int16_t", `edge_waves${n}`, values, n === 8 ? "From a row or column of pixels to waves" : undefined, 16);
}

// The cost of a wave in 1 / 8 bits, about, if it is x / 8 times as large as the step of the quantizer: its bits, and what its error
// is worth. A wave close to a level costs less than those between two of them. These numbers are nearest to the exact prices
// (encoder-prices.h) of all transforms with sides of 4 and 8 in many pictures. The first table is for x up to 15, and the second
// one is added for x / 16.
show("int8_t", "small_costs", [0, 2, 9, 20, 35, 44, 33, 27, 25, 26, 31, 41, 53, 50, 41, 34], "Costs of waves", 16);
show("int8_t", "large_costs", [0, 10, 19, 27, 34, 38, 40, 42, 43, 45, 46, 47, 48, 49, 50, 51], undefined, 16);

// The same for levels of blocks without a loss: 4 symbols, a sign, and what is above 14 as an
// exponential code. The second table has the levels in the middle of 16.
const exact = (x) => Math.round(8 * (!x ? 0.6 : x < 15 ? 1.2 + 1.8 * Math.log2(x + 0.5) : 8.5 + 2 * Math.log2(x - 14)));
show("uint8_t", "small_exact_costs", [...Array(16).keys()].map(exact), "Costs of levels without a loss", 16);
show("uint8_t", "large_exact_costs", [...Array(16).keys()].map((i) => (i ? exact(16 * i + 8) - exact(15) : 0)), undefined, 16);
console.log(lines.join("\n"));
