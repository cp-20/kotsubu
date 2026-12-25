// vectors.mjs [--write]: what shows that each function with SIMD is right.
//
// Every one in our files has to belong to a group: there is a proof for all
// inputs, a test compares it with an exact model for random inputs, it only
// copies something or makes a choice, or there is none of this. The proofs are
// found by following the calls from kernels.c. The others stand in the lists
// here. A new function in none of the groups is an error, and so is a list with
// a function that has a proof by now.
//
// docs/simd.md has the result as a table. This compares it, or writes it.
import { existsSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { dirname, join, normalize } from 'node:path';

const native = join(import.meta.dirname, '..');
const page = join(native, '../docs/simd.md');

// ---- Functions without a proof ----

// The exact models of our tests, each with the functions that it checks
const tested = {
  bmp: ['A writer of files that knows the color of each pixel', {
    'bmp.c': 'read_row',
  }],
  gif: ['Animations of random frames, whose canvases are known', {
    'gif-lzw.h': 'lzw_codes lzw_places lzw_batches',
    'gif-reader.c': 'look_up draw_group draw_colors gif_row same_colors',
  }],
  'gif-planes': ['Averages of the exact colors in floating point, and the blocks that differ', {
    'gif-planes.c': 'four_words load_four round_up add_pair add_rows sum_lines find_marks unit_sums add_pairs scaled put_values reduce_columns light_of one_color copy_block pair_rows',
  }],
  jpeg: ['The coefficients that libjpeg-turbo reads, and the exact samples', {
    'jpeg-bits.h': 'copy_group bits_fetch',
    'jpeg-coefficients.h': 'few_entries read_slot read_slots',
    'jpeg-lanes.h': 'fetch_group lanes_fetch not_plain odd_value lanes_changes',
    'jpeg-reader.c': 'skip_scan running_sums color_sums store_fours strength_of inverse_row',
    'jpeg-steps.h': 'copy_steps',
  }],
  'jpeg-writer': ['The exact transform of the pixels, with the coefficients that libjpeg-turbo reads', {
    'jpeg-writer.c': 'keep_large reach find_fourth find_groups list_groups list_low_levels are_ends first_kinds list_own last_kinds find_kinds add_reversed '
      + 'mean_kinds store_pairs mean_tokens',
  }],
  lossless: ['The pixels that the decoder of libwebp reads', {
    'vp8l.c': 'match_near index_row',
    'vp8l-writer.c': 'find_symbols',
    'vp8l-any.c': 'survey_row spread none write_joined find_copy',
  }],
  lossy: ['The pixels that the decoder of libwebp reads. They have to be those that the encoder predicts from. For transparent pixels, the exact mean of their colors', {
    'vp8/coder.h': 'code_single prepare_entries code_step merge_pairs code_unit advance_slowly write_units expand',
    'vp8/encoder.c': 'sum_quarters sum_lanes quarter_means import_clear pixels_of code_split code_averages code_large code_chroma put_blocks edge_mean code_macroblock',
  }],
  'png-models': ['Plain models of these functions', {
    'deflate-blocks.c': 'write_pairs',
    'deflate.c': 'same_bytes extend_match better_match same_before',
    'png-writer.c': 'find_colors find_indices same_row',
  }],
  'png-writer': ['The pixels that libpng reads, and the checksums of zlib-ng', {
    'checksums.c': 'crc_of',
    'deflate.c': 'search choose_matches',
    'png-writer.c': 'fill_rows',
  }],
  predict: ['Plain code for the predictions in RFC 9649, and for what the encoder counts. The test lossless compares the pixels of whole files', {
    'vp8l-any.c': 'survey_tile rest_of',
  }],
  samples: ['The exact samples and colors, calculated one after the other', {
    'tiff-pixels.c': 'rgb_row gray_row few_colors_row cmyk_row',
    'tiff-samples.c': 'unpack sum_bytes sum_words narrowed narrow_words real_levels narrow_reals join_reals',
  }],
  svg: ['The exact areas of random shapes, the numbers that strtod() reads, places all along curves, and texts that are read one character '
    + 'after the other', {
    'svg/document.c': 'go_to decode suspicious count_of check_text',
    'svg/outline.c': 'place_of outline_bounds',
    'svg/paint.c': 'fade_four over_four levels paint_four paint_rest paint_row',
    'svg/path.c': 'read_point',
    'svg/values.c': 'usual_digits values_of read_items read_number',
  }],
  tiff: ['The pixels that were written with libtiff', {
    'tiff-lzw.c': 'next_codes entries_of put_string read_batches',
    'tiff-reader.c': 'join_vectors',
    'tiff-rows.c': 'packbits_rows',
  }],
  vp8: ['The planes that libwebp reads, for random files with everything that VP8 has', {
    'vp8/draw.h': 'draw_block draw_small',
    'vp8/smooth.h': 'rows_of_blocks smooth_vertical put_brightness put_colors',
    'vp8/tokens.h': 'level_tables read_quickly',
  }],
  'vp8l-reader': ['The pixels that the decoder of libwebp reads, from random files with everything that the format has', {
    'alpha-reader.c': 'add_left add_above transpose add_gradients',
    'vp8l-codes.c': 'enter_short_codes',
    'vp8l-colors.c': 'crossed reordered with_green first_step take_green subtract_colors add_green sixteen_numbers few_colors '
      + 'many_colors few_levels keep_green',
    'vp8l-predict.c': 'difference half predicted pixels add_left_pixels add_row_above transpose slanted four_steps wave undo_tiles',
    'vp8l-symbols.c': 'repeat_part changes color_changes look_up_places',
  }],
  weights: ['The kernels in floating point', {
    'lanczos.c': 'lanczos kernel_values correct_ends repeat_weights weigh_samples lanczos_table',
  }],
  wide: ['The sums of cosines in ITU-T T.81', {
    'jpeg-wide.c': 'store usual_samples',
  }],
  zlib: ['The bytes that zlib-ng decompresses', {
    'zlib-reader.c': 'copy read_sizes read_with sort_symbols',
  }],
};

// These choose how to write something. Any choice gives a right file, only a larger or a smaller one. For each group, what shows
// that.
const choices = [
  ['They suggest places where the same bytes may have been before. `better_match` compares them, and the memory proofs know that they are '
    + 'inside of the history.', {
    'deflate.c': 'costs_around most_common costs_for gains_of limited slots_of remember_place best_known scan',
  }],
  ['Filters of rows. There is a proof for each of them, `png_filtered`.', {
    'png-writer.c': 'pixel_bits sum_of plain_cost best_filter',
  }],
  ['Predictions of pixels. There are proofs for each of them, `lossless_tile`.', {
    'vp8l-any.c': 'limited sum16',
  }],
  ['Where the same pixels may have been before. `find_copy` compares them.', {
    'vp8l-any.c': 'number_of',
  }],
  ['Predictions of blocks. There are proofs for each of them, `lossy_prediction` and `lossy_submode`.', {
    'vp8/encoder.c': 'choose_submodes',
  }],
];

// These copy bytes in the same order, or write a constant. The memory proofs know that they write only where they may. The tests
// would see bytes that are missing. For each test, what it runs.
const copies = {
  gif: { 'gif-lzw.h': 'lzw_copy lzw_join', 'gif-reader.c': 'copy_span clear_span clear_marks' },
  jpeg: { 'jpeg-lanes.h': 'clear_slots', 'jpeg-steps.h': 'fill_steps' },
  lossy: { 'vp8/coder.h': 'begin_lane end_lane end_partition' },
  'png-models': { 'deflate.c': 'copy_literals' },
  svg: { 'svg/outline.c': 'pair_at', 'svg/path.c': 'put_point' },
  tiff: { 'tiff-lzw.c': 'copy_rest' },
  'vp8l-reader': { 'vp8l-codes.c': 'fill_entries', 'vp8l-predict.c': 'copy_pixel', 'vp8l-symbols.c': 'copy_part' },
  wide: { 'jpeg-wide.c': 'load' },
  zlib: { 'zlib-reader.c': 'copy_behind' },
};

// What there is for all others
const others = [
  ['Pixels of files whose colors are known, in [svg.c](../native/test/svg.c)', {
    'svg/effects.c': 'parts_of pixel_of between solid straight_parts mix_row map_row two_pixels three_times sum_across keep_row halve_rows double_rows '
      + 'weigh_rows spread_row sum_matrix sum_row join_four alphas_of join_pixel join_row join_sums corner mixed noise_at noise_pixel light_at',
    'svg/paint.c': 'add_over to_pixel color_at linear_row sample_picture next_change last_change clip_run divide make_straight make_multiplied',
  }],
];

// ---- Reading C ----

const problems = [];
const spaces = (text) => text.replace(/[^\n]/g, ' ');
const withoutComments = (text) => text.replace(/\/\*[^]*?\*\/|\/\/[^\n]*/g, spaces);
const withoutStrings = (text) => text.replace(/"(?:[^"\\\n]|\\.)*"/g, '""');
const words = (text) => new Set(withoutStrings(text).match(/\b[A-Za-z_]\w*\b/g));
// The names that a text calls, or that it chooses from to call one later. A
// variable can have the name of a function.
function calls(text) {
  const plain = withoutStrings(text);
  const found = new Set(plain.match(/\b[A-Za-z_]\w*(?=\()/g));
  for (const [, name] of plain.matchAll(/(?<=[?:={,(]\s*)([A-Za-z_]\w*)(?=\s*[:;,)}])/g)) {
    if (!new RegExp(`\\b(?!return\\b)\\w+[ \\t]+\\**${name}\\b`).test(plain)) found.add(name);
  }
  return found;
}
// The types and functions of wasm_simd128.h, and instructions in assembly
const SIMD = /\b(?:vec|v128_t|wasm_(?:v128|[iuf]\d+x\d+)_\w+|(?:v128|[if]\d+x\d+)\.\w+)\b/;
const DEFINE = /^[ \t]*#[ \t]*define[ \t]+(\w+)((?:\\\n|[^\n])*)/gm;

// The macros and functions of a file, and what is left of it. All functions
// begin with { in a line of its own, and end with } in another one. The name
// is at the start of a line.
function parse(source) {
  const text = withoutComments(source);
  const includes = [...text.matchAll(/^#include "([^"]+)"/gm)].map((x) => x[1]);
  const macros = new Map(), functions = new Map();
  for (const [, name, body] of text.matchAll(DEFINE)) macros.set(name, (macros.get(name) ?? '') + body);
  let rest = text.replace(DEFINE, spaces).replace(/^[ \t]*#.*/gm, '');
  rest = rest.replace(/(?:^[^\s#}][^\n]*\n(?:[ \t)][^\n]*\n)*)+^\{\n[^]*?^\}/gm, (all) => {
    // Declarations can come right before it.
    const head = withoutStrings(all.slice(0, all.search(/^\{$/m))).replace(/^[^]*^\S.*;$/m, '');
    const name = [...head.matchAll(/^(?:[\w \t*]*[ \t*])?(\w+)\(/gm)].map((x) => x[1]).find((x) => !/^(?:__attribute__|PROMISE|_Static_assert)$/.test(x));
    if (!name) return all;
    functions.set(name, all);
    return spaces(all);
  });
  // Macros that define functions, with the name as their first parameter
  for (const [macro, body] of macros) {
    const parameter = /^\((\w+)/.exec(body)?.[1];
    if (!parameter || !new RegExp(`\\b${parameter}\\([^]*\\{`).test(body.slice(body.indexOf(')')))) continue;
    rest = rest.replace(new RegExp(`^${macro}\\((\\w+)[^\\n]*\\)$`, 'gm'), (all, name) => {
      functions.set(name, body + all);
      return spaces(all);
    });
  }
  return { includes, macros, functions, rest };
}

const sources = new Map();
for (const path of readdirSync(native, { recursive: true }).sort()) {
  if (/^(?:test|proofs)\//.test(path)) continue;
  const text = /\.(?:c|h|cpp)$/.test(path) && readFileSync(join(native, path), 'utf8');
  if (text) sources.set(path, parse(text));
}

const scopes = new Map();
// A file and all that it includes
function scope(file) {
  if (scopes.has(file)) return scopes.get(file);
  const found = new Set([file]);
  scopes.set(file, found);
  for (const x of sources.get(file).includes) {
    const path = normalize(join(dirname(file), x));
    if (sources.has(path)) for (const y of scope(path)) found.add(y);
  }
  return found;
}

const macros = new Map();
// Whether a text of this file has SIMD, also in macros
function vectors(file, text) {
  if (SIMD.test(text)) return true;
  for (const name of words(text)) {
    const from = [...scope(file)].find((x) => sources.get(x).macros.has(name));
    if (!from) continue;
    // Something else can have the name of a macro with parameters.
    if (sources.get(from).macros.get(name).startsWith('(') && !new RegExp(`\\b${name}\\(`).test(text)) continue;
    const key = `${from} ${name}`;
    if (!macros.has(key)) {
      macros.set(key, false);
      macros.set(key, vectors(from, sources.get(from).macros.get(name)));
    }
    if (macros.get(key)) return true;
  }
  return false;
}

// ---- What the proofs call ----

const read = (name) => readFileSync(join(import.meta.dirname, name), 'utf8');
// The parts of kernels.c, each for some of the proofs
const [, ...parts] = read('kernels.c').split(/^#(?:el)?if defined\((\w+)\)$/m);
const subjects = new Map();
for (let i = 0; i < parts.length; i += 2) subjects.set(parts[i], parse(parts[i + 1]));

// For each function, the proofs that call it
const proofs = new Map();
for (const [, subject, proof] of read('formulas.mjs').matchAll(/^proof\("(\w+)"[^]*?function\* (\w+)\(/gm)) {
  const kernel = subjects.get(subject), seen = new Set();
  const files = new Set(kernel.includes.flatMap((x) => [...scope(normalize(join('test', x)))]));
  const follow = (names, from) => {
    for (const name of names) {
      const file = [...from].find((x) => sources.get(x).functions.has(name) || sources.get(x).macros.has(name));
      const key = `${file} ${name}`;
      if (!file || seen.has(key)) continue;
      seen.add(key);
      const { functions, macros } = sources.get(file);
      if (functions.has(name)) proofs.set(key, [...proofs.get(key) ?? [], proof]);
      follow(calls(functions.get(name) ?? macros.get(name)), scope(file));
    }
  };
  // A kernel can have helpers next to it.
  const own = (name) => {
    if (seen.has(name)) return;
    seen.add(name);
    const names = [...calls(kernel.functions.get(name) ?? kernel.macros.get(name))];
    follow(names, files);
    for (const x of names) if (kernel.functions.has(x) || kernel.macros.has(x)) own(x);
  };
  own(proof);
}

// ---- The groups ----

const all = new Map(), proven = new Map();
for (const [file, { functions, rest }] of sources) {
  const names = [...functions].filter(([, text]) => vectors(file, text)).map(([name]) => name);
  if (names.length) all.set(file, names);
  for (const line of rest.split('\n')) {
    // Types and variables, also in structures
    if (vectors(file, line) && !/^\s*(?:typedef |(?:const |static |extern )*(?:vec|v128_t) )[^()]*;/.test(line)) {
      problems.push(`${file}: this SIMD code is outside of the functions that this script finds: ${line.trim()}`);
    }
  }
  proven.set(file, names.filter((x) => proofs.has(`${file} ${x}`)));
}
const groups = new Map([...proven].flatMap(([file, names]) => names.map((x) => [`${file} ${x}`, 'a proof'])));
const put = (group, lists) => {
  for (const [file, names] of Object.entries(lists)) {
    for (const name of names.split(' ')) {
      const key = `${file} ${name}`;
      if (!all.get(file)?.includes(name)) problems.push(`${key}: no such function has SIMD.`);
      else if (groups.has(key)) problems.push(`${key}: this is in a list, but there is ${groups.get(key)}, too.`);
      groups.set(key, group);
    }
  }
};
for (const [test, [, lists]] of Object.entries(tested)) {
  if (!existsSync(join(import.meta.dirname, `${test}.c`))) problems.push(`There is no ${test}.c.`);
  put(`the test ${test}`, lists);
}
for (const [test, lists] of Object.entries(copies)) put(`the test ${test}`, lists);
for (const [, lists] of [...choices, ...others]) put('another list', lists);
// What a reason names has to exist.
const formulas = new Set([...proofs.values()].flat()), functions = new Set([...sources.values()].flatMap((x) => [...x.functions.keys()]));
for (const [what] of choices) {
  for (const [, name] of what.matchAll(/`(\w+)`/g)) if (!formulas.has(name) && !functions.has(name)) problems.push(`There is no ${name}, which a reason names.`);
}
for (const [file, names] of all) {
  for (const name of names) {
    if (groups.has(`${file} ${name}`)) continue;
    problems.push(`${file} ${name}: nothing shows that this function with SIMD is right. Write a proof in formulas.mjs and kernels.c, or say in vectors.mjs what there is.`);
  }
}

// ---- The table ----

const link = (file) => `[${file}](../native/${file})`;
const code = (names) => names.map((x) => `\`${x}\``).join(', ');
const table = (heads, rows) => [heads, heads.map(() => '---'), ...rows].map((x) => `| ${x.join(' | ')} |`).join('\n');
const rows = (lists) => Object.entries(lists).map(([file, names]) => `${link(file)}: ${code(names.split(' '))}`).join('<br>');
const count = [...all.values()].flat().length, done = [...proven.values()].flat().length;
const size = (all) => all.flatMap((lists) => Object.values(lists)).join(' ').split(' ').length;
const compared = size(Object.values(tested).map(([, lists]) => lists)), copied = size(Object.values(copies));
const chosen = size(choices.map(([, lists]) => lists)), rest = size(others.map(([, lists]) => lists));
const text = `# What shows that the SIMD code is right

[Correctness](correctness.md) · [Contributing](../CONTRIBUTING.md)

<!-- node native/test/vectors.mjs --write creates this file. -->

${count} functions of Kotsubu use SIMD instructions.

${table(['Kind', 'Functions', 'What a mistake would do'], [
    ['[Proven for all inputs](#proven-for-all-inputs)', done, 'Wrong pixels, or a file that nobody can read'],
    ['[Compared with exact models](#compared-with-exact-models)', compared, 'The same'],
    ['[Neither](#neither)', rest, 'The same'],
    ['[Only copies](#only-copies)', copied, 'The same'],
    ['[Only a choice](#only-a-choice)', chosen, 'A larger file, or more time'],
  ])}

The checks fail when a new function is in none of these groups.

## Proven for all inputs

The proofs execute the compiled code with unknown numbers. Each has the name of
its formula in [formulas.mjs](../native/test/formulas.mjs), which also says what it
takes for granted about the inputs, and which code makes sure of that.

${table(['Functions', 'Formulas'], [...proven].filter(([, names]) => names.length).map(([file, names]) =>
    [`${link(file)}: ${code(names)}`, file === 'simd.h' ? 'most of them' : [...new Set(names.flatMap((x) => proofs.get(`${file} ${x}`)))].map((x) => `\`${x}\``).join(', ')]))}

## Compared with exact models

These tests run with random inputs. Where the code is in assembly, there is also
a [proof](../native/test/twins.mjs) that it does the same as the C code next to it,
which sanitizers can check.

${table(['Functions', 'Test', 'What it compares with'], Object.entries(tested).map(([test, [model, lists]]) => [rows(lists), `[${test}.c](../native/test/${test}.c)`, model]))}

## Neither

${table(['Functions', 'What there is'], others.map(([what, lists]) => [rows(lists), what]))}

## Only copies

These copy bytes in the same order, or write a constant. The memory proofs show that
they write only where they may, but not what. The tests would see a wrong byte.

${table(['Functions', 'Test'], Object.entries(copies).map(([test, lists]) => [rows(lists), `[${test}.c](../native/test/${test}.c)`]))}

## Only a choice

These choose one of several ways to write the same. Whatever they choose, the file is
right.

${table(['Functions', 'What shows that any choice is right'], choices.map(([what, lists]) => [rows(lists), what]))}
`;

if (process.argv[2] === '--write') writeFileSync(page, text);
else if (!existsSync(page) || readFileSync(page, 'utf8') !== text) problems.push('docs/simd.md is outdated. Run: node native/test/vectors.mjs --write');
if (problems.length) {
  console.error(problems.join('\n'));
  process.exit(1);
}
console.log(`${count} functions with SIMD: ${done} are proven, ${compared} are compared with exact models, ${rest} have neither, ${copied} only copy, and ${chosen} only choose.`);
