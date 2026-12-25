// vectors.mjs [--write]: what shows that each function with SIMD is right.
//
// Every one in our files has to belong to a group: there is a proof for all
// inputs, a test compares it with an exact model for random inputs, or there is
// neither. The proofs are found by following the calls from kernels.c. The
// others stand in the lists here. A new function in none of the groups is an
// error, and so is a list with a function that has a proof by now.
//
// docs/simd.md has the result as a table. This compares it, or writes it.
import { existsSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { dirname, join, normalize } from 'node:path';

const native = join(import.meta.dirname, '..');
const page = join(native, '../docs/simd.md');

// ---- Functions without a proof ----

// Proofs call these, but nobody looks at what they write there.
const unread = {
  'vp8/block.h': 'put_block large_classes complete_large',
};

// The exact models of our tests, each with the functions that it checks
const tested = {
  bmp: ['A writer of files that knows the color of each pixel', {
    'bmp.c': 'read_row',
  }],
  gif: ['Animations of random frames, whose canvases are known', {
    'gif-lzw.h': 'lzw_join lzw_codes lzw_entries lzw_copy lzw_batches',
    'gif-reader.c': 'look_up look_up_group draw_colors copy_span clear_span clear_marks same_colors',
  }],
  'gif-planes': ['Averages of the exact colors in floating point, and the blocks that differ', {
    'gif-planes.c': 'four_words load_words round_up add_light sum_lines unit_sums add_pairs scaled put_values reduce_columns light_of copy_block pair_rows',
  }],
  jpeg: ['The coefficients that libjpeg-turbo reads, and the exact samples', {
    'jpeg-bits.h': 'copy_group bits_fetch',
    'jpeg-coefficients.h': 'few_entries read_slot read_slots',
    'jpeg-lanes.h': 'fetch_group lanes_fetch not_plain odd_value clear_slots lanes_changes',
    'jpeg-reader.c': 'skip_scan running_sums color_sums store_fours strength_of inverse_row',
    'jpeg-steps.h': 'fill_steps copy_steps',
  }],
  'jpeg-writer': ['The exact transform of the pixels, with the coefficients that libjpeg-turbo reads', {
    'jpeg-writer.c': 'load_now all_ones whole_row add_neighbours halved_rows transform_down transform_across transpose levels_of find_levels mark_large keep_large '
      + 'reach find_fourth find_groups list_groups list_low_levels are_ends first_kinds list_own last_kinds find_kinds add_reversed mean_kinds store_pairs mean_tokens',
  }],
  lossless: ['The pixels that the decoder of libwebp reads', {
    'vp8l.c': 'match_near index_row',
    'vp8l-writer.c': 'find_symbols',
    'vp8l-any.c': 'survey_row spread none write_joined find_copy',
  }],
  lossy: ['The pixels that the decoder of libwebp reads. They have to be those that the encoder predicts from. For transparent pixels, the exact mean of their colors', {
    'vp8/block.h': 'put_block large_classes complete_large',
    'vp8/coder.h': 'code_single prepare_entries code_step merge_pairs code_unit advance_slowly write_units expand begin_lane end_lane end_partition',
    'vp8/encoder.c': 'sum_quarters sum_lanes quarter_means import_clear code_submode code_split code_large code_chroma edge_mean code_macroblock',
  }],
  'png-models': ['Plain models of these functions', {
    'deflate-blocks.c': 'write_pairs',
    'deflate.c': 'costs_around most_common costs_for same_bytes extend_match gains_of better_match same_before limited copy_literals slots_of remember_place '
      + 'best_known scan',
    'png-writer.c': 'all_opaque all_gray find_colors measure_rows find_indices pack_indexes half_sum paeth filtered filter_pixels write_filtered pixel_bits '
      + 'sum_of plain_cost best_filter same_row copy_pixels filter_sub filter_up filter_average filter_paeth',
  }],
  'png-writer': ['The pixels that libpng reads, and the checksums of zlib-ng', {
    'checksums.c': 'sum from_before fold crc_of add_row total adler_of',
    'deflate.c': 'search choose_matches',
    'png-writer.c': 'fill_filtered fill_rows',
  }],
  predict: ['Plain code for the predictions in RFC 9649, and for what the encoder counts. The test lossless compares the pixels of whole files', {
    'vp8l-any.c': 'average halved gradient half_gradient difference nearer less_green rest beside is_opaque '
      + 'predict_left predict_above predict_average predict_nearer predict_gradient predict_half limited sum16 survey_tile '
      + 'equal_pixels less_green_row less_green_all rest_of',
  }],
  samples: ['The exact samples and colors, calculated one after the other', {
    'tiff-pixels.c': 'rgb_row gray_row few_colors_row cmyk_row',
    'tiff-samples.c': 'unpack sum_bytes sum_words narrowed narrow_words real_levels narrow_reals join_reals',
  }],
  svg: ['The exact areas of random shapes', {
    'svg/paint.c': 'fade_four over_four levels paint_four paint_rest paint_row',
  }],
  tiff: ['The pixels that were written with libtiff', {
    'tiff-lzw.c': 'next_codes entries_of copy_rest put_string read_batches',
    'tiff-reader.c': 'join_vectors',
    'tiff-rows.c': 'packbits_rows',
  }],
  vp8: ['The planes that libwebp reads, for random files with everything that VP8 has', {
    'vp8/draw.h': 'transform_blocks draw_block draw_small last_column keep_sides',
    'vp8/smooth.h': 'smoothing_of turn turn_block rows_of_blocks turn_half turn_brightness turn_colors load_columns store_columns smooth_vertical '
      + 'put_brightness put_colors',
    'vp8/tokens.h': 'stretched split put_answers place_of make_small make_large level_tables',
  }],
  webp: ['The exact colors of the planes', {
    'vp8/pixels.c': 'sums spread levels put_pixels end_sums put_row',
  }],
  'vp8l-reader': ['The pixels that the decoder of libwebp reads, from random files with everything that the format has', {
    'alpha-reader.c': 'add_left add_above transpose add_gradients',
    'vp8l-codes.c': 'enter_short_codes fill_entries',
    'vp8l-colors.c': 'crossed reordered with_green first_step take_green subtract_colors add_green sixteen_numbers few_colors '
      + 'many_colors few_levels keep_green',
    'vp8l-predict.c': 'difference half predicted pixels add_left_pixels add_row_above transpose slanted four_steps wave copy_pixel '
      + 'undo_tiles',
    'vp8l-symbols.c': 'repeat_part changes not_cached',
  }],
  weights: ['The kernels in floating point', {
    'lanczos.c': 'lanczos kernel_values repeat_weights weigh_samples lanczos_table',
  }],
  wide: ['The sums of cosines in ITU-T T.81', {
    'jpeg-wide.c': 'load store usual_samples',
  }],
  zlib: ['The bytes that zlib-ng decompresses', {
    'zlib-reader.c': 'copy read_tokens',
  }],
};

// What there is for all others
const others = [
  ['Any choice gives a valid file, only a larger or a smaller one.', {
    'vp8/encoder.c': 'choose_submodes',
    'vp8l-any.c': 'number_of',
  }],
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
for (const [, subject, proof] of read('formulas.py').matchAll(/^@proof\('(\w+)'[^]*?^def (\w+)\(/gm)) {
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
  proven.set(file, names.filter((x) => proofs.has(`${file} ${x}`) && !unread[file]?.split(' ').includes(x)));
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
for (const [, lists] of others) put('another list', lists);
for (const [file, names] of all) {
  for (const name of names) {
    if (groups.has(`${file} ${name}`)) continue;
    problems.push(`${file} ${name}: nothing shows that this function with SIMD is right. Write a proof in formulas.py and kernels.c, or say in vectors.mjs what there is.`);
  }
}

// ---- The table ----

const link = (file) => `[${file}](../native/${file})`;
const code = (names) => names.map((x) => `\`${x}\``).join(', ');
const table = (heads, rows) => [heads, heads.map(() => '---'), ...rows].map((x) => `| ${x.join(' | ')} |`).join('\n');
const rows = (lists) => Object.entries(lists).map(([file, names]) => `${link(file)}: ${code(names.split(' '))}`).join('<br>');
const count = [...all.values()].flat().length, done = [...proven.values()].flat().length;
const some = Object.values(tested).flatMap(([, lists]) => Object.values(lists)).join(' ').split(' ').length;
const text = `# What shows that the SIMD code is right

[Correctness](correctness.md) · [Contributing](../CONTRIBUTING.md)

<!-- node native/test/vectors.mjs --write creates this file. -->

${count} functions of Kotsubu use SIMD instructions. ${done} of them are proven for all
inputs, tests compare ${some} with exact models, and ${count - done - some} have neither.
The checks fail when a new function is in none of these groups.

## Proven for all inputs

The proofs execute the compiled code with unknown numbers. Each has the name of
its formula in [formulas.py](../native/test/formulas.py), which also says what it
takes for granted about the inputs, and which code makes sure of that.

${table(['Functions', 'Formulas'], [...proven].filter(([, names]) => names.length).map(([file, names]) =>
    [`${link(file)}: ${code(names)}`, file === 'simd.h' ? 'most of them' : [...new Set(names.flatMap((x) => proofs.get(`${file} ${x}`)))].map((x) => `\`${x}\``).join(', ')]))}

## Compared with exact models

These tests run with random inputs. Where the code is in assembly, there is also
a [proof](../native/test/twins.py) that it does the same as the C code next to it,
which sanitizers can check.

${table(['Functions', 'Test', 'What it compares with'], Object.entries(tested).map(([test, [model, lists]]) => [rows(lists), `[${test}.c](../native/test/${test}.c)`, model]))}

## Neither

${table(['Functions', 'What there is'], others.map(([what, lists]) => [rows(lists), what]))}
`;

if (process.argv[2] === '--write') writeFileSync(page, text);
else if (!existsSync(page) || readFileSync(page, 'utf8') !== text) problems.push('docs/simd.md is outdated. Run: node native/test/vectors.mjs --write');
if (problems.length) {
  console.error(problems.join('\n'));
  process.exit(1);
}
console.log(`${count} functions with SIMD: ${done} are proven, ${some} are compared with exact models.`);
