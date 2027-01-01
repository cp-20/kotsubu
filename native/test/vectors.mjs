// vectors.mjs [--write]: what shows that each function with SIMD is right.
//
// Every one in our files has to belong to a group: there is a proof for all
// inputs, a test compares it with an exact model for random inputs, or it only
// copies something or makes a choice. The proofs are found by following the
// calls from kernels.c. The others stand in the lists here. A new function in
// none of the groups is an error, and so is a list with a function that has a
// proof by now.
//
// docs/simd.md has the result as a table. This compares it, or writes it.
import { existsSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { dirname, join, normalize } from 'node:path';

const native = join(import.meta.dirname, '..');
const page = join(native, '../docs/simd.md');

// ---- Functions without a proof ----

// The exact models of our tests, each with the functions that it checks
const tested = {
  drawn: ['A model that draws and marks one pixel after another', {
    'drawn.h': 'draw_marked clear_marked',
  }],
  effects: ['The definitions of filters, gradients and reduced pictures in floating point, for noise the program in the specification', {
    'svg/effects.c': 'parts_of pixel_of between solid straight_parts mix_row map_row sum_matrix sum_row join_sums corner mixed noise_at noise_pixel light_at',
    'svg/paint.c': 'to_pixel color_at linear_row sample_picture',
  }],
  gif: ['Animations of random frames, whose canvases are known', {
    'gif-lzw.h': 'lzw_codes lzw_places lzw_one lzw_special lzw_repeat',
    'gif-reader.c': 'video_colors set_words write_words use_word_palette',
  }],
  'gif-planes': ['Averages of the exact colors in floating point, and the blocks that differ', {
    'gif-planes.c': 'pair_rows',
  }],
  jpeg: ['The coefficients that libjpeg-turbo reads, and the exact samples', {
    'jpeg-bits.h': 'copy_input',
    'jpeg-lanes.h': 'lanes_changes',
    'jpeg-reader.c': 'skip_scan list_zeros',
    'jpeg-steps.h': 'fill_table no_first',
  }],
  'jpeg-repack': ['Files of all kinds of JPEG: libjpeg-turbo has to read the same pixels from the repacked ones', {
    'jpeg-levels.h': 'row_to_layer',
    'jpeg-repack.c': 'add_bytes',
  }],
  'jpeg-writer': ['The exact transform of the pixels, with the coefficients that libjpeg-turbo reads. For uneven colors, a plain model of `sharp-colors.h`', {
    'jpeg-writer.c': 'find_tints sharpen halves_of farther_halves has_mixed_groups has_strong_colors beyond_bytes pushed_levels keep_large gray_means find_edges waves_back sum_of values_behind add_squares file_waves waves_behind square_stays push_behind find_groups list_groups list_low_levels list_own find_kinds add_reversed',
  }],
  lossless: ['The pixels that the decoder of libwebp reads, and the changes of colors, one pixel after the other', {
    'changes.h': 'changes',
    'vp8l.c': 'match_near index_sixteen nearest_color',
    'vp8l-writer.c': 'find_symbols',
    'vp8l-any.c': 'survey_row none write_joined find_copy look_up note_range weigh_group predict_and_count predicted_color survey_all',
  }],
  predict: ['Predictions, one pixel after the other as in RFC 9649, and about how many bits is left of each', {
    'vp8l-any.c': 'prediction predict_part bits_left sum8 bits_of_modes survey_quarters split_colors related_part bits_of_red bits_of_blue',
  }],
  'webp-near': ['Plain code for each pixel, its neighbours, all colors, and each square: which ones change, how far, and to what', {
    'webp-near.c': 'edges_of run_end count_row sums_of reach_of keep_shade nearest merge_shades square_of above change_row edges_at count_alphas is_sloping move_alphas',
  }],
  look: ['Plain code with the definition of the cosine transform, for each number that the guess of a quality is made of', {
    'look.c': 'all_of sum_of turn squares_of_waves add_losses logarithm bytes_at load_pixels load_plane load_planes halve turn_rows roughness add_square add_means',
  }],
  unseen: ['Plain code for each square, and the alpha that the decoder of libwebp reads', {
    'unseen.c': 'values_from seen_bits unseen_row',
    'marks.c': 'add_squares four_from all_of add_colors',
    'alpha-mask.c': 'find_changes',
  }],
  lossy: ['The pixels that the decoder of libwebp reads. They have to be those that the encoder predicts from. For pixels that aren\'t opaque, the exact mean of their colors, and next to transparent ones, the colors that they touch. For uneven colors, a plain model of `sharp-colors.h`, and there all sums of squares and all flat colors', {
    'sharp-colors.h': 'tones_of_pixels farther seen_tones farther_seen farther_beside exact_roots rounded roots_of strength_of tints_of four_times tints_of_two seen_tints_of tints_around without_hidden shown_with_colors right_light right_light_of_row right_row seen_row',
    'vp8/coder.h': 'code_single prepare_entries code_step merge_pairs code_unit advance_slowly write_units expand',
    'vp8/encoder.c': 'sum_quarters sum_lanes quarter_means add_shares colors_of clear_rows most_beside load_around surrounded most_alpha weights_of_seen weighted store_clear_light store_clear_colors fill_means fill_touching import_clear forward_block guess_modes compare_modes choose_mode code_block code_split code_cheapest_split keep_split code_averages code_large try_colors code_chroma put_submodes put_blocks code_macroblock find_groups add_squares_of load_channels move_for differs_beside find_light at_most squares_of_moves move_colors move_light sharpen uneven_seen opaque_around opacity_of find_seen_row some_hidden colors_of_groups groups_of_colors sharp_rows sharpen_seen load_pixels tones_at tones_beside far_across import_pixels single_color far_in_groups differs_along far_along uneven_edges leave_prediction is_plain samples_of all_plain is_flat sum_of_color needs_flat worth_of',
  }],
  'png-models': ['Plain models of these functions', {
    'deflate-blocks.c': 'write_pairs',
    'deflate-parts.c': 'log_products sum_of_lanes bits_for',
    'deflate.c': 'same_in_front bytes_to_take',
    'deflate-paths.c': 'same_16 same_length options_at longer_option cheapest price_inside choose_steps',
    'png-writer.c': 'find_colors find_indices same_row',
  }],
  'png-writer': ['The pixels that libpng reads, and the checksums of zlib-ng', {
    'checksums.c': 'crc_of',
    'deflate-blocks.c': 'make_header',
    'deflate.c': 'load_here look_at search try_match',
    'png-writer.c': 'fill_rows store_changed',
  }],
  samples: ['The exact samples and colors, calculated one after the other', {
    'tiff-samples.c': 'real_levels narrow_reals shorten_reals',
  }],
  shrink: ['The pixels that differ, one after the other', {
    'shrink.c': 'mark_four',
  }],
  svg: ['The exact areas of random shapes, the numbers that strtod() reads, places all along curves, and texts that are read one character '
    + 'after the other', {
    'svg/document.c': 'go_to decode suspicious count_of check_text',
    'svg/outline.c': 'place_of outline_bounds',
    'svg/path.c': 'read_point',
    'svg/values.c': 'usual_digits values_of read_items read_number',
    // test/svg.test.mjs has the word at all places of 16 bytes.
    'svg/draw.c': 'is_mentioned',
  }],
  tiff: ['The pixels that were written with libtiff', {
    'tiff-lzw.c': 'put_string read_batches',
    'tiff-rows.c': 'packbits_rows',
  }],
  vp8: ['The planes that libwebp reads, for random files with everything that VP8 has', {
    'vp8/tokens.h': 'level_tables read_quickly',
  }],
  'vp8l-reader': ['The pixels that the decoder of libwebp reads, from random files with everything that the format has', {
    'vp8l-codes.c': 'list_first',
    'vp8l-symbols.c': 'look_up_places four_places missing_colors copy_and_remember',
  }],
  webp: ['The canvases of animations that libwebpdemux draws, and the exact colors of random samples in floating point', {
    'over.h': 'over over_four',
    'vp8/pixels.c': 'own_colors vp8_colored_pixels',
  }],
  weights: ['The kernels in floating point', {
    'lanczos.c': 'lanczos short_kernel kernel_values correct_ends weigh_samples lanczos_table',
  }],
  wide: ['The sums of cosines in ITU-T T.81', {
    'jpeg-wide.c': 'store usual_samples',
  }],
  zlib: ['The bytes that zlib-ng decompresses', {
    'zlib-reader.c': 'sort_32 put_same load_16 store_16 copy_short store_twice near_pattern copy_near put_token',
  }],
};

// These choose how to write something. A bad choice costs bytes or time, or stores a drawing with losses that could have been
// stored without them. For each group, what checks each way.
const choices = [
  ['They suggest places where the same bytes may have been before. `better_match` and `extend_match` compare them, and the memory proofs know that they '
    + 'are inside of the history.', {
    'deflate.c': 'costs_around most_common costs_for gains_of limited slots_of remember_place note_rows best_known match_beyond add_found scan',
  }],
  ['The fewest bits for some symbols in any code. If this were too high, a frame of an animation could get larger.', {
    'deflate-blocks.c': 'logs_of entropy_of',
  }],
  ['Filters of rows. There is a proof for each of them, `png_filtered`.', {
    'png-writer.c': 'pixel_bits sum_of plain_cost best_filter',
  }],
  ['Where the same pixels may have been before. `look_up`, `equal_pixels` and `equal_places` compare them.', {
    'vp8l-any.c': 'number_of long_number find_near find_candidates',
  }],
  ['What it may cost to write something, or factors between the colors of a tile. There is a proof for all factors, `lossless_related`.', {
    'vp8l-any.c': 'cheapest_way sum4 fill_code fill_costs guessed_code guessed_size relate_colors',
  }],
  ['Estimated costs of modes. There are proofs for the predictions of each mode, `lossy_submode` and `lossy_prediction`.', {
    'vp8/encoder.c': 'next_score cost_of_levels cost_of_large guessed_cost modes_to_try guessed_large is_drawn',
  }],
  ['An estimate of which encoding to try. Tests cover both encoders.', {
    'webp-choice.c': 'weights sum_of_four code_bits is_like_left survey_row level_bits square_bits fill_square square_seen part light red_or_blue '
      + 'green light_bits place_bits places_bits guess_seen guess_lossy',
  }],
  ['An estimate of whether to try a frame without losses, too, or only the pixels that change. Tests cover all of these ways.', {
    'webp.c': 'unlike edges_of row_work',
  }],
  ['Whether a photo is worth a second reading as pixels, for `colors: "fine"`. A test covers both ways.', {
    'complete/codec.c': 'has_strong_colors',
  }],
];

// These copy bytes in the same order, or write a constant. The memory proofs know that they write only where they may. The tests
// would see bytes that are missing. For each test, what it runs.
const copies = {
  gif: { 'gif-lzw.h': 'lzw_keep lzw_add lzw_load lzw_store lzw_copy_first', 'gif-reader.c': 'copy_some clear_marks mark_all' },
  jpeg: { 'jpeg-lanes.h': 'clear_slots' },
  lossy: { 'vp8/coder.h': 'begin_lane end_lane end_partition' },
  svg: { 'svg/outline.c': 'pair_at', 'svg/path.c': 'put_point' },
  tiff: { 'tiff-lzw.c': 'copy_rest' },
  'vp8l-reader': { 'vp8l-codes.c': 'double_entries fill_entries' },
  wide: { 'jpeg-wide.c': 'load' },
  zlib: { 'zlib-reader.c': 'copy_behind' },
};

// ---- Reading C ----

const problems = [];
const spaces = (text) => text.replace(/[^\n]/g, ' ');
const withoutComments = (text) => text.replace(/\/\*[^]*?\*\/|\/\/[^\n]*/g, spaces);
// What only the memory proofs see: some of them are functions of their own, which call the ones of the module.
const withoutProofs = (text) => text.replace(/^#ifdef CBMC\n[^]*?(?=^#(?:else|endif)\b)/gm, spaces);
// What takes the place of relaxed SIMD in the module of the Go package. No proof executes that module.
const withoutOthers = (text) => text.replace(/^#if !defined\(__wasm_relaxed_simd__\)[^]*?(?=^#endif\b)/gm, spaces);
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
  const text = withoutOthers(withoutProofs(withoutComments(source)));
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
  // Tests compare all pixels of our AVIF files with those that libaom decodes, and those of HEIC files with the sums that x265
  // wrote into them. There are no proofs about this code.
  if (/^(?:test|proofs|av1|hevc)\/|^(?:avif|heic)-/.test(path)) continue;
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
for (const [, lists] of choices) put('another list', lists);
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
const chosen = size(choices.map(([, lists]) => lists));
const text = `# What shows that the SIMD code is right

[Correctness](correctness.md) · [Contributing](../CONTRIBUTING.md)

<!-- node native/test/vectors.mjs --write creates this file. -->

${count} functions of Kotsubu use SIMD instructions: they work on up to 16 samples at once.
For each one, this page says what shows that it's right.

${table(['Kind', 'Functions', 'What a mistake would do'], [
    ['[Proven for all samples](#proven-for-all-samples)', done, 'Wrong pixels, or a file that nobody can read'],
    ['[Compared with exact models](#compared-with-exact-models)', compared, 'The same'],
    ['[Only copies](#only-copies)', copied, 'The same'],
    ['[Only a choice](#only-a-choice)', chosen, 'A larger file, more time, or losses that aren\'t needed'],
  ])}

The checks fail when a new function is in none of these groups.

This is about the module of the npm package. The one of the Go package has [other
instructions](../native/simd.h) in place of relaxed SIMD, which nothing on this page covers. The code for
AVIF and HEIC isn't on it either: tests compare the pixels of [the encoder](../native/test/av1-encoder.c) and [the
decoder](../native/test/av1-decoder.c) for AVIF with those of libaom, and the pixels of [HEIC files](../native/test/hevc.c)
with the sums that x265 wrote into them. Nothing about them is proven.

## Proven for all samples

The proofs execute the compiled code with unknown samples. They show that each
result equals a formula, or is as close to it as the formula says. This is true for
all samples that the formula allows, in the few sizes and settings that each proof
looks at. They ran on December 29, 2026, and [don't run for each
release](correctness.md#which-code-the-proofs-are-about).
Whether a formula is the right one for the format has to be checked by reading.

Each proof has the name of its formula in
[formulas.mjs](../native/test/formulas.mjs), which also says what it takes for
granted about the inputs, and which code makes sure of that.

${table(['Functions', 'Formulas'], [...proven].filter(([, names]) => names.length).map(([file, names]) =>
    [`${link(file)}: ${code(names)}`, file === 'simd.h' ? 'most of them' : [...new Set(names.flatMap((x) => proofs.get(`${file} ${x}`)))].map((x) => `\`${x}\``).join(', ')]))}

## Compared with exact models

These tests run with random inputs. Where the code is in assembly, there is also
a [proof](../native/test/twins.mjs) that it does the same as the C code next to it,
which sanitizers can check.

${table(['Functions', 'Test', 'What it compares with'], Object.entries(tested).map(([test, [model, lists]]) => [rows(lists), `[${test}.c](../native/test/${test}.c)`, model]))}

## Only copies

These copy bytes in the same order, or write a constant. The memory proofs show that
they write only where they may, but not what. Only tests compare the bytes.

${table(['Functions', 'Test'], Object.entries(copies).map(([test, lists]) => [rows(lists), `[${test}.c](../native/test/${test}.c)`]))}

## Only a choice

These choose one of several ways to write a picture. A bad choice costs bytes or time,
or stores a drawing with losses that could have been stored without them. The code for
each way has a proof or a test of its own.

${table(['Functions', 'What checks each way'], choices.map(([what, lists]) => [rows(lists), what]))}
`;

// The page about correctness names two of the numbers. test/documents.test.mjs compares them.
const other = join(native, '../docs/correctness.md');
if (process.argv[2] === '--write') {
  writeFileSync(page, text);
  writeFileSync(other, readFileSync(other, 'utf8').replace(/\d+( of the(?:se)?\s+)\d+(\s+functions)/g, `${done}$1${count}$2`));
}
else if (!existsSync(page) || readFileSync(page, 'utf8') !== text) problems.push('docs/simd.md is outdated. Run: node native/test/vectors.mjs --write');
if (problems.length) {
  console.error(problems.join('\n'));
  process.exit(1);
}
console.log(`${count} functions with SIMD: ${done} are proven, ${compared} are compared with exact models, ${copied} only copy, and ${chosen} only choose.`);
