// relaxed.mjs WAT SYMBOLS: whether each CPU makes the same pictures with this module.
//
// Relaxed SIMD instructions are fast because their results depend on the CPU for
// some operands. simd.h uses a few of them, and says how it avoids such operands.
// LLVM would also choose others by itself, for example one that joins a product and
// a sum of floats, and rounds only once if the CPU can. compact.sh forbids that for
// our files. This fails if there is still one.
//
// WAT comes from wasm-dis, and SYMBOLS from emcc.
import { readFileSync } from 'node:fs';

const allowed = new Set([
  'i8x16.relaxed_swizzle', 'i16x8.relaxed_q15mulr_s', 'i16x8.relaxed_dot_i8x16_i7x16_s',
  'i16x8.relaxed_laneselect',
  // LLVM makes these of casts. C only defines them for numbers that fit, and tests stop at others.
  'i32x4.relaxed_trunc_f32x4_s', 'i32x4.relaxed_trunc_f32x4_u',
]);
// Parts of libjpeg which nothing calls
const unused = new Set(['jpeg_fdct_float']);

const [wat, symbols] = process.argv.slice(2).map(file => readFileSync(file, 'utf8'));
const names = new Map(symbols.split('\n').map(line => line.split(/:(.*)/s).slice(0, 2)));
const imports = wat.match(/^ \(import .*\(func /gm)?.length ?? 0;
const found = new Set();
let seen = 0;
for (const [, number, body] of wat.matchAll(/^ \(func \$(\S+) (.*?)^ \)/gms)) {
  const name = /^\d+$/.test(number) ? names.get(String(imports + Number(number))) : number;
  for (const [instruction] of body.matchAll(/\w+\.relaxed_\w+/g)) {
    seen++;
    if (!allowed.has(instruction) && !unused.has(name)) found.add(`${name} has ${instruction}`);
  }
}
if (!seen || seen !== wat.match(/\.relaxed_/g).length) throw new Error('some relaxed instructions are in no function that this has seen');
if (found.size) {
  console.error([...found].join('\n'), '\nThe results of these instructions depend on the CPU.');
  process.exit(1);
}
