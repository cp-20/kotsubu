# Contributing to Kotsubu

Install [the npm package](README.md) if you only want to convert images.
The steps below rebuild the native codecs, run the tests and produce the
same package layout used for distribution.

## Build

Use Linux x86-64 with Bash, Git, Node.js 24, npm 11, Python 3.12 for Emscripten,
and ordinary C/C++ build tools. On Ubuntu 24.04 the additional packages are
`build-essential cmake ninja-build pkg-config curl patch unzip zstd ffmpeg`.
The build needs several GiB of free space for toolchains and static libraries.

```sh
git clone https://github.com/cp-20/kotsubu.git
cd kotsubu
npm ci --ignore-scripts
bash scripts/one-cpu.sh bash scripts/toolchain.sh
source build/tools/env.sh
npm run build
npm run check
```

The [toolchain script](scripts/toolchain.sh) installs Emscripten 7.0.5,
Lean 4.37.1, CBMC 6.11.0 and z3 5.5.0 in `build/tools/`. Source `build/tools/env.sh`
again in a new shell.

The dependency scripts download pinned archives, verify SHA-256 digests,
apply patches and build single-threaded libraries under `build/native/`.
The link steps produce three Wasm modules and generated JS in `build/wasm/`.
`npm run assemble` copies the runtime and the relevant source and license
files into `dist/`. If you only change the JavaScript or declarations,
`npm run assemble` reuses the existing Wasm. Rerun `npm run build` after
native changes. After changing dependency versions, flags or toolchains,
start with an empty `build/native/` and `build/wasm/`.

## Test

```sh
npm run check
npm run test:native
npm run test:formats
npm run bench:check
npm run bench -- --smoke
```

| Command | Coverage |
| --- | --- |
| `npm test` | API behavior, byte ownership, animation, errors, concurrency, input streams and requests that end in the middle of a conversion. Valid files with unusual properties or of the largest sizes. Conversions with exactly the memory that the proofs assume. [Properties](test/properties/) of thousands of made pictures |
| `npm run test:types` | TypeScript consumers under NodeNext and Workers bundler resolution |
| `npm run test:pack` | Pack, install offline in an empty project, run Node.js and use Wrangler dry runs with local workerd for both entries |
| `npm run check` | The preceding three checks |
| `npm run test:browser` | `kotsubu/browser` in Chromium, or `-- firefox`, `-- webkit` and, on a Mac, `-- safari`: as plain files, from another address, and with esbuild, webpack and Vite. It downloads them and the browser |
| `npm run test:webkit` | 270 files in WebKit 26.0 and 26.4, which it downloads. Compilers of older versions make mistakes in code that runs often, and these files show whether we avoid them |
| `npm run test:native` | [Checks of the C code](native/test/) against exact models and [other libraries](native/test/references.sh) for random and damaged input, and of the whole raster module, with address and undefined behavior sanitizers. The compiled functions with SIMD, compared with their formulas for random numbers. Byte comparisons with checked-in generated code. For a part of it, use `bash scripts/one-cpu.sh bash scripts/test-native.sh codecs`, `simd` or `module` |
| `npm run test:proofs` | The [proofs](docs/proofs.md) with z3 and CBMC, and those about sizes and memory. No merge or release needs them. Those in Lean about files run with `lake build` in `native/proofs` |
| `npm run test:memory` | Only the [memory proofs](native/proofs/memory/) with CBMC, on all CPUs. They take 10 hours of CPU time at first. A proof only runs again if its function or something that it needs has changed; comments don't count |
| `npm run test:planted` | Whether the proofs refuse [wrong versions](native/proofs/memory/planted/) of the code. This takes several hours of CPU time |
| `npm run test:formats` | [Files of all formats](native/test/readers/), valid and damaged, from random writers, ffmpeg and libvips. The package, the definitions in Lean, ffmpeg and libvips have to show the same pixels, times and repetitions, and results have to be right by the definitions |
| `node test/svg-prices.mjs` | How long the module works on SVG files that use one thing as often as possible, until it refuses them. It takes about 20 minutes and doesn't run in CI. Use it after changes in [native/svg](native/svg/) or of its [prices](native/svg/work.h), and add new elements and attributes to it |
| `node native/test/passes.mjs` | The rounds of each loop in the raster module, compared with [a table](native/test/passes.txt). CI uses random files and the files of the C and format tests. Each loop must run or have a reason why it cannot. The check also finds entries for loops that are gone, and limits that would be too low for larger files |
| `npm run bench:check` | The [results of the benchmark](bench/results/), the published page and the numbers in both READMEs |
| `npm run bench -- --smoke` | The whole benchmark with one picture of each kind. It downloads them |

[See the benchmark guide](bench/README.md) for the full measurement
procedure. The native build and benchmarks run on one allowed logical CPU.
The first build compiles codecs and may take a while.

Before pushing, `node scripts/test-ci.mjs` builds the current commit and runs
the package job in a fresh checkout, including the smoke benchmark, packing
and the tests on Node.js 22.19.0. Commit your changes first. Use Node.js
24.19.0 and the system packages above. Each job installs its own dependencies
and tools in a temporary directory. Only the archives that CI would pass to
it come from earlier jobs.

Select jobs by name, for example `node scripts/test-ci.mjs module` runs
`codecs` and `formats-1` through `formats-3` for the pictures, then `module`.
The other choices are `package` and `simd`, and `all` runs every test in turn.
`proofs` runs what [the workflow for proofs](.github/workflows/proofs.yml) does, without
a cache, or parts of it: `compiled`, `definitions`, `memory-1` through `memory-8`,
`planted-1` through `planted-3`, `planted-programs` and `planted-compiled`. To use a
build of the same commit from CI, add `--archive path/to/built.tar.zst`.

After changes to loops, make a new table with the same pictures that CI uses.
Check any higher bounds before keeping them.

```sh
export KEEP=$(mktemp -d)
bash scripts/one-cpu.sh bash scripts/test-native.sh codecs
npm run test:formats
BUILD_DIR=$PWD/build/native OUT_DIR=$PWD/build/native/counted COUNT=1 bash scripts/one-cpu.sh bash native/compact.sh
node native/test/passes.mjs build/native/counted/raster.mjs --files "$KEEP" --rounds 3000 --write
rm -r -- "$KEEP"
unset KEEP
```

## Code map

- [src/api.mjs](src/api.mjs) defines the public input, options and results.
  Node.js resolves lazy file loaders. Workers statically import compiled
  Wasm through their own conditional exports.
- [src/engine/](src/engine/) owns module lifetimes, codec selection, stream
  buffering, animation writers and the smallest-file decision. Codecs are
  only available inside `use()` of [modules.mjs](src/engine/modules.mjs).
  It notices when Cloudflare stopped a request there, which runs no
  exception handler, and gives the next one a new instance.
- [src/serve/](src/serve/) makes a `Response` from a `Request`: what caches may keep, and
  which smaller file comes later. It doesn't know where it runs.
- [src/providers/](src/providers/) knows that: Cloudflare, Node.js with Bun and Deno, and web pages.
  [src/frameworks/](src/frameworks/) connects Kotsubu with Astro and Next.js. No layer
  knows one that comes after it, and [a test](test/layers.test.mjs) says so.
- [native/codecs.c](native/codecs.c) and [native/gif.c](native/gif.c) connect
  readers, resizers and encoders. [parts.mjs](native/parts.mjs) makes a module of
  them, and one for each format that uses the memory of the first one. It has a list of
  the functions that are optimized for speed alone. If you write a new one that takes
  much time, add it there and measure again. [compact.sh](native/compact.sh)
  makes one module of the same code, for the Go package and for tests.
- Readers: [GIF](native/gif-reader.c), [PNG](native/png-reader.c),
  [JPEG](native/jpeg-reader.c), [lossy WebP](native/vp8/decoder.c) and
  [BMP](native/bmp.c). The one for JPEG has a
  [slower part](native/jpeg-rare.h) for rare kinds. The frames of
  [animated PNG](native/apng.c) and [WebP](native/webp-reader.c) files are drawn
  on [a canvas](native/animation.h), where [over.h](native/over.h) mixes their
  colors.
- Resizers: [stills](native/resize.c) with [their Lanczos kernel](native/strips.c),
  [changed parts of animations](native/shrink.c) and
  [JPEG without a detour to RGB](native/planes.c). Their weights come from
  [lanczos.c](native/lanczos.c) and [areas.c](native/areas.c).
- Encoders: [JPEG](native/jpeg-writer.c), [PNG](native/png-writer.c) with
  [its compression](native/deflate.c), [lossy WebP](native/vp8/encoder.c), and
  lossless WebP [for few colors](native/vp8l.c) and
  [for any number of them](native/vp8l-any.c).
- [The SVG renderer](native/svg/): [document.c](native/svg/document.c) reads a
  file and drops what isn't harmless. It also writes the compact vector.
  [draw.c](native/svg/draw.c) walks through the elements, and
  [paint.c](native/svg/paint.c) fills the areas that [cover.c](native/svg/cover.c)
  finds for each outline.
- AVIF has modules and a memory for each of them, which [avif-link.sh](native/complete/avif-link.sh)
  makes. `avif-write.wasm` has [our encoder](native/av1/encoder.c), and
  [avif-writer.c](native/avif-writer.c) puts the data into a file. `avif-read.wasm` has [our
  decoder](native/av1/decoder.c), and [avif-reader.c](native/avif-reader.c) makes pixels of its data.
  [movie.c](native/av1/movie.c) keeps whole frames for animations, where one refers to others.
- [Rules.lean](native/proofs/Rules.lean) has the rules for sizes and for the
  memory. [Write.lean](native/proofs/Write.lean) generates code for C and
  JavaScript from them. [Claims.lean](native/proofs/Claims.lean) tells what is
  proven about them. The other files next to it are the proofs.
- [formulas.mjs](native/test/formulas.mjs) tells what the
  [SIMD functions](native/test/kernels.c) have to compute.
  [prove.mjs](native/test/prove.mjs) proves it with z3, for which
  [symbolic.mjs](native/test/symbolic.mjs) executes their Wasm code. A new function
  with SIMD needs such a proof, or a place in the lists of
  [vectors.mjs](native/test/vectors.mjs), which writes [a table](docs/simd.md).
- [contracts.h](native/contracts.h) has the words for what a function promises
  about memory. [prove.mjs](native/proofs/memory/prove.mjs) proves the
  promises with CBMC.

V8 compiles each Wasm function when it runs for the first time and optimizes
it later on another thread. [native/simd.h](native/simd.h) explains the
macros that keep functions small, constants in registers and instructions
in order. Check changes to hot loops with a profile of optimized code. Small
rewrites can cost or save 10%.

To run one of the native checks, or more rounds of it, use for example
`bash scripts/one-cpu.sh bash native/test/run.sh png 5000` with
`BUILD_DIR="$PWD/build/native"`. `bash native/test/prove.sh jpeg_color`
only checks the proofs for that function. It uses all CPUs, like the whole
`prove.sh`.

## Changes to proven code

**A change doesn't need a proof. It needs tests that can fail.** Compare the new code with
a plain version for random inputs, or add [a property](test/properties/README.md). Plant a mistake
to see that the test finds it. If a function with a proof changes and you don't prove it again, add it
to [the list](docs/correctness.md#which-code-the-proofs-are-about).

**A tricky optimization is welcome if a proof covers it.** Tests with random
samples miss a mistake that needs a rare combination of them. This is how to write one:

- For arithmetic, call the function from `kernels.c`, and write down in
  `formulas.mjs` what it has to compute, in the words of the specification. The
  formula should be plain. z3 has to do the rest. If it finds a wrong case,
  the message has the samples. `prove.sh` first tells which ways through the
  code have no proof, and `prove.sh ways` only does that. If something fails,
  all the rest still runs, and the end lists what has failed. Add cases that go
  there, or say in `never.mjs` why nothing can.
- For a function that reads untrusted data, write its `PROMISE` next to it and
  a `LOOP` at each loop. `proofs/memory/prove.mjs` finds it there, and
  `prove.mjs --missing` fails if there are more functions without a proof than
  [unproven.txt](native/proofs/memory/unproven.txt) lists. It is easier to prove
  if indexes are limited at the few places where they come from, than if they
  rely on something far away.
- If such a proof fails, the message has the line, and tells in the words of
  `contracts.h` what isn't always true there. It also has the command that shows
  how this can happen.
- The proof also checks the calculations in a promise, from left to right. So
  say how large the numbers are before you use them, for example
  `n <= MOST && size >= 16 * n`. If `gives()` begins with a condition about the
  returned value, both sides of it have to be possible.
- To see that a proof notices mistakes, add some to the lists in
  [planted/](native/proofs/memory/planted/), and run
  `node native/proofs/memory/planted.mjs FUNCTION`. A refusal only counts if the
  same run accepts the code without the mistake: something else could be wrong,
  too.
- To run the proofs of the arithmetic, start `native/test/prove.sh` on the merged state. It only
  repeats a proof if something has changed that it uses: its formulas, the
  compiled functions that it executes, or our tools. Without earlier results it
  takes more than two hours of CPU time, so copy `build/native/proven` from
  another checkout.
- Also run `npm run test:memory` there, and not only the proofs of
  the files that have changed: a change in one file can take away the proof of a
  function in another. It remembers what it has proven. With 8
  CPUs it takes less than 2 minutes if nothing has changed, a few more after
  most changes, up to an hour if a type has changed that many files use, and an
  hour and a half without earlier results. Those of another checkout also count
  with `npm run test:memory -- --also FOLDER`, for its `build/native/memory`.
- [proofs.yml](.github/workflows/proofs.yml) proves everything on GitHub, without earlier results.
  It only runs when somebody starts it. After it has passed, write its version or commit into
  [correctness.md](docs/correctness.md#which-code-the-proofs-are-about), and empty the list of
  changed functions.
- No proof should take more than five minutes. If one does, the reason often is
  a product of two variables. [lines.h](native/lines.h) has facts about these.
  Otherwise, move a part of the function to a `static inline` function with a
  promise of its own. If no part is slower than the others, "parts" in the
  comment of the function divides its checks into several proofs, and "separate"
  often helps if a promise has many conditions, see the options in `prove.mjs`.
- For a new size rule, add its definition to `Rules.lean`, what it's good for to
  `Claims.lean`, and the proof to one of the other files. Then write the
  generated files again, as `native/proofs/check.sh` does for the comparison.
- For code that requests more memory, change its plan in `Rules.lean`. The
  proof tells whether the sum still fits, and `test/memory.test.mjs` whether
  the plan is true. `native/test/memory.mjs` tells which requests are not in the
  plan, and which blocks counted at that moment.
- A request names the entry of the plan that has room for it, for example
  `malloc(planned(4 * w, PLAN_LAST(w)))`. [planned.h](native/planned.h) has the
  macros, and `Write.lean` generates the entries in `plan.h`. The memory proof of
  the function shows that the size isn't larger, and `native/test/memory.mjs`
  compares the blocks of each name with the plan. The functions that don't do that
  yet are in [unplanned.txt](native/proofs/memory/unplanned.txt).
- `try_malloc()` is for a block that the code can do without. If this
  is a reason for status 413, the proof fails.

Computers check the proofs. They can't tell whether a claim says what it should.
So a review of such a change has to read `Rules.lean`, `Claims.lean` and
`formulas.mjs`, and compare them with the code and with the specification.

## Before opening a pull request

Include a small reproducible example and the behavior you expect. Prefer a
generator over a binary fixture. Use only data you can share publicly.
Keep local images, secrets, build products and personal file paths out of
the diff. Add a regression test for behavior changes.

For performance work, include the workload, quality, dimensions, CPU, output
size, memory and fidelity results. Report slower cases too. Avoid replacing
the reference data with a run from a different machine solely to claim a
speedup. For report changes, inspect 390 px and 1440 px layouts, and use
the front page with a keyboard, too.

See [third-party components](docs/third-party.md) when changing dependencies
or patches. Keep license texts intact. See [the release checklist](docs/releasing.md)
for package publication.
