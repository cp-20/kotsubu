# Contributing to Kotsubu

Install [the npm package](README.md) if you only want to convert images.
The steps below rebuild the native codecs, run the tests and produce the
same package layout used for distribution.

## Build

Use Linux x86-64 with Bash, Git, rustup, Node.js 24, npm 11, Python 3.12
and ordinary C/C++ build tools. On Ubuntu 24.04 the additional packages are
`build-essential cmake ninja-build pkg-config curl patch zstd python3-venv libcairo2`.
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

The [toolchain script](scripts/toolchain.sh) installs Emscripten 7.0.5
and Lean 4.37.1 in `build/tools/`. It installs Rust 1.99.1, both
`wasm32-unknown-emscripten` and `wasm32-unknown-unknown`, the standard
library sources and Rust's license documentation through rustup. The
presence of `rust-src` affects embedded panic locations. Install it before
the first build to reproduce the release binaries. The script leaves the
default toolchain unchanged. Source `build/tools/env.sh` again in a new shell.

The dependency scripts download pinned archives, verify SHA-256 digests,
apply patches and build single-threaded libraries under `build/native/`.
The link steps produce four Wasm modules and generated JS in `build/wasm/`.
`npm run assemble` copies the runtime and the relevant source and license
files into `dist/`. If you only change the JavaScript or declarations,
`npm run assemble` reuses the existing Wasm. Rerun `npm run build` after
native changes. After changing dependency versions, flags or toolchains,
start with an empty `build/native/` and `build/wasm/`.

## Test

```sh
npm run check
npm run test:native
python3 -m venv build/bench-venv
source build/bench-venv/bin/activate
python -m pip install -r bench/requirements.txt
npm run test:formats
npm run bench:check
npm run bench -- --smoke
```

| Command | Coverage |
| --- | --- |
| `npm test` | API behavior, byte ownership, animation, errors, concurrency and input streams |
| `npm run test:types` | TypeScript consumers under NodeNext and Workers bundler resolution |
| `npm run test:pack` | Pack, install offline in an empty project, run Node.js and use Wrangler dry runs with local workerd for both entries |
| `npm run check` | The preceding three checks |
| `npm run test:native` | Rust row filters and readers, C differential tests, Lean models and byte comparisons with checked-in generated code |
| `npm run test:formats` | Independently generated PNG, JPEG, TIFF, BMP, GIF, WebP, HEIC, APNG and AVIF inputs, pixel and timing checks with Pillow |
| `npm run bench:check` | Matrix completeness, statistics, generated files, offline interactions and CSV |
| `npm run bench -- --smoke` | Short end-to-end run through every benchmark implementation and verifier |

[See the benchmark guide](bench/README.md) for the full measurement
procedure. The native build and benchmarks run on one allowed logical CPU.
The first build compiles codecs and may take a while.

## Code map

- [src/api.mjs](src/api.mjs) defines the public input, options and results.
  Node.js resolves lazy file loaders. Workers statically import compiled
  Wasm through their own conditional exports.
- [src/engine/](src/engine/) owns module lifetimes, codec selection, stream
  buffering, animation writers and the smallest-file decision.
- [native/](native/) contains C/C++ adapters, upstream patches and the
  [Rust resizer](native/resize/). [The general readers](native/complete/rare/)
  have a separate Wasm memory. AVIF and HEIC have separate modules too.
- [The size model](native/complete/Size.lean) generates the JS candidate
  comparison and a C early-exit rule. [The other Lean files](native/live/)
  model fixed-point half scaling, offset handling and WebP bit writing.
  These proofs address specific invariants. They do not certify the full
  parsers, codecs, generated machine code or host runtime.

## Before opening a pull request

Include a small reproducible example and the behavior you expect. Prefer a
generator over a binary fixture. Use only data you can share publicly.
Keep local images, secrets, build products and personal file paths out of
the diff. Add a regression test for behavior changes.

For performance work, include the workload, quality, dimensions, CPU, output
size, memory and fidelity results. Report slower cases too. Avoid replacing
the reference data with a run from a different machine solely to claim a
speedup. For report changes, inspect 390 px and 1440 px layouts in light
and dark mode and exercise the selectors with a keyboard.

See [third-party components](docs/third-party.md) when changing dependencies
or patches. Keep license texts intact. See [the release checklist](docs/releasing.md)
for package publication.
