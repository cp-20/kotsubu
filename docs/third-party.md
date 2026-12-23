# Third-party components

Kotsubu's [MIT license](../LICENSE) covers new project code. The components
below retain their own terms. The package includes the collected notices in
`dist/THIRD_PARTY.txt` and Rust standard-library acknowledgements in
`dist/COPYRIGHT-library.html.gz`. Keep the relevant notices with your
distribution. The Worker bundler does not copy documentation into the
runtime module graph.

This software is based in part on the work of the Independent JPEG Group.

## What each entry loads

| Module | Components | Where to inspect the source and terms |
| --- | --- | --- |
| `raster.wasm`, both entries | libwebp and libsharpyuv 1.6.0, libjpeg-turbo 3.1.3 | [Pinned archives](../native/deps.sh), [WebP copyright](../licenses/libwebp/COPYING) and [patents](../licenses/libwebp/PATENTS), [JPEG licenses](../licenses/libjpeg-turbo/LICENSE.md) and [IJG README](../licenses/libjpeg-turbo/README.ijg) |
| `raster.wasm` | libpng 1.6.59, zlib-ng 2.3.3, libtiff 4.7.2 | [Core build](../native/deps.sh) and [TIFF build](../native/complete/tiff-deps.sh) |
| `raster.wasm` | Rust crates for simple SVG input | [Rust lockfile](../native/parsers/Cargo.lock) |
| `rare.wasm`, full entry | resvg, svg-hush, image, png, their dependencies and Abel Regular | [Locked crates](../native/complete/rare/Cargo.lock), [font and SIL Open Font License download](../native/complete/rare-build.sh) |
| `avif.wasm`, full entry | libavif 1.4.2 and libaom 3.15.3 | [AVIF sources](../native/complete/avif-deps.sh). The package includes the AOM patent notice. |
| `heic.wasm`, full entry | libheif 1.23.7 and libde265 1.1.3 | [HEIC sources and changes](../native/complete/heic-deps.sh), [relinking instructions](relink.md) |

The Emscripten and Rust builds also link runtime components. The two notice
generators [collect toolchain and core notices](../native/notices.sh) and
[add optional codecs, fonts and crates](../native/complete/notices.py).
The npm archive includes these files for both entry points.

## Adapted code

Kotsubu changes selected functions of libwebp's lossless encoder and
decoder. See the patches in `native/webp-*.patch` and the [raster link
step](../native/compact.sh). [Another patch](../native/emmalloc-grow.patch)
lets the memory allocator of Emscripten use free space at the end of its
memory, and [one for libavif](../native/complete/avif-memory.patch) selects an
encoder mode that needs less of it. The [tables of the VP8
format](../native/vp8/tables.h) are copied from libwebp by [a
script](../native/vp8/tables.py). The native build also adjusts SIMD
detection and the HEIC build. Pinned archives and SHA-256 checks make the
starting sources identifiable.

The readers for GIF, PNG and JPEG, the resizers, the VP8 encoder and an
encoder for pictures with few colors are new code under Kotsubu's license.
libpng and libjpeg-turbo read the files that these readers leave to them,
such as interlaced PNG and JPEG with arithmetic coding.

## HEIC

The full entry ships **a separate LGPL decoder module**. The npm tarball
includes the upstream source archives, wrapper, build changes and linker
command in `dist/relink/`. Users can modify the libraries and replace
`heic.wasm` and its loader. See [Rebuild the HEIC decoder](relink.md).
The lite entry omits the HEIC runtime module.

## Development and benchmark data

Benchmark-only npm and Python packages do not run inside Kotsubu.
The [workload guide](../bench/README.md) documents photograph credits and
the generation procedure. The repository stores measurements and scripts.
No benchmark images are distributed with the npm package.
