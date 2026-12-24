# Third-party components

Kotsubu's [MIT license](../LICENSE) covers new project code. The components
below retain their own terms. The package includes the collected notices in
`dist/THIRD_PARTY.txt`. Keep the relevant notices with your distribution. The
Worker bundler does not copy documentation into the runtime module graph.

This software is based in part on the work of the Independent JPEG Group.

## What each entry loads

| Module | Components | Where to inspect the source and terms |
| --- | --- | --- |
| `raster.wasm`, both entries | libwebp 1.6.0, libjpeg-turbo 3.1.3 | [Pinned archives](../native/deps.sh), [WebP copyright](../licenses/libwebp/COPYING) and [patents](../licenses/libwebp/PATENTS), [JPEG licenses](../licenses/libjpeg-turbo/LICENSE.md) and [IJG README](../licenses/libjpeg-turbo/README.ijg) |
| `raster.wasm` | zlib-ng 2.3.3 | [Core build](../native/deps.sh) |
| `raster.wasm` | Outlines of the letters in Abel Regular | [Font and SIL Open Font License](../native/deps.sh), [conversion](../native/svg/font.mjs) |
| `avif.wasm`, full entry | libavif 1.4.2 and libaom 3.15.3 | [AVIF sources](../native/complete/avif-deps.sh). The package includes the AOM patent notice. |
| `heic.wasm`, full entry | libheif 1.23.7 and libde265 1.1.3 | [HEIC sources and changes](../native/complete/heic-deps.sh), [relinking instructions](relink.md) |

The builds also link runtime components of Emscripten. [A
script](../native/notices.mjs) collects all notices from the pinned sources.
The npm archive includes them for both entry points.

## Adapted code

Kotsubu changes selected functions of libwebp's decoders, and uses nothing of
its encoders. See the patches in `native/webp-*.patch` and the [raster link
step](../native/compact.sh). [Another patch](../native/emmalloc-grow.patch)
lets the memory allocator of Emscripten use free space at the end of its
memory, and [one for libavif](../native/complete/avif-memory.patch) selects an
encoder mode that needs less of it. The [tables of the VP8
format](../native/vp8/tables.h) are copied from libwebp by [a
script](../native/vp8/tables.mjs), and the [table of the colors in SGI
LogLuv](../native/tiff-log.c) data comes from libtiff 4.7.2. The native build
also adjusts SIMD detection, the checksums of zlib-ng and the HEIC build. Pinned
archives and SHA-256 checks make the starting sources identifiable.

The readers for GIF, PNG, JPEG, TIFF, BMP and animations, the SVG renderer, the
resizers and the encoders for JPEG and PNG files and for lossy and lossless
WebP pictures are new code under Kotsubu's license.
libjpeg-turbo reads the files that the reader for JPEG leaves to it, such as
those with arithmetic coding. Tests compare the reader for TIFF files with
[libtiff](../native/complete/tiff-deps.sh), which isn't in any module.

## HEIC

The full entry ships **a separate LGPL decoder module**. The npm tarball
includes the upstream source archives, wrapper, build changes and linker
command in `dist/relink/`. Users can modify the libraries and replace
`heic.wasm` and its loader. See [Rebuild the HEIC decoder](relink.md).
The lite entry omits the HEIC runtime module.

## Development and benchmark data

Packages that only the tests and the benchmark use do not run inside Kotsubu.
The benchmark downloads public pictures. [Its list](../bench/pictures.json)
names the author and the license of each one, and so does the
[published page](https://cp-20.github.io/kotsubu/). Neither the repository nor
the npm package has the pictures themselves.
