# Third-party components

Kotsubu's [MIT license](../LICENSE) covers new project code. The components
below retain their own terms. The package includes the collected notices in
`dist/THIRD_PARTY.txt`. Keep the relevant notices with your distribution. The
Worker bundler does not copy documentation into the runtime module graph.

## What each entry loads

| Module | Components | Where to inspect the source and terms |
| --- | --- | --- |
| `read-webp.wasm` and `write-webp.wasm` | Tables of the VP8 format from libwebp 1.6.0 | [Copyright](../licenses/libwebp/COPYING) and [patents](../licenses/libwebp/PATENTS) |
| `read-tiff.wasm` | Table of the colors in SGI LogLuv data from libtiff 4.7.2 | [License](../licenses/libtiff/LICENSE.md) |
| `read-svg.wasm` | Outlines of the letters in Abel Regular | [Font and SIL Open Font License](../native/svg/font.sh), [conversion](../native/svg/font.mjs) |
| `avif-write.wasm` and `avif-read.wasm`, full entry | Tables from the text of the AV1 specification | [License](../licenses/av1-spec/LICENSE) |
| `avif-library.wasm`, full entry | libavif 1.4.2 and libaom 3.15.3 | [AVIF sources](../native/complete/avif-deps.sh). The package includes the AOM patent notice. |
| `heic.wasm`, full entry | libheif 1.23.7 and libde265 1.1.3 | [HEIC sources](../native/complete/heic-deps.sh) and [changes](../native/complete/heic.patch), [relinking instructions](relink.md) |

The benchmark pages in this directory contain a few letters of Bricolage Grotesque
([SIL Open Font License](../licenses/bricolage-grotesque/OFL.txt)). They aren't in any
package.

The builds also link runtime components of Emscripten. [A
script](../native/notices.mjs) collects all notices from the pinned sources.
The npm archive includes them for both entry points. The Go package has [those for
`raster.wasm`](../go/THIRD_PARTY.txt).

## Adapted code

[A patch](../native/emmalloc-grow.patch) lets the memory allocator of
Emscripten use free space at the end of its memory, and [one for
libavif](../native/complete/avif-memory.patch) selects an encoder mode that
needs less of it. A [second libavif patch](../native/complete/avif-track.patch)
reads rotations and reflections from the display matrix of a track.
The [tables of the VP8
format](../native/vp8/tables.h) are copied from libwebp by [a
script](../native/vp8/tables.mjs), and the [table of the colors in SGI
LogLuv](../native/tiff-log.c) data comes from libtiff 4.7.2. The tables of the AV1
format, for [writing](../native/av1/encoder-tables.h) and [reading](../native/av1/tables.h), come from the text of its
specification. [A script](../native/av1/encoder-tables.mjs) copies the first ones. [Another
patch](../native/complete/heic.patch) corrects colors in libheif and libde265, and
keeps their filters. Pinned
archives and SHA-256 checks make the starting sources identifiable.

The readers for WebP, GIF, PNG, JPEG, TIFF and BMP files, the SVG renderer, the
resizers, the writers for WebP, JPEG and PNG, and the code that writes AVIF files and reads still ones are new and under
Kotsubu's license. [Tests](../native/test/references.sh) compare
them with libjpeg-turbo, libwebp, libpng, zlib-ng and libtiff, which aren't in any module. libavif and libaom
still read animated AVIF files, and a few rare kinds of still ones.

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
the npm package has these pictures themselves. For its own benchmark, the Go package has
[two pictures](../go/testdata/pictures/README.md).
