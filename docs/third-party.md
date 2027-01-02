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
| `avif-write.wasm` and `avif-read.wasm`, full entry | Tables from the text of the AV1 specification | [License](../licenses/av1-spec/LICENSE) and [patents](../licenses/aom/PATENTS) |

The benchmark pages in this directory contain a few letters of Bricolage Grotesque
([SIL Open Font License](../licenses/bricolage-grotesque/OFL.txt)). They aren't in any
package.

The builds also link runtime components of Emscripten. [A
script](../native/notices.mjs) collects all notices from the pinned sources.
The npm archive includes them for both entry points. The Go package has [those for
its two modules](../go/THIRD_PARTY.txt).

## Adapted code

[A patch](../native/emmalloc-grow.patch) lets the memory allocator of
Emscripten use free space at the end of its memory.
The [tables of the VP8
format](../native/vp8/tables.h) are copied from libwebp by [a
script](../native/vp8/tables.mjs), and the [table of the colors in SGI
LogLuv](../native/tiff-log.c) data comes from libtiff 4.7.2. The tables of the AV1
format, for [writing](../native/av1/encoder-tables.h) and [reading](../native/av1/tables.h), come from the text of its
specification. [A script](../native/av1/encoder-tables.mjs) copies the first ones.
Pinned archives and SHA-256 checks make the starting sources identifiable.

The readers for WebP, GIF, PNG, JPEG, TIFF and BMP files, the SVG renderer, the
resizers, the writers for WebP, JPEG and PNG, and the reader and writer for AVIF files are new and under
Kotsubu's license. [Tests](../native/test/references.sh) compare
them with libjpeg-turbo, libwebp, libpng, zlib-ng, libtiff, libaom and libavif, which aren't in any module.

## Development and benchmark data

Packages that only the tests and the benchmark use do not run inside Kotsubu.
The benchmark downloads public pictures. [Its list](../bench/pictures.json)
names the author and the license of each one, and so does the
[published page](https://cp-20.github.io/kotsubu/numbers.html#list). The website has two of them, photos by
[Sheila Sund](https://www.flickr.com/photos/sheila_sund/15183868531) under CC BY 2.0 and
[swethabc9](https://wordpress.org/photos/photo/4616ac6295/) under CC0, and
[191 others](../bench/results/wall.json) cut to small squares, each under its own license. It also shows [an iceberg](https://commons.wikimedia.org/wiki/File:Iceberg_in_North_Star_Bay,_Greenland.jpg) by Jeremy Harbeck of NASA, and smaller pictures that Kotsubu has made of it. That one is in the public domain. The npm package has none. For its own benchmark, the Go package has
[two pictures](../go/testdata/pictures/README.md).
