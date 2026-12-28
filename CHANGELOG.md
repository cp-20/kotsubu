# Changelog

## Unreleased

### Changed

- Lossy animations made from WebP and PNG files are smaller, by 20 % in the
  median of 30 recordings: only the pixels that change are stored again.
- Lossy animations no longer store changes that nobody sees at their quality,
  such as the noise of a recorded screen. Half of the recordings get 4 % smaller
  or more, those with noise up to 50 %.
- Lossy WebP files have better quality for their size: at the same quality by
  SSIMULACRA2, photos need about 16 % fewer bytes at a width of 360 pixels, large
  photos 19 %, screenshots 8 % and drawings 5 %. Smooth areas show fewer squares.
  At quality 80, files are 3 to 8 % smaller than before and look better. At this
  width, photos take about 0.2 ms longer. With 1000 pixels, photos need 14 to 19 %
  fewer bytes at the same quality, and take 0.3 ms longer.
- Small lossy WebP files are another 1 % smaller at the same quality. This is for
  still pictures of 65 to 300 blocks of 16 × 16 pixels, such as 256 × 256 or
  320 × 240. Photos of this size take up to 0.1 ms longer.
- Where a drawing, a screenshot or a sticker became a lossy WebP file, it's now often a
  lossless one with fewer colors, if that is smaller. Its edges are sharper. At a width of 360
  pixels, all screenshots, drawings and stickers together take 6 % fewer bytes at
  quality 90 and 1 % fewer at 80, and at 1000 pixels 0.5 %. Photos and files without
  losses stay the same.
- Thin colored lines and colored text keep their brightness in lossy WebP files
  made from still pictures that aren't JPEG or WebP files. On a dark ground, they
  also keep more of their color. A few files get much smaller by this, and most hardly
  change: at the same quality by SSIMULACRA2 and a width of 360 pixels, screenshots in PNG
  files need about 2 % fewer bytes on average, and half of them less than about 1 %. Icons
  need 4 to 5 % fewer on average. At the same setting, files have about the same size. This
  takes up to 0.1 ms.
- The same goes for JPEG files below quality 90, unless they are made from JPEG or
  WebP files. At quality 80 and the same quality by SSIMULACRA2, drawings and
  screenshots need 5 % fewer bytes on average, and half of them at least 1 to 2 %. At
  the same setting, files keep their size. This takes up to 0.1 ms, and 0.13 ms at a
  width of 1000 pixels.
- JPEG files take less time, with the same pixels: at a width of 1000 pixels and
  quality 80, photos 6 % less for the whole conversion, and drawings and screenshots about
  10 %. At 360 pixels, drawings and screenshots take 1 to 4 % less. Below
  quality 97, progressive files with more than 409,600 pixels (640 × 640) no longer send the
  last bits of brightness apart. This is a part of the saved time, and makes photos about 1 %
  larger. With `effort: "small"`, all files still do that, and with `"fast"`, none.
- JPEG files have better quality for their size: at the same quality by
  SSIMULACRA2, photos, screenshots and drawings need 8 to 9 % fewer bytes at a
  width of 360 pixels, and 7 to 10 % at 1000. At the default quality of 90, files
  have about the same size as before and look better. Text and lines on white have
  less noise around them.
- JPEG files have new quantization tables, and get another 5 to 7 % smaller at the same
  quality by SSIMULACRA2, from quality 75 on and at all sizes. At the same number,
  photos with a width of 360 pixels are 4 to 7 % smaller and look the same. With 1000
  pixels they are about 10 % smaller, and their score is up to 1.5 points lower. Drawings
  and screenshots with a quality of 60 to 80 are up to 3 % larger and look better.
- Photos in lossy WebP files become smaller JPEG files in about 27 % less time (60
  photos of 0.8 megapixels to 360 pixels, median, AMD EPYC). Their colors no longer
  become RGB at full size. So thin colored lines come closer to those in the picture
  from which the WebP file was made. These JPEG files are about 1 % larger at quality
  80, and 3 % at 90. To WebP, such photos take about 7 % less time, and those files
  are about 1 % larger.
- Progressive JPEG files are read faster. Photos of 1 to 6 megapixels take about 9 % less
  time to become WebP files with a width of 360 pixels.
- Small JPEG files need fewer tables, with the same pixels. At quality 80, those of
  64 × 64 pixels are 3 to 5 % smaller, and drawings with a width of 360 pixels 2 %.
- JPEG files with up to 10,000 pixels are baseline instead of progressive, and with
  up to 16,384 at a quality of 80 or less. At quality 80, this makes them 9 to 11 %
  smaller at 32 × 32 pixels and 4 to 6 % at 64 × 64, with the same pixels.
- With `format: "jpeg"`, pictures without any color become grayscale JPEG files if that
  is shorter. They show exactly the same. Gray photos take 5 % less space with a width
  of 128 pixels and 2 % with 360, and gray drawings and screenshots 10 to 18 % in the
  mean. Files of `"baseline-jpeg"` always have three components, for programs that
  [treat grayscale files in another way](docs/api.md#formats).
- More animations convert. A frame that only changes a small rectangle no longer
  counts as a whole picture for the
  [limits](docs/api.md#resource-bounds). Of 80 public recordings of screens, 64
  convert to a width of 360 pixels, instead of 44.
- A few lossy animations can now be larger than the 12 MiB that a result can have.
  We only know this from animations made for it: strong noise with transparent
  pixels, 1000 to 1400 pixels wide. The edges between their frames now keep the
  right colors, and that takes more space. None of the 101 public files that 0.3.0
  converts is refused.
- Lossless WebP with up to 160,000 pixels. With a width of 360 pixels, drawings
  take 13% less space, screenshots and photos 2%, and gray photos 26%. This takes
  0.2 to 0.5 ms longer.
- PNG files are smaller: those made from drawings by 5 to 8 % in the mean, and
  those from screenshots by 3 to 6 %. It depends on the picture whether its rows
  get filters, and small pictures get a more thorough search. This takes 0.1 to
  0.5 ms more in the mean. A few pictures get up to 14 % larger.
- Pictures with a heading or a photo above a table get a lossy WebP file again where that is much
  smaller. Some took up to 15 times as many bytes, because only the rows of the table counted.
- Backgrounds with gradients along their rows and columns stay without losses, also with lines on them.
  Such a card with 500 x 500 pixels takes 656 bytes instead of 8,130.
  So do those that are slanted by 45 degrees, as in `linear-gradient(135deg, ...)`: 1,430 bytes instead
  of 5,110 for one with 500 x 500 pixels, and 3,450 instead of 15,066 with a card and text on it.
- `effort` also works for PNG files. With `"fast"`, drawings and icons take 10 to
  25 % less time and large photos 15 to 20 %, with files that are 1 to 5 % larger. With
  `"small"`, drawings get 2 to 4 % smaller and take 40 to 70 % more time.
- `effort` also works for animations without losses. Animated PNG files take 8 to 13 % less time
  with `"fast"`, and get 1 to 4 % larger. With `"small"`, they get 1 to 9 % smaller, and lossless WebP
  animations 4 to 12 %, but these take 1.6 to 2.4 times as long.
- Pictures of regular colors, scattered like noise, no longer take up to three times as long as others.
  Their colors got neighboring places in the tables that find them. No file changes.
- PNG files of patterns with a light gradient are much less often far too large.
  Of 2,106 pictures made for it, 135 instead of 680 have more than 1.5 times the
  bytes of the best way to write them. The worst still has 18 times as many. Of
  the public pictures, two screenshots get 14 to 20 % smaller, and hardly any
  other changes. Screenshots take up to 0.1 ms longer in the mean.
- PNG files with lines at equal distances on a gradient are less often far too
  large. The rows that tell about the filters had equal distances, too, so all of
  them could be such lines. No public picture changes. Photos take up to 0.03 ms
  longer in the mean.
- Larger lossless WebP pictures with up to 256 colors. Gray photos take 29% less
  space and less time. Drawings with a width of 1000 pixels take 18 % less space in the
  mean, and with all changes together 0.2 ms longer (AMD EPYC). The more pixels and edges
  a large picture has, the less time the search gets, because Workers have only 10 ms.
- Lossless WebP pictures of smooth gradients can be hundreds of times smaller. When
  their colors repeat, for example because they are wider than 384 pixels, the
  encoder took them for a drawing or a photo: 59 KB instead of about 100 bytes. It now
  tries three ways for such pictures. All others stay as they are, and take the
  same time.
- Lossless WebP pictures of gray photos with up to 256 colors are up to 28 % smaller
  if they have much detail. The encoder took a table of their colors too often.
- Lossless WebP animations whose large first frame repeats a pattern can be hundreds
  of times smaller. This frame is searched like a still picture then.
- Lossless WebP animations with 256 colors or more in a frame are smaller at their own
  size: pixels that don't change are only stored again if that takes fewer bytes.
  Before, this was only so with fewer colors, or after resizing. Of 31 GIF recordings,
  6 get smaller, up to 79 %, and all of them together 16 %. None of 108 animations
  gets larger. GIF files take less time, also with fewer colors.
- A drawing or screenshot as WebP loses nothing any more if that takes about as
  few bytes, at each quality and with any number of colors. Before, that needed
  at most 64 colors and quality 90, also if it took many more bytes.
- Lossy animations store a frame without losses if it's smaller like that, which
  is often so for drawings and texts, and they repaint less around a change. This
  is for WebP and PNG sources, and from the quality 90 on for GIF files. With this
  and the changes above, recordings of screens need 39 % fewer bytes than in 0.3.0
  at the same quality by SSIMULACRA2, in the median of 30 at a width of 360 pixels.
  Animated WebP files need 15 % fewer, PNG files 5 %, and emoji 3 %. At quality 90,
  GIF recordings are 20 % smaller. They take 8 % longer in the median of 44, and
  5 % longer in the sum.
- Lossy WebP animations are smaller with the same quality. Frames with many details
  no longer share the probabilities of their coefficients with other frames. Of 64
  recordings of screens, the files at a width of 360 pixels and quality 80 are 2.2 % smaller
  in the sum, and up to 8.6 %. This takes 0.2 ms longer in the mean, and 0.5 ms at
  quality 90.
- Colors that nobody sees, below transparent pixels, no longer change what an
  animation becomes. Before, they could make its file larger, or make it flicker.
- In lossy animations, the rectangle of a frame now gets larger where its edges
  would cut colors, but only as far as needed. Before, such a frame stored the
  whole picture.
- Animations made from lossy WebP files that keep their size need fewer bytes. Each
  lossy frame now begins between the squares of 4 × 4 pixels of the source, so the
  edges of these squares don't take space like details. This was measured with 18
  animated emoji of Noto: at the same quality by SSIMULACRA2, they need 10 % fewer
  bytes at quality 90 and 4 % at quality 80, in the median. Other WebP animations
  hardly change.

### Faster

- `convert(request.body)` takes 1.4 to 2.3 ms less CPU time in a Worker for each
  MB of a large file, measured on three kinds of AMD servers: 18 instead of 27 ms
  for a photo of 5.4 MB, and 8.0 instead of 9.4 ms for one of 0.9 MB (EPYC 9V74).
  Streams arrived in pieces of 4 KB before. The body now takes as long as
  `arrayBuffer()`, or up to 0.2 ms longer, and 3 to 8% less for files of 2 MB and
  more. 512 KB of memory stay for the next stream, without the bytes of this one.
- `optimize` no longer converts a picture while its stream still arrives. For
  slow uploads, that took up to 16 ms more CPU time. Now their results come up to
  12 ms later after the last byte. The results are the same.
- Animated WebP and PNG files only resize the columns that a frame changes, and
  not only the rows.
- Lossless WebP animations take less time, with slightly larger files. Recordings of
  screens take 32 % less time at a width of 360 pixels, and 14 % less at 1000, in the sum
  of 50 and 38 of them (AMD EPYC). Their files are 4.3 % and 1.6 % larger. Of 2,744
  animations made for it, none gets more than 3.6 % larger.
- PNG files with many colors take less time, because up to four of their rows are
  restored together: photos 3 to 8 %, and some screenshots up to 18 %.
- JPEG photos take 2 to 3 % less time on AMD servers, and some with many details
  10 to 15 %. Two of 180 public photos take 2 % longer. The results are the same.
- Photos as lossy WebP files take 4 to 6 % less time on AMD servers, with the
  same results. Reading them needs 52 more bytes for each pixel of width.
- Animated GIF files take about 4 % less time as lossy WebP files, and those that
  become exactly half as wide 7 to 10 %.
- Screenshots as PNG and lossless WebP: reducing them takes less time, with the
  same results. Most of their rows repeat the one above, at least in large parts.
- Conversions that start together in a Worker share one instance of each module.
  When none was ready, each made its own: with 12 small pictures, 38 MB of memory
  were reserved, now 3 MB, and they take 2 to 3 ms less in all. With 12 results as
  AVIF files, it was another 100 MB, now 8 MB. This also happened after each
  picture that needed more than 32 MiB. Without `warmUp()`, the first conversion
  takes 0.2 to 0.4 ms less, too. A Worker with `kotsubu/lite` has 19 KB less to
  load, of 517 KB with gzip. After `warmUp()`, the first request that
  uses `URL` takes about 0.1 ms less.
- The first conversion after `warmUp()` takes 0.5 to 1 ms less for photos and for
  screenshots in WebP files, and more than 1 ms less for a photo that becomes a
  PNG file. Screenshots in PNG files take up to 0.2 ms longer, and drawings 0.2 to
  0.3 ms. The start of a Worker takes less time, too. `warmUp()` also leaves
  little garbage, so none of the first requests has to wait until V8 collects it.
- The first recording after `warmUp()` takes about a fifth less time as a GIF file,
  3 to 6 ms for most: V8 has optimized the code for them by then. For that, a
  Worker needs 4 to 8 ms more to start.
- Animations and very large pictures that need more than 16 MiB take 6 to 10 ms
  less, except for the first one. Kotsubu now keeps up to 32 MiB for the next
  picture. A small picture after them takes up to 2 ms less.

### Fixed

- JPEG files with a quality below 90 could have wrong colors at the right edge if the last
  two columns of pixels have very different ones. This was so for even widths that aren't
  multiples of 16, and mostly at low qualities.
- SVG gradients whose stops are extremely close, such as 0 and 1e-37, could have a
  wrong color or no color at all at the first of them. They have a sharp edge now.
- SVG text with a `textLength` was too long if `dx` or `dy` moved letters inside of it.
- TIFF files with inks or L\*a\*b\* colors that are multiplied by their opacity had wrong
  colors: black with half opacity was nearly white. Those of a palette were up to a few
  levels off.
- Gray and RGB TIFF files with 16 bits or floating point whose colors are multiplied by
  their opacity lost bits before the division: colors were up to 2 levels off at half
  opacity, and more where less is left. They keep at least 16 bits now.
- TIFF files with the old kind of JPEG data (compression 6) could be distorted if
  their tiles are wider than the picture. Several columns of tiles were refused.
  They convert now.
- JPEG files with a color profile between their scans and another one behind the last of
  them kept the second one. The first one counts.
- `optimize` could keep a GIF animation although its WebP file is smaller, if one of its
  last frames has transparent pixels where a frame before it was cleared. It gave up too
  early. The size of the original no longer stops a conversion, only the limits do. If the
  original is smaller, it takes as long as `convert` now: hardly longer at the default
  quality, and up to twice as long at 100, or more for a few files.
- The background of an animated WebP result is always transparent. Browsers ignore this
  color, but the first frame can be smaller than the canvas, and another viewer could
  show the background color of the source around it.

## 0.3.0

Kotsubu now reads and writes everything but AVIF and HEIC with its own code,
which was made for Workers. This is the median CPU time for a WebP picture with
a width of 360 pixels, measured with 643 public pictures on one core of a server
(AMD EPYC 7763):

| Source | 0.2.0 | 0.3.0 |
| --- | --- | --- |
| Photos as JPEG, about 0.8 megapixels | 4.9 ms | 3.6 ms |
| Large photos as JPEG, up to 14 megapixels | 12 ms | 7.4 ms |
| Photos as WebP | 15 ms | 7.4 ms |
| Screenshots as PNG | 2.3 ms | 1.7 ms |
| Screenshots as WebP | 5.0 ms | 3.0 ms |
| Drawings as SVG | 3.1 ms | 1.4 ms |
| Animations as GIF | 13 ms | 5.8 ms |

[A new page](docs/limits.md) tells which pictures fit into the 10 ms of Workers
Free, and what to do with the others.

### Faster

- Large JPEG files are read at up to four places at once. A large reduction leaves
  out what it doesn't need.
- WebP files, both lossy and lossless, have new readers and writers. A smaller
  lossy file is made from the decoded brightness and colors, without a detour to
  RGB.
- Animations only draw, resize and encode what changes from frame to frame. Their
  files are smaller, too.
- PNG and TIFF files, large drawings, and results as JPEG and PNG.
- `warmUp()` also prepares the readers for WebP, for large files, and for small
  icons with few colors.
- A Worker needs 3.3 MiB for the package instead of 6.9, and 1.1 MiB instead of
  1.9 for `kotsubu/lite`.

### Added

- JPEG files with arithmetic coding, 12 bits for each sample or lossless Huffman
  codes convert up to 52,428,800 pixels, like all others. This was only certain
  up to two megapixels.
- These valid files were refused, or shown in another way than by browsers:
  - JPEG with extra bytes in front of a marker, with unusual versions or tables,
    or with a new quantization table between two scans.
  - PNG with an unusual color profile, `gAMA` next to `sRGB`, or EXIF data
    behind the end, and animated PNG with a single frame of more than two
    megapixels.
  - GIF with empty images, with a transparent hole where an image is removed, or
    with unknown bytes behind the last image.
  - WebP with metadata in front of the header.
  - BMP with a short color table, or with high bits in its masks.
  - TIFF with floating-point numbers of 16 bits.
  - TIFF whose colors belong to two rows, with differences of samples of 1, 2 or
    4 bits, with more than 4,096 fields, with unused samples in front of the
    opacity, or with unusual YCbCr coefficients in JPEG data.
  - AVIF whose transparency has another size than its colors.

### Fixed

- Animations whose first picture has very many details could end with
  `CODEC_ERROR`.
- A conversion that needs the way with less memory could fail if another one
  ended at the same time.
- `metadata()` gives the size of SVG files that are too large to draw.
- An optimized SVG has no animations any more, as documented.
- SVG files looked wrong in rare cases: with a `viewBox` without a size, very
  small arcs, `:root`, a link to a gradient without colors, sizes such as
  `medium`, CSS words and units in capital letters, or escaped brackets in a
  selector. Files with hidden text in other alphabets were refused.
- Colors were wrong in these results: small ones of JPEG and WebP files with odd
  sizes, where one color sample could be missing; PNG files with 16 bits and
  `gAMA`, or with `gAMA` and a color profile over 256 KiB; and next to
  transparent pixels, where the colors of invisible pixels came through as thin
  lines.
- Some HEIC files had wrong colors: those with 4:4:4 and very low quality, 4:2:2
  that are turned, gray or RGB samples in video range, and colors that are
  multiplied by their transparency.
- AVIF animations that say how they have to be turned or mirrored were shown as
  they are stored.
- SVG and TIFF files that were made for this could keep a CPU busy for minutes.
  They are refused now, some of them after a few seconds.
- AVIF animations contained the time of the conversion. Now the same input
  always gives the same file.
- The package has all files that are needed to [build the HEIC module
  again](docs/relink.md). Some were missing.

### Changed

- Damaged files can give a picture that looks wrong where they gave an error
  before. For example, the checksums in PNG files aren't checked. Nothing of
  another picture is ever in a result.
- Lossless WebP files with thousands of groups of prefix codes can be refused.
  No encoder that we know writes them. See [the
  limits](docs/api.md#resource-bounds).
- Pixels differ slightly from 0.2.0. Every kind of result now follows [a
  definition of what is right](docs/correctness.md#a-correct-result).
- [More is proven](docs/correctness.md), above all that no file can make the
  common module read or write outside of its data, or run forever.
- resvg, libwebp, libjpeg-turbo, libpng, libtiff and zlib-ng are no longer part
  of the package. The tests still compare with them.

## 0.2.0

Conversions take less CPU time, so more of them fit into the 10 ms of Workers
Free. In the [benchmark](bench/README.md) at Q90, a conversion takes 2.8 ms on
average instead of 6.4 ms. All 384 requests finish within 10 ms instead of
317. The files are 2% larger in total, with a slightly higher SSIM.

### Added

- `warmUp()` compiles the codecs while a Worker starts. Without it, the first
  requests of each isolate have to. See [the API guide](docs/api.md#warmup).
- JPEG files can have 52,428,800 pixels instead of 12,582,912. This includes
  photos from phones with 50 megapixels.
- Every valid file of a supported kind converts, up to the [documented
  sizes](docs/api.md#resource-bounds). Computer-checked proofs show that the
  memory is enough and that the SIMD code computes what the formats
  prescribe. [Read what is proven and what is tested](docs/correctness.md).
- A conversion that runs out of memory starts again in a way that needs less.
  Many files failed near the limits before, such as detailed pictures at Q100.

### Faster

- JPEG has its own decoder. It only keeps what the requested size needs, and
  skips the scans of a progressive file that add nothing to it. Lossy WebP is
  made from the decoded brightness and colors without a detour to RGB.
- Animations: only the changed part of a frame is resized and encoded. This
  now includes APNG, animated WebP and AVIF sequences.
- PNG, GIF, resizing and both kinds of WebP have new code for Wasm SIMD.
- SVG icons with rotated or translucent shapes use the fast path. The general
  reader draws about twice as fast.

### Fixed

- Cloudflare can stop a request at its CPU limit in the middle of a
  conversion. Later requests in the same isolate could then fail with
  `DECODE_FAILED` or `CODEC_ERROR`, or never finish. They get a new instance
  of the codec now.
- A stream whose client had disconnected kept the memory of the codec, and no
  other stream could be decoded while it arrived.
- GIFs with a screen of 640 × 480, 800 × 600 or more than 2048 pixels are
  accepted if their first frame is smaller.
- These files were refused:
  - GIF with 65,535 repetitions.
  - APNG with more than 65,535 plays, without delays or with very long ones.
  - Animated WebP without delays or with the longest ones, to PNG or AVIF.
  - Animated WebP with a single frame, to JPEG.
  - WebP with 8 or more bytes behind the picture.
  - PNG with more picture data than its size needs.
  - PNG pixels with an index behind the end of the palette, in most cases.
    They are black, as in libpng.
  - JPEG with a damaged color profile, or one with an odd number of bytes.
    A damaged one is ignored.
  - SVG that declares entities or has a prefix for its namespace.
- TIFF files whose fourth number is not the transparency had wrong pixels.
- Unsupported TIFF files raise `UNSUPPORTED_FORMAT` instead of
  `DECODE_FAILED`.

### Changed

- `optimize` returns the original if a picture is too large to convert.
  This was an error.
- `metadata` also works if a result with the same bounds would be too large.
- Pixels differ slightly from 0.1.0. Resized values are rounded correctly
  now. JPEG files are reduced by leaving out high frequencies, which is
  sharper.
- Damage in the parts of a JPEG that a smaller size does not need goes
  unnoticed. So does a wrong Adler-32 checksum in a PNG.
- libnsgif and libdeflate are no longer part of the package.

## 0.1.0

First public release for Cloudflare Workers and Node.js.

- Fit an image inside a bounding box, preserve animation and encode WebP at Q90 by default.
- Choose a fixed output with `convert` or compare actual byte lengths with `optimize`.
- Read source dimensions and frame counts with `metadata`.
- Import `kotsubu/lite` for common raster formats or `kotsubu` for the additional readers and AVIF encoder.
- Use typed ES modules with byte arrays, ArrayBuffers or readable byte streams.
- Reproduce the Q90, Q95 and Q100 comparisons on public photographs and generated inputs.

See the [API limits](docs/api.md#resource-bounds) and [benchmark methodology](bench/README.md).
