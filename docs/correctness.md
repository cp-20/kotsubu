# What is proven, and what is tested

[API](api.md) · [The proofs in detail](proofs.md) · [Every SIMD function](simd.md)

Kotsubu reads and writes most formats with its own code, in C and WebAssembly.
This page tells what you can expect from it, and what that is based on.

- **A valid image** should give a right picture with `convert`, for all [supported
  conversions](api.md#formats) within the [guaranteed
  limits](api.md#resource-bounds). Larger images may work. No proof covers a whole
  conversion. Proofs cover many of its steps, and tests compare whole conversions
  with [a definition of right results](#a-correct-result).
- **A damaged image** gives an error, or a picture that can be wrong. Our C code
  stays within its memory, and its loops end. That is
  [proven](#memory-safety), if we can trust the things below. A file can still
  take longer than a Worker allows.
- **AVIF and HEIC** are different. Libraries of other projects read both and write
  AVIF. For them, there are only tests.

| Question | Proven | Only tested |
| --- | --- | --- |
| [Is the picture right?](#right-pixels) | Many steps of our readers for GIF, BMP, PNG, JPEG and WebP. The arithmetic of 515 of the 836 functions with SIMD, for a few sizes and settings | Whole conversions, and nearly everything about TIFF and SVG files |
| [Can a file overrun memory, or loop forever?](#memory-safety) | The C code stays within its memory, and each loop ends | The compiled module, and that no earlier picture shows up |
| [Is the memory enough?](#memory) | The planned blocks fit into 64 MiB within the guaranteed limits, if a JPEG result isn't larger than we assume | That conversions need no more than planned |
| [How long can it take?](#time) | Each loop ends | How often loops run in test files. No CPU time is guaranteed |
| [Are our files right?](#files-that-we-write) | In PNG and lossless WebP files, most codes are put together without changing each other | The structure of JPEG, PNG and WebP files, and whether results show their source |

**We trust these things without a proof:**

- The provers Lean, CBMC and z3, and our own tools around them. The tools have to
  find mistakes that we put into the code.
- The compiler, the C library, and V8, which runs the module.
- Our definitions of the formats. We wrote them after the specifications. Tests
  compare them with other programs.
- Our models of the C library and of the SIMD instructions, which the proofs of
  the C code use.
- What JavaScript does with the C code, and [a few small functions](#memory-safety).
- The links between proofs. In some places, [only people can
  see](proofs.md#what-only-people-can-check) that two speak of the same thing.

If you only want to know whether to use the package, you can stop here.

## A correct result

[A contract](../native/proofs/Spec/Contract.lean) in Lean says when
`convert()`, `optimize()` and `metadata()` keep their promise: a result has to be
right for the image and the options, and an error needs a reason. It is about
calls with the whole file in memory. It leaves out `optimize()` for SVG files.

For JPEG, PNG, GIF, BMP and WebP, the contract uses [definitions of the
formats](../native/proofs/Spec/). They are programs that read a file bit by bit,
without regard to speed. For TIFF, AVIF, HEIC and SVG files, it takes the word of
another program for what is in the file.

A right result of `convert()` has the requested format, the right size, all frames of the
source with their times in whole milliseconds, and the color profile if [the API
says so](api.md#formats). For its pixels, [these
rules](../native/proofs/Spec/Results.lean) count:

- **Smaller pictures** are weighted means of the source. The rules say which
  weights are right, and limit the rounding error. With `effort: "fast"`, most
  pictures get a shorter filter than these rules say, and some JPEG photos are
  made from 6 × 6 samples of each block instead of 8 × 8. Tests compare both with
  formulas.
- **PNG, and WebP at Q100 or with `lossless: true`,** have exactly these pixels. The color
  of a fully transparent pixel doesn't count.
- **JPEG, and all other WebP files,** can differ from these pixels. That includes
  [lossless ones with fewer colors](api.md#formats). [A
  definition](../native/proofs/Spec/Loss.lean) limits the average error and the lost
  detail in each block of 8 × 8 values, and the error of the whole picture. At Q80,
  the average may be off by 3 of 255 levels, and at Q90 by 2. **A single pixel can be
  off by much more, and thin colored stripes can become a single color.** The
  definition doesn't ask how a file was made. This is version 3.1, from December 2026.
  We test our files with it, and have no proof that all of them keep it. The test below
  judged 807 results on December 29, 2026, and refused two: WebP files made from small random
  JPEG photos. It gave the same counts with `effort: "small"`.
- **Public pictures:** on the same day, we judged 6,608 files that commit eb23ae72c made from
  885 public pictures: WebP and JPEG, up to 360 and 1000 pixels wide, at Q80 and Q90. One was
  refused, a WebP photo at Q90 that lost 2 % more detail than allowed in one block. 944 of these
  files come from SVG files. We compared them with our own drawing, so for them, this only checks
  what the compression loses.
- **If the source is a JPEG or lossy WebP file,** it stores brightness and colors in planes,
  and not pixels. An opaque still picture may follow [these
  planes](../native/proofs/Spec/LossPlanes.lean) instead of the pixels, also if the picture
  keeps its size. Next to strong colors, the two are different.
  With `colors: "fine"`, photos in which many colors are too strong for a pixel follow their pixels.
  If a conversion runs out of memory, Kotsubu tries again in a way that needs less of it. Then the
  colors of a WebP file made from a JPEG photo can differ by more than the limits.
- **With `effort: "balanced"` or `"small"`,** a file should keep the limits of its own
  quality. **`"fast"` promises no limits for lossy files.** All public photos,
  large photos and screenshots that we checked kept the limits of quality 70 (from
  quality 70 on). Small patterns with strong colors in a JPEG file can lose much more.
- **`colors: "simple"` for JPEG from quality 90 on** keeps the limits of quality 66.
  Public pictures even kept those of their own quality. We counted this, and haven't
  proven it.
- **Each screen of an animated WebP file that doesn't have to be lossless** has to be
  right like a still picture. One screen can show parts of lossy and of lossless frames. In
  the lossy parts, 2 × 2 pixels share one color. In the others, each pixel has its own. So
  the definition compares a pixel with both colors that the new picture gives for it, and the
  nearer one counts. **On fine stripes of different colors, you can therefore sometimes see
  a rectangle that a later frame painted again.** We checked all 19,286 screens of 248 files
  made from 71 public animations, up to 360 and 1000 pixels wide, at Q80 and Q90. All are
  right. At Q95, we checked up to 12 screens of each of 50 public recordings with a width of 360
  pixels. Two recordings are beyond the limits there, by 10 %.
- **How a file is cut into frames doesn't matter,** only what one sees. So a frame can leave
  out a change, if the screen stays close enough to the new picture. It's always the new
  picture that counts, so many small changes can't add up. [Small rests of the last
  screen can stay](proofs.md#what-a-lossy-animation-leaves-out).

Lean proves a fact about this contract, which shows that it means something. If a
valid image and a supported conversion pass the size checks of the contract, only a
right result keeps it, and no error does
([`always`](../native/proofs/Spec/Contract.lean)). [Some conversions within the
documented limits don't pass them](proofs.md#where-an-error-keeps-the-contract). This
is about the contract, and not about our code. [Examples](../native/proofs/Spec/Examples.lean) show
wrong results that the rules refuse.

The rules also run as a program. [A test](../native/test/readers/judge.mjs)
converts random pictures with random options, and the rules judge each result.
They also have to refuse results that belong to another picture or to other
options.

## Right pixels

### Reading files

This table names steps of our readers, and links to what Lean says about them. Some of
these proofs take the result of another step for granted, and [some links between
them](proofs.md#how-they-fit-together) are only tested. So together, they are no proof
of a whole reader.

The proofs are about files that the definition of the format can read, and say nothing
about damaged ones. That the reader accepts each of these files is proven for BMP and
[PNG](proofs.md#png), within their limits, and for GIF, except for [one
step](proofs.md#gif). For all other formats, it is tested.

| Format | Proven | Only tested |
| --- | --- | --- |
| GIF | The size, the number of frames and plays, the time of each frame ([`fromFile`](../native/proofs/Spec/GifPlacesProof.lean)) and each of its pixels ([`toScreen`](../native/proofs/Spec/GifPlacesProof.lean)) | |
| BMP | The size and each pixel ([`complete`](../native/proofs/Spec/BmpSameRows.lean)) | |
| PNG, one picture | The size, the orientation, and each pixel ([`statement`](../native/proofs/Spec/PngRunsProof.lean)), if the table for a gamma is right. Each color is the nearest of 256 levels to what the definition gives. This is about [every order of steps](proofs.md#png) that the reader can take | The table for a gamma. Only people can see that Lean and the proofs of the code mean the same steps |
| PNG, animations | The number of frames and the place of each one ([`counted`](../native/proofs/Spec/ApngCounted.lean)) | How the frames come together |
| Deflate data in PNG and TIFF files | The bytes of one stream, below 2 GiB, if the caller keeps [two rules](proofs.md#deflate-data) about the data and the bytes before ([`statement`](../native/proofs/Spec/DeflatePlaces.lean)). The PNG reader does | That the TIFF reader does, too |
| JPEG, baseline | Each code ([`codes`](../native/proofs/Spec/JpegPlaces.lean)). If a block starts at the right bit, with the right tables and the right mean before it, then it ends at the right bit, and its waves have the right values ([`squares`](../native/proofs/Spec/JpegPlaces.lean)). Each wave gets to its place ([`places_right`](../native/proofs/Spec/JpegWaves.lean)), and the mean of a block is added to the last one of its component. The bytes of a scan ([`says_right`](../native/proofs/Spec/JpegScanSame.lean)). Large scans are read at four places at once. The tables for that say the same as the codes, and a loop that starts at the right bit with the right tables stays at the same bit and wave as the definition | That each restart marker sets the means back to 0, the choice of the tables, and the order of the blocks. For the four places at once, also that each part of a scan gets its tables, and that each value gets to its place |
| JPEG, all others | | Everything, such as progressive files |
| Lossy WebP, one picture | The header and the modes ([`headers_and_modes`](../native/proofs/Spec/Vp8HeadersAndModes.lean)), the numbers behind them ([`levelRows_right`](../native/proofs/Spec/Vp8LevelRows.lean)), and the samples of brightness and color, if a [list of conditions](proofs.md#lossy-webp) is true ([`rows_right`](../native/proofs/Spec/Vp8DrawnFrom.lean)). Each condition has a proof about our code | Whole pictures. Only people can see that Lean and the proofs of the code mean the same by these [conditions](proofs.md#lossy-webp) |
| Lossless WebP | The lengths of all codes ([`follows`](../native/proofs/Spec/Vp8lSame.lean)), and the tables that are made of them. Each code is read with the tables of the right tile, and each look-up finds the codewords that the file has there. A copy of earlier pixels has the colors that its distance leads to. All pixels of the small pictures that say how to read the large one ([`told_picture`](../native/proofs/Spec/Vp8lReads.lean)), and of large ones where only green changes and there is no color cache. That a picture is opaque, if its codes and the color cache can't give any other pixel ([`readImageStream_opaque`](../native/proofs/Spec/Vp8lOpaque.lean)) | That the other loops for large pictures write what these codewords say, each pixel to its place |
| WebP, everything around the pictures | For an animation, the size of the canvas, the number of frames, and the place of each one ([`counted`](../native/proofs/Spec/WebpCounted.lean)) | Alpha, times, and how the frames of an animation come together |
| TIFF and SVG | | Everything, except for some functions with SIMD |

### Arithmetic

Functions with SIMD work on up to 16 samples at once. They use approximations,
and another order of steps than the specification. For 515 of these 836
functions, [a proof](../native/test/prove.mjs) executes the compiled code with
unknown samples. It shows that each result equals [a plain
formula](../native/test/formulas.mjs), or is as close to it as the formula says.
That is true for all samples that the formula allows, but only for the few sizes
and settings that each proof looks at. Whether a formula is the one of the format has
to be checked by reading. For many formulas of WebP and for the filters of PNG,
[z3 compares them with our definitions](../native/test/definitions.mjs), too.

[A list](simd.md) says for each function whether it is proven, or which test
checks it. [Another table](proofs.md#arithmetic) says how large the rounding
errors can be.

A few SIMD instructions give different results on different processors, for some
operands. The code avoids these, and [a check](../native/test/relaxed.mjs) looks
through the finished module for other such instructions. So we expect the same
file on each computer. That isn't proven.

## Memory safety

The model checker [CBMC](https://github.com/diffblue/cbmc) looks at the C code of
the common module. That is the one for all formats but AVIF and HEIC. Whatever a
file contains, it proves that

- each read and write stays within its data, and only living memory is used,
- no signed integer overflows, and nothing is divided by zero,
- each loop ends.

Most functions have a `PROMISE` in the source. It says which arguments the
function accepts, what it changes, and what is true afterwards. CBMC checks one
function at a time, and its callers have to keep the conditions. At the end of
this chain, JavaScript has to keep the four rules at the start of
[core.mjs](../src/engine/core.mjs).

These things are not covered:

- **The compiled module.** The proofs are about the C code. A few loops are in
  assembly, and [another proof](../native/test/twins.mjs) shows that they do the
  same as the C code next to them.
- **A few small functions** whose promise is only trusted.
  [unproven.txt](../native/proofs/memory/unproven.txt) has their names, and those
  of all functions without a proof. CI fails if this list isn't complete.
- **AVIF and HEIC.** Their libraries work in modules of their own, and can't write
  into the memory of the common one.

Tests also run the whole common module with sanitizers, which stop at wrong
accesses, on valid and damaged files. [One
test](../test/leftovers.test.mjs) checks that damaged files give the same bytes,
whatever was converted before.

## Memory

The common module can have 64 MiB. This holds the data of the program, its stack,
and every block that the code requests, with a copy of the file and the result. If
a block that it needs doesn't fit, the conversion ends with `LIMIT_EXCEEDED`.

For images up to the first column of [this table](api.md#resource-bounds), there is
a plan of all blocks that a conversion needs. This is proven:

1. In a [model of malloc](../native/proofs/Allocator.lean), the heap never gets
   larger than the largest sum of all blocks that count at the same time, and 128
   bytes ([`allocation`](../native/proofs/Allocation.lean)). A block counts with 40
   more bytes, until it and all newer ones are free.
2. Each plan fits into 64 MiB, as long as the file, the picture and the result stay
   within their limits ([`memories`](../native/proofs/Memory.lean)).
3. The size of a result fits into the requested box, and keeps its proportions up to
   one pixel. It's never larger than the source, if that has pixels and isn't an SVG
   file ([`sizes`](../native/proofs/Sizes.lean)). The calculations of these sizes don't
   overflow ([`exact`](../native/proofs/Exact.lean)).

The first two are about models. Tests check that the code follows them: [one
test](../test/memory.test.mjs) makes the same random calls to the real malloc and to
the model, and converts large pictures with only as much memory as the plan
says. [Another one](../native/test/memory.mjs) compares each request of random
conversions with the plan for its stage: reading or writing. Many requests also
name [their entry of the plan](../native/planned.h). For those, a proof shows that no
file can make them larger than the entry allows.

The file of an animation can have 12 MiB. It is proven when this is always enough, if
each frame counts as a whole picture ([`Movies`](../native/proofs/Claims.lean)). The
[limits for the work](api.md#limits-for-results) can count less for a frame. So an
animation within them can still have a file that is too large.

A conversion first takes the fastest way, which can need more than the plan. If
that fails, Kotsubu starts again in a new instance, in the way that the plan is
for. A WebP file can then be lossless, and larger than usual.

These things are not covered:

- **JPEG results above 38,000,000 bytes.** The plans have no room for them, and
  nobody has proven that there are none. The largest that we made has about half
  of that. A larger one would end with `LIMIT_EXCEEDED`.
- **SVG files.** A drawing can need any amount, because each layer and each filter
  has its own pixels.
- **AVIF and HEIC.** Their modules can have 64 and 48 MiB. Their limits come from
  measurements.
- **The memory and the CPU time of a whole Worker,** which Cloudflare limits.

## Time

It is proven that each loop ends. No CPU time is guaranteed, and it isn't proven that
the work grows in proportion to the size. [A test](../native/test/passes.mjs) checks that for
random files of all kinds, and for about 30 kinds of files that were made to be
slow: it counts the rounds of each loop, and compares them with [a
table](../native/test/passes.txt) of limits. They grow with the bytes of the file,
the pixels of the source and the result, and the number of frames.

These are the slowest files that we found for each format. Others can be slower. The times
are CPU time on one core of an AMD EPYC 9V74, for reading a file and making its picture
smaller. A Worker can take longer.

| Source | Usual, for each pixel | Slowest, for each pixel | Slowest, for each byte | Slowest file |
| --- | --- | --- | --- | --- |
| JPEG | 4 ns, progressive 5 ns | 125 ns, arithmetic coding | 980 ns, arithmetic coding | 1.5 s, with 52 megapixels in 883 scans |
| PNG | 1 ns, photos 7 ns | 20 ns | 91 ns | 0.75 s |
| GIF | 0.4 ns | 10 ns | 13 ns | 0.11 s |
| Lossy WebP | 6 ns | 52 ns | 20 ns | 0.16 s |
| Lossless WebP | 2 ns | 30 ns | 240 ns | 1.9 s, with 1000 frames |
| TIFF | 1 ns, photos 3 ns | 35 ns | 230 ns | 0.11 s |
| BMP | 0.7 ns | 3 ns | 1.6 ns | 0.012 s |

- **For each pixel:** the slowest file with at most 6 bytes for each pixel. In animations, each
  frame counts with all pixels of the canvas, also those that stay the same.
- **For each byte:** the slowest file with at least one byte for 10 pixels. A file with fewer
  bytes can take much longer for each of them.
- **Usual:** the median of 14 to 37 public pictures.
- **How we measured:** on December 29, 2026, with commit 740dc5b1a, after a few conversions to
  warm up. The times are medians of six machines. One of them took 20 % longer than the others,
  and an EPYC 7763 up to 1.4 times as long. Most results were PNG files with a width of 16 pixels.
  JPEG files can skip work for small results, so we read most of them in full size, without writing
  a file.

Writing usual pictures at quality 80 takes 5 to 19 ns for each pixel as WebP, 7 to 24 ns as PNG and
3 to 6 ns as JPEG. Small pictures get a more thorough search. With 1,000 to 20,000 pixels, that took
up to 220 ns for each pixel as WebP and 360 ns as PNG, but at most 2 ms for a whole picture. The
slowest animations took 0.4 to 0.5 s. They have 32 frames of 720 × 720 pixels, or 64 of 512 × 512,
with noise.

An SVG file can ask for a lot of work with few bytes. So everything that draws has [a
price](../native/svg/work.h), and a file is refused when the sum gets too high. The
slowest that we made took 12 s until then, on a busy server.

## Files that we write

A writer chooses codes for the pixels, and puts their bits together. This is
proven:

- In a model of the writers, all codes that they add keep their bits and their order,
  whenever bytes move to the file, if no code has a bit above its length
  ([`Buffer.groups_bits`](../native/proofs/Spec/WriterBatch.lean)).
- The writers for PNG and lossless WebP only add codes without such bits, and there
  is always room for them. This doesn't cover the pixels of lossless WebP pictures
  with many colors.
- The fast ways to write several codes at once in a PNG file give the same bits as
  one code after the other.
- They have the right code for each value. For each block of a PNG file, the writer has a
  list of literals and matches, and adds all of them in their order.
- These lists stand for exactly the data, byte for byte: each literal is the byte at its
  place, and each match is a copy of bytes before it. This is before a list can be divided
  into several blocks, which is only tested.

How much of a lossless WebP file is proven depends on the ways of writing that it has. We
counted this for the public pictures of the benchmarks at the default quality:

| Files with lossless pictures | At most 360 px | At most 1000 px |
| --- | --- | --- |
| All of them | 233 | 233 |
| All lossless pictures in them are proven to the end, from the pixels to the bytes | 27 (12 %) | 22 (9 %) |
| All are at least proven from the list of indices and copies to the bytes | 97 (42 %) | 73 (31 %) |

The files in the second line are all animations. **Only one of them at 360 pixels, and two at
1000, have nothing but lossless frames.** The others also have lossy ones, and how those are
written is only tested. Of the still pictures here, none is
proven to the end: there is a proof only for a way that none of them needed. For the files
in the last line, a reader gets back the indices and copies that the writer had in its list,
with the right colors, and each pixel has the index of its color. But that the list stands
for these indices is only tested. For all others, tests are everything. Even "to the end"
has steps that [only people have checked](proofs.md#what-only-people-can-check), for example
that the data stays the same while it moves in memory.
[More about these proofs](proofs.md#writers)

This is only tested:

- JPEG and lossy WebP files, except for some steps and the arithmetic of their
  functions with SIMD.
- That all other matches stand for the right bytes, and that this list is the whole
  picture.
- That the other writers leave out no code and have the right one for each value.
- That a file has all the right parts in front of its pixels and behind them.

For that, [a test](../native/test/readers/results.mjs) converts random pictures, and
checks the structure of the JPEG, PNG and WebP files by [strict
rules](../native/proofs/Spec/Strict.lean). For example, the data of a lossless WebP
picture has to end in the byte with its last pixel. Another test compares results with
their sources, by [the rules above](#a-correct-result).

## Tests

| Command | What it checks |
| --- | --- |
| `npm test` | The package: its API, unusual valid files, files of the largest sizes, and memory |
| `npm run test:formats` | Random files of all formats, against ffmpeg, libvips and the definitions. Most comparisons are exact. Some allow a small difference, and a few files are left out because other programs disagree about them |
| `npm run test:native` | The C code, against other libraries and exact models, with sanitizers. The proofs with z3 and CBMC, and those about sizes and memory |
| `lake build`, in `native/proofs` | All proofs in Lean |
| `npm run test:planted` | Whether the proofs refuse more than 200 mistakes that we put into the code |

On the main branch and before a release, CI runs all of them, and repeats every
proof. For pull requests, it takes over the results of proofs where nothing has
changed, and leaves out the last command.
