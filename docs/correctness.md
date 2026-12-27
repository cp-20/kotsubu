# What is proven, and what is tested

[API](api.md) · [Contributing](../CONTRIBUTING.md)

Every valid image of a supported kind should convert to a correct picture, up
to the [documented sizes](api.md#resource-bounds), and no file should be able to
harm the program that reads it. There are too many possible images to show that
with tests alone. So a computer checks proofs of the parts where a rare input
could cause trouble, and tests cover the rest.

| Question | Answer |
| --- | --- |
| What is a correct result? | [Defined precisely](#a-correct-result), for lossy formats too. Tests judge results of the package by this definition. Nobody has proven for the code as a whole that it always fulfils it |
| Can a file make the code read or write outside of its data, or run forever? | [Proven to be impossible](#memory-safety) for the whole common module, from the functions that JavaScript calls on, as far as the compiler and a few models are right. Tested for AVIF and HEIC |
| Do all steps accept the sizes that they get, without an overflow? | [Proven for all sizes](#sizes) |
| Is there enough memory for each accepted size? | [Proven for the common module](#memory), with two assumptions that are tested |
| Does the SIMD code compute what the formats prescribe? | For about 70% of its functions, [proven for all samples](#arithmetic) in selected sizes, on the compiled code. Tested for the rest. [A list](simd.md) has every function |
| Does a reader understand a file in the right way? | [Proven for GIF](#gif-files), from the bytes of the file to the size, the times and the pixels of each frame, and for [lossy WebP](#lossy-webp-files), from the bytes of a frame to its finished rows of samples, with [some links that are trusted](#lossy-webp-files). [Proven for deflate data](#deflate-data), from the bits to the bytes. [Proven for the rows of PNG](#rows), from the decompressed bytes to each pixel, for [BMP](#rows), from the file to each pixel, and for [the blocks of baseline JPEG files](#blocks), from the bits to the coefficients. Tested for everything else |
| Do the codes in a file that we write stay as they are when they are put together? | [Proven for PNG](#files-that-we-write), and in part for WebP and JPEG |
| Does everything else work, such as the parsers and the entropy coders? | [Tested](#tests) against other programs, also with damaged files |

`npm run test:native` checks the proofs and compares the C code with other
decoders. `npm test` and `npm run test:formats` test the whole package.

A computer can check a proof, but not whether it proves the right thing. What
people have to read for that is in these files, and the proofs themselves are in
others:

| File | What it has |
| --- | --- |
| [Contract.lean](../native/proofs/Spec/Contract.lean), [Results.lean](../native/proofs/Spec/Results.lean) | What the package promises, and all claims for a right result |
| [Spec/](../native/proofs/Spec/) | What is in a file of each format, after its specification |
| [contracts.h](../native/contracts.h) | The words for promises about memory, which stand next to the functions |
| [Rules.lean](../native/proofs/Rules.lean), [Claims.lean](../native/proofs/Claims.lean) | The rules for sizes and memory, which also become the code, and what is claimed about them |
| [Allocator.lean](../native/proofs/Allocator.lean) | What malloc does, as a program |
| [formulas.mjs](../native/test/formulas.mjs) | What the SIMD functions have to compute |
| [never.mjs](../native/test/never.mjs) | Ways through their code that no proof goes, and why nothing leads there |

## A correct result

[The contract](../native/proofs/Spec/Contract.lean) says in Lean what
`convert()`, `optimize()` and `metadata()` promise for every input: a result is
right, and an error has a reason. It builds on definitions of the formats. For
JPEG, PNG, GIF, BMP and WebP, they are programs that read a file bit by bit,
written after the specifications and without regard to speed. For TIFF, AVIF,
HEIC and SVG files, the contract takes what another program shows.

A right result has the requested format, the right size, all frames at their
times, and the color profile. For its pixels:

- **Smaller pictures** are weighted means of the source, with the weights of the
  kernel and a limit for the rounding error.
- **Lossless formats** have exactly these pixels.
- **Lossy formats** have levels, and each of them has to be the right one for
  the pixels, the quality and the place in the file. So the definition doesn't
  only say how far a pixel may be off. It limits the error of each wave to a
  part of its step. Encoders can use this freedom to leave out small levels. In
  JPEG files, white and black samples can also be a bit whiter and blacker,
  because decoders show no difference.
- **Lossy animations** may keep what is on the screen where nobody sees the
  difference to the new picture. The limits are parts of the step that belongs to
  the quality, and they are much tighter for the mean of a few pixels than for
  each one. It is always the new picture that counts, so small changes don't add
  up. A frame can also be stored without losses. The definition is about the
  samples in the file. Programs smooth the colors of a frame only inside of it,
  so there can be a small difference along its sides. The test `trails` checks
  that no old colors stay around a change.

Lean proves some consequences, which show that the definition means what it
should. For a valid file up to the documented sizes, an error doesn't fulfil the
contract. And the limits for the levels of lossy formats imply a limit for the
samples that they stand for. This says nothing yet about our code.
[Examples](../native/proofs/Spec/Examples.lean) show wrong results that the
definition refuses.

The definition runs, too. [One test](../native/test/readers/judge.mjs) converts
random pictures with random options, and the definition judges every result. It
also has to refuse results that belong to another picture or to other options.
[Others](../native/test/readers/) compare the definitions of the formats with
ffmpeg, libvips, libjpeg-turbo and libwebp, so that they don't only agree with
our own idea of them.

## Sizes

[Rules.lean](../native/proofs/Rules.lean) defines which sources are accepted,
how large a result is, and how far a JPEG file is reduced while it is decoded.
The code in C and JavaScript is generated from these definitions. For every size
of a source and every bounding box:

- The result fits into the box, is never larger than the source and has the
  same proportions, up to a pixel.
- The resizers accept whatever the readers pass on.
- No step leaves the range of its integer type, whatever a file claims.

## Memory

The common module can have 64 MiB of memory. These 67,108,864 bytes are for the
data of the program, its stack, and every block that the code gets from malloc,
with a copy of the file and the result. If a conversion can't have a block that
it needs, it ends with `LIMIT_EXCEEDED`. A proof in three steps says that this
never happens for sources up to the first column of [the
table](api.md#resource-bounds), whatever the size and the format of the result:

1. **The allocator.** [Allocator.lean](../native/proofs/Allocator.lean) has
   malloc, free and realloc as a program. In any order of calls, the heap only
   gets as large as the sum of what counts. A block counts until it and all
   newer ones are free, with 40 bytes more than requested.
2. **The plans.** For each kind of conversion there is a list of all blocks
   that the code can't do without. Their sizes follow from those of the file,
   of the picture and of the result.
3. **The sums.** No plan needs more than 64 MiB, for any of these sizes.

This relies on two assumptions, and tests check both:

- The real malloc works like the program. [One test](../test/memory.test.mjs)
  makes thousands of random calls in both and compares each address. It also
  compares where the heap starts.
- The code doesn't request more than its plan. [Another
  one](../native/test/memory.mjs) compares each request of random conversions
  with it. And large conversions run in a module that has exactly as much memory
  as the plan says.

A conversion can need more than there is at first, because the fastest way
takes more memory, or because its picture is hard to compress. Then Kotsubu
starts again in a new instance, and takes the ways that need the least. The
plans are for this second attempt. Such a WebP file can be lossless, and larger
than usual.

There are two limits for the size of a result. An animation can have 12 MiB. The
claims say how large its frames are at most, even if they are noise. And the
plans have room for JPEG files up to 38,000,000 bytes. Random noise at the
largest size and Q100 takes 19.4 million. Nobody has proven that no file is
larger than the plan: such a conversion would end with status 413.

There is no such proof for AVIF, HEIC and SVG files. The modules for AVIF and
HEIC have memories of their own, with 64 and 48 MiB. Their limits follow from
measurements with files that need the most memory. A drawing can need any
amount, because each layer and each filter has its own pixels. The proof also
says nothing about Cloudflare's limits for CPU time and for the memory of a
whole isolate.

## Arithmetic

The decoders and encoders work on up to 16 samples at once. They use
approximations and change the order of steps where that is faster.
[formulas.mjs](../native/test/formulas.mjs) has the plain formulas from the PNG
specification, libjpeg, RFC 6386 and the definition of an average.
[prove.mjs](../native/test/prove.mjs) executes the compiled functions with
unknown samples in selected sizes and settings, and the solver
[z3](https://github.com/Z3Prover/z3) shows that every result equals its formula,
or is as close to it as the formula says, whatever the samples are. Where a
definition has real numbers, [reals.mjs](../native/test/reals.mjs) proves how
far away from them a result can be.

For some parts of WebP and PNG, the formulas are also compared with [our
definitions of the formats](../native/proofs/Spec/): the predictions, both inverse
transforms, the loop filter, the edges of a macroblock and the neighbours of its blocks in lossy WebP, the predictions and the color
transform of lossless WebP, and the filters of PNG. [Lean
turns](../native/proofs/Spec/Terms.lean) these definitions into terms that consist
only of sums, products, shifts, comparisons and the like, and proves each step.
[z3 then shows](../native/test/definitions.mjs) for all inputs that the formulas
yield the same numbers. For the conversion of lossy WebP to RGB, there is no such
definition yet.

| Format | What is proven |
| --- | --- |
| PNG | Reading: rows of every kind of pixel with all five filters, palettes, transparent colors, and the conversion to 8 bits. Writing: the filters for pixels with 8 bits per sample, palette indices that share a byte, and the steps of both checksums. Tests check most tables for gamma |
| JPEG | Reading: the inverse transform with all coefficients and quantization tables. Those for a reduced size are less than 1 level away from the exact sum of cosines, if the coefficients aren't unusually strong. The way for those is tested. The interpolation of reduced colors, the conversion to RGB and gray, and black in CMYK files. Writing: the conversion to planes, the transform, and the levels for three quantization tables |
| Lossy WebP, reading | The prediction of large blocks and of all small ones, both inverse transforms with all steps between levels, the loop filter for all edges of a macroblock in their order, and the conversion to RGB, at most 0.54 away from the exact number. Which samples each prediction gets is proven [separately](#lossy-webp-files) |
| Lossy WebP, writing | The conversion of opaque pixels to the colors of BT.601, at most 0.51 away from the exact number. The predictions in all modes and sizes, and their errors. The encoder decides between the modes by these errors and by estimated costs, and any choice gives a right file. The transforms in both directions, and the quantization, which moves no coefficient by more than half a step and the dead zone, apart from the rounding of its factors. Only weak waves of brightness can miss more: they are left out up to 0.55 to 0.95 of a step, more for shorter waves |
| Lossless WebP | Reading: all 14 predictors, and indices that share a byte. Writing: the differences for the six predictors that it uses and between the colors of a pixel, joining indices, and the comparisons that find equal pixels. Where to look for them is tested |
| GIF | Drawing groups of pixels above a picture, whether they have transparent pixels or palettes, and restoring what was there before. Tests check which picture comes back |
| Resizing | Averages of areas and of 2 × 2 pixels, sums with weights within the limits of the kernel, and each step of the sums of small blocks, with which a large reduction starts. With transparency, the mean color of what is visible. For opaque pixels, the averages that we looked at are at most 0.5001 away from the exact number, except that of 509 rows for 8 new ones, which is up to 1.85 away. Tests check the weights, how the blocks come together, and the last ones, which can have fewer pixels |

These runs have a few pixels each, since more of them only repeat the same
steps. The proofs of a function together have to go each way at each branch, and
they have to account for every byte that the code reads or writes. Exceptions
are in [never.mjs](../native/test/never.mjs): ways to which nothing leads, and
code that only prepares numbers and is tested with whole pictures. The functions
are compiled with the options of the package, but in modules of their own. The
tables with the weights of the resizers come from floating point numbers, so [a
test](../native/test/weights.c) compares them with the kernels.

The results of a few instructions depend on the processor for some operands.
[simd.h](../native/simd.h) has all uses of them. The proofs allow any result for
such an operand, and tests stop at it. [A check](../native/test/relaxed.mjs)
looks through the finished module for other uses. So the same version of the
package should make the same file on every computer.

A mistake in the tool could hide one in the code. So there are checks for it:

- It has to refuse [wrong code and wrong formulas](../native/test/faults.mjs).
- [One test](../native/test/instructions.mjs) compares its idea of each
  instruction with plain definitions, and [another one](../native/test/terms.mjs)
  does that for each way to simplify a term. [A third one](../native/test/ranges.mjs)
  tries all ranges of small numbers, to see whether it draws the right
  conclusions from them.
- [V8 repeats the runs](../native/test/replay.mjs) with random samples, and has
  to leave the same bytes in memory, except for the stack.
- An earlier result only counts if everything is still the same that it depends
  on. So each proof runs with [a file that only has its own
  formulas](../native/test/slices.mjs), and the tool keeps a list of the functions
  that it has executed. Before a release, all proofs run again.

Parts of the loops that read the codes of PNG and JPEG files are in assembly.
The sanitizers and the proofs about memory only see the C code next to it, and
[twins.mjs](../native/test/twins.mjs) proves that both do the same.

[A list of all functions with SIMD](simd.md) tells which ones have such a proof,
which ones are only tested, and how. It has to be complete.

## Memory safety

A C function that isn't tiny has a `PROMISE` in the source: which arguments it
accepts, what it writes to, and what is true afterwards. The model checker
[CBMC](https://github.com/diffblue/cbmc) proves for all such arguments, so for
files of any content, if the promises say what they should, that

- every read and write stays within its data, and only living memory is used,
- no signed integer overflows, and nothing is divided by zero,
- each loop ends.

[prove.mjs](../native/proofs/memory/prove.mjs) looks at one function at a time.
Calls in it count as if they did anything that their own promise allows, and
their callers have to show that they keep the conditions. Sizes have 32 bits in
the proofs, as in WebAssembly, so a product that wraps around there can't hide.

This covers the whole common module, from the functions that JavaScript calls to
the last loop. They accept every order of calls, also after an error, and
JavaScript only has to keep the four rules at the start of
[core.mjs](../src/engine/core.mjs). Except for the C runtime of Emscripten and
[some tables](third-party.md), this module has nothing from other projects.
[unproven.txt](../native/proofs/memory/unproven.txt) lists every function
without a proof, which are only those for AVIF files, and the few promises that
are only trusted. It also names the functions that need more than their callers
in other files can see, such as that the tables of a decoder are intact. All
functions of that file prove that they leave it like this, and no other file
changes it. The tests check that this list is up to date. AVIF and HEIC files go
to other projects' libraries, in modules and memories of their own, so an error
in them can't reach the data of the common module.

The proofs trust [simple models](../native/proofs/memory/) of the SIMD
instructions and of the C library. A [test](../native/test/simd.sh) compares the
models of the instructions with the real ones. All of this is about the C code,
not about the compiled module.

## Time

The proofs limit each loop, and a test limits the work of a whole conversion, as
explained below the table. The times are only measurements.
[worst.mjs](../native/test/readers/worst.mjs) makes files that take as long as
possible, one kind for each idea that we had. The time of those that aren't
refused grows at most as fast as their bytes and pixels together. All numbers
are CPU time on one core of a server. A Worker can be slower.

| Source | Usual, for each pixel | Worst, for each pixel | Worst, for each byte | Largest file that we tried |
| --- | --- | --- | --- | --- |
| JPEG | 5 ns, progressive 12 ns | 50 ns for each component, with 896 scans; about 220 ns with arithmetic coding | 44 ns, restart markers | 2.9 s, 52 megapixels in 896 scans |
| PNG | 7 ns, photos 18 ns | 50 ns, noise | 140 ns, a block of its own for each byte | 1.2 s |
| GIF | 7 ns | 32 ns | 42 ns, a new table for each pixel | 0.35 s |
| Lossy WebP | 20 ns | 130 ns, noise | 50 ns | 0.35 s, 12 megapixels |
| Lossless WebP | 7 ns | 60 ns, frames whose tables are built again as often as allowed | 500 ns, the same, and more frames with 320 groups of codes | 4 s, 1000 frames |
| TIFF | 13 ns | 170 ns, tiles of 16 × 16 pixels with JPEG data | 40 ns, strips that share data | 0.3 s |
| BMP | | 15 ns | 8 ns | 0.06 s |

Reading a file always takes a little time for its start and for each strip or
tile, which matters for tiny ones. Some files can take longer than those that we
tried: a JPEG file with three components in full size has three times as many
scans, a WebP file can have 1000 frames, and a TIFF file can have 65,536 tiles,
which need up to 0.05 ms each for their tables.

For each loop it is proven that it ends: the code names a number that gets
smaller in each round and never falls below 0. For most loops this is the number
of rounds that are left. That the whole conversion takes a time in proportion to
its size is not proven, but tested with about 30 kinds of files that were made
to be slow, and with thousands of other ones. A proof would need more: loops
inside each other don't all reach their maximum together, so the product of
their bounds allows far more than any file can cause.

[This test](../native/test/passes.mjs) counts the rounds of each loop in a
version of the module that is made for that, so it doesn't depend on the
computer. It also converts the files of all other tests. [A
table](../native/test/passes.txt) has a bound for each loop, which is linear in
the bytes of the file, in the pixels of the source and of the result, and in the
number of frames. Small changes of a large animation only count with the pixels
that they have for the [limits](api.md#resource-bounds). The test fails if a
loop has more rounds in a whole conversion, or if it never runs and nobody has
said why. Copying 16 bytes counts like a round. Loops with a fixed number of
rounds don't count.

Writing depends less on the content. Noise is the worst that we found: 75 ns for
each pixel for lossless WebP, 50 ns for lossy WebP, 70 ns for PNG and 70 ns for
JPEG at Q100. Usual pictures take 8 to 17 ns. Small pictures are searched more
thoroughly. This takes up to 100 ns for each pixel of a lossless WebP file with
at most 160,000 pixels. Larger ones with up to 256 colors are searched like that,
too, but the work has a limit that doesn't depend on their size: it took up to about
4 ms. For a PNG file with at most 66,000 bytes before the compression, it can be
300 ns, but no more than 3 ms in all.
A still WebP picture with few pixels or few colors can need both WebP files,
which takes the sum of both times.

The slowest animation that we found for writing takes 0.4 to 0.7 s, depending on
the server. It has 32 frames of 720 × 720 pixels, and all pixels are noise in a
few colors that changes in each frame. So each frame is coded twice, with losses
and without them.

An SVG file can ask for a lot of work with few bytes. So everything that draws
has [a price](../native/svg/work.h), and a file whose sum gets too high is
refused after a few seconds. [svg-prices.mjs](../test/svg-prices.mjs) has about
200 things that a file can use again and again, and measures how long each one
takes until then: the slowest took 12 seconds on a busy server.
[Tests](../test/svg-limits.test.mjs) do that for some of them with the released
module, and also nest elements of all kinds as deep as possible: at least a
third of the stack is still free then.

## GIF files

For every valid file, [our reader](../native/gif-reader.c) finds the size, the
number of frames and plays, and the time and all pixels of each frame that [the
definition](../native/proofs/Spec/Gif.lean) says. What is damaged gives an error
or any picture.

The definition takes a file apart into lists, and has strings of color indices
for the LZW codes. The reader goes from place to place, takes eight codes at
once, and only changes some pixels of a canvas. So there are two proofs with
small programs between them. These do one thing after the other, but with places
like the reader:

| Program | What it does |
| --- | --- |
| `Walk.step` | Goes over one block of the file, and knows what it says about the next image |
| `Join.step` | Goes over one sub-block with codes, and knows where in the file each byte of the joined data is |
| `LzwPlaces.step` | Reads one LZW code, and knows where in the output its string was before |
| `Pixel.draw` | Changes one pixel of the screen for one image |

- Lean proves that these programs give what the definition says:
  [GifPlaces.lean](../native/proofs/Spec/GifPlaces.lean) has the claims for files
  and pixels, and [LzwPlaces.lean](../native/proofs/Spec/LzwPlaces.lean) the ones
  for codes.
- CBMC proves that the reader always has the same numbers as these programs, for
  [blocks](../native/proofs/memory/gif.h), [codes](../native/proofs/memory/lzw.h)
  and [pixels](../native/proofs/memory/gif-canvas.h), and that they read the file
  which the reader got. It looks at one pixel, one color, one entry of the table
  and one byte of the data. These can be any, so it is true for all. It also
  proves that every pixel which differs from the frame before has a mark. The
  writer relies on that.
- Only the steps of the programs can change their numbers. The prover refuses a
  function of the reader that does.
- Each call of the reader takes exactly one image through all of these programs, and
  gives its time. It only fails if the file is damaged, if there isn't enough
  memory, or if a canvas has to be of another kind. A scan of the file goes on
  until its end, and only refuses a file that is damaged, too large or without an
  image.

The programs exist in Lean and in C. [A script](../native/proofs/memory/lean.mjs)
translates the C ones from the tree that CBMC makes of them, and Lean proves that
each of their steps does the same as the program in Lean:
[GifSame.lean](../native/proofs/Spec/GifSame.lean) for blocks and pixels, and
[LzwSame.lean](../native/proofs/Spec/LzwSame.lean) for codes and sub-blocks. Tests
also compare everything that both know after each
[code](../native/test/readers/lzw.mjs) and each
[block](../native/test/readers/gif.mjs). A few things have to be seen by reading:

- A canvas for lossy animations has another number for each color. The proof
  only takes for granted that `video_color()` always gives the same number for
  the same color.
- The proofs are about one call after the other. That the file still has the same
  bytes in the next call, and maybe more of them, is up to the callers.
- Lean takes for granted that the buffer of the codes has the right bytes of the
  file, and that the image fits on the canvas. CBMC proves both, as assertions in
  the C programs and as promises of the reader.

## Lossy WebP files

A macroblock has up to 25 blocks with 16 levels each. They are
stored as answers to questions, whose probabilities depend on the place, the
level before and the neighbours. For all data, all probabilities and all
neighbours: if [the definition](../native/proofs/Spec/Vp8.lean) gives the levels
of a macroblock, [our reader](../native/vp8/tokens.h) finds the same ones at the
same places, and goes on with the same bit. It also knows the same about which
blocks have levels, which is what the next macroblocks need. And it doesn't say
that data is missing, which would make it refuse the file.

That also holds for the way from one macroblock to the next, with or without
levels, and from one row to the next: each row goes on in its partition where
that stopped before, its first macroblock has no neighbour on the left, and
each macroblock is drawn from its own changes, without anything that is left
from the row before. The first row has no neighbours above it, and begins where
the header puts its partition.

The reader looks at 16 bits at once, and tables tell it which level they stand
for. Files with few data are read without tables. Again there is a small
program in the middle, which reads one bool after the other:

- [Lean proves](../native/proofs/Spec/Vp8Places.lean) that the program gives the
  levels of the definition, and that the 64 bits that the reader has at once
  stand for the same state, however many of them are left. [Another
  proof](../native/proofs/Spec/Vp8LevelRows.lean) is about whole rows.
- z3 proves on compiled code that a bool is that of the program, that the tables
  have the right answers for all probabilities, and that looking up a level
  gives the same as reading it bool by bool. These are the proofs from
  `lossy_bool` to `lossy_token` in
  [formulas.mjs](../native/test/formulas.mjs).
- CBMC proves the rest: every bool without a table has the probability that the
  program asks for, and the loops over levels and blocks do the same as [the
  program](../native/proofs/memory/vp8.h). These promises stand next to those
  about memory, in `VP8_MEANS()`.
- This program is in C, and the one that Lean knows isn't. So [a
  script](../native/proofs/memory/lean.mjs) translates it for Lean, from the
  tree that CBMC makes of it, and Lean proves for [a
  macroblock](../native/proofs/Spec/Vp8Same.lean) and [the way to the next
  one](../native/proofs/Spec/Vp8SameRows.lean) that both do the same.

[Another script](../native/proofs/memory/planted.mjs) plants mistakes in the
[reader](../native/proofs/memory/planted/vp8-levels.mjs) and in the
[program](../native/proofs/memory/planted/vp8-programs.mjs). All of them have to
be refused, and in the same run everything has to be accepted without them. CI
does this before each release. [A
test](../native/test/readers/vp8-levels.mjs) compares both versions of the
program with random macroblocks, too.

The first partition gives the frame header and the prediction modes.
[Lean proves](../native/proofs/Spec/Vp8HeadersAndModes.lean) that whenever the
definition reads the frame, the programs for the [header](../native/proofs/Spec/Vp8HeaderPlaces.lean)
and the [modes](../native/proofs/Spec/Vp8ModePlaces.lean) give the same filter
settings, steps, probabilities and modes. They also give the reader of levels
the right partitions and tell it which macroblocks to skip. The proof covers
both ways of reading the modes of the 16 small squares of a macroblock.
With the [probabilities of the
format](../native/proofs/Spec/Vp8FastSquare.lean), such a mode takes at most 17
bits, so the fast way only looks once for each of them whether it needs more.

[CBMC checks](../native/vp8/modes.c) the arguments of each read and the state
it leaves for the next one, following any column from row to row. The check for
[missing data](../native/proofs/Spec/Vp8ModeAvailability.lean) comes [after
loading the bits](../native/proofs/Spec/Vp8ModeDecisions.lean) and before
the decision. The last decision can move the reader past the end of the
partition.

The same script translates the program in C, and Lean proves that it does the
same as the one that the other proofs are about, for [the
header](../native/proofs/Spec/Vp8SameHeader.lean), [the modes of a
macroblock](../native/proofs/Spec/Vp8SameModes.lean) and [those of a
row](../native/proofs/Spec/Vp8SameModeRows.lean). That includes the
probabilities of the format. How a number is made of its bits, and the order of
the parts of the header, are written in both languages. [A
test](../native/test/readers/vp8-modes.mjs) compares these, too: it runs both
programs on the same frames. [Deliberate
mistakes](../native/proofs/memory/planted/vp8-modes.mjs) in copies of the reader
have to fail the corresponding checks, which the reader itself passes in the same
run.

What the levels become has [a proof for each step](#arithmetic). CBMC also
proves that every block is transformed at most once, from its own levels and
with the steps of its segment.

From here on, one theorem in Lean goes from levels to samples: if a list of
conditions is true, every sample that our reader gives away is the one of the
definition ([`rows_right`](../native/proofs/Spec/Vp8DrawnFrom.lean)).
The definition draws a whole frame, and smooths it afterwards. Our reader never
has the whole frame: it draws each macroblock from the last row and column of its
neighbours, puts it into a few rows of the picture, smooths it there, and gives
rows away as soon as nothing changes them any more. Two facts make that right:
[smoothing each macroblock at once](../native/proofs/Spec/Vp8Smoothed.lean) gives the
same picture, and [the last row and
column](../native/proofs/Spec/Vp8Sides.lean) of each macroblock are all that the next
predictions need. Each condition in the list is one proof about our code:

- z3 proves on compiled code what the functions for drawing and smoothing do with
  their arguments, for all samples: which samples each small block is predicted
  from, for all 10 modes (`lossy_small`, `lossy_small_block`), a macroblock with one
  prediction, also at the edges of the picture (`lossy_drawn`), and the order of the
  edges in a macroblock (`lossy_placed`).
- CBMC proves that these functions get the right arguments, in
  [samples.c](../native/vp8/samples.c): the samples of the neighbours from before
  they were smoothed, 127 and 129 outside of the picture, the modes and parts of the
  same macroblock, its own changes, its place in the picture, its edges, and the
  settings of its segment. [Another program in
  C](../native/proofs/memory/vp8-samples.h) says what the neighbours are, and [Lean
  compares it](../native/proofs/Spec/Vp8DrawnAround.lean) with the definition.
- CBMC also proves that what is kept for the next macroblocks stays as it is until
  they need it, that no later macroblock changes a row that was given away, and that
  each sample that is still needed goes to its new place if rows move in memory.
- Inner edges may only be smoothed if a macroblock has levels. So CBMC proves
  that the reader knows exactly which parts have some, not only that it misses none.

[Lean also proves](../native/proofs/Spec/Vp8DrawnSome.lean) that the conditions can
all be true at once, for each file. This is what we trust there:

- A function in the proofs of CBMC and the one with the same name in those of z3 are
  the same. Their arguments are the only link between both.
- `put_smoothed()` does the same for all widths. z3 looks at two distances between
  rows, 40 and 1234 bytes, and there it also proves that no other sample changes, such
  as those of a macroblock further on the left. For all others, CBMC only proves which
  rows it writes to.
- Conditions in Lean say the same as the formula or promise that is named next to
  them. Terms.lean compares the formulas for predictions, transforms, edges and
  neighbours, but not how they are put together.
- Nothing is said about files that the definition refuses. For what happens to rows
  after the reader has finished them, there are other proofs and tests.

So what is still missing for one statement from the bytes of a file to its samples is
the step between the tools: Lean takes what CBMC and z3 prove about modes, levels,
arguments and samples as conditions, and only a reader can see that they are the same.

## Deflate data

PNG files, and some TIFF files, have deflate data. A block of it tells
with codewords of 1 to 15 bits which bytes come next, or how far back and how
many bytes to copy. For all data of up to 512 GB, in parts of up to 256 MB: if [the
definition](../native/proofs/Spec/Deflate.lean) gives bytes, [our
reader](../native/zlib-reader.c) writes the same ones, and it doesn't stop
early or ask for more data than there is. Other data is damaged. Then the
reader ends too, with any bytes or with an error.

Again there is a small program in between. It reads one bit after the other,
and for each byte it notes the value or which earlier byte it is a copy of.

- [Lean proves](../native/proofs/Spec/DeflatePlaces.lean) that every output with
  these values and copies has the bytes of the definition.
- CBMC proves that the reader is always at the same bit and the same byte as
  [this program](../native/zlib-says.h). The reader looks up to 15 bits at once,
  takes two bytes or a whole copy from one entry of its tables, and copies up to
  64 bytes at a time. The proof looks at one byte of the data, one byte of the
  output and one entry of each table. These can be any, so it is true for all.
  It has to refuse [30 wrong
  versions](../native/proofs/memory/planted/deflate.mjs) of the reader.

[A test](../native/test/readers/deflate.mjs) compares the program in Lean with
the one in C after each step. The proofs rely on the caller for two things: it
has to keep the last 32,768 bytes of the output in front of the next ones, and
to give the same part of the data again until the reader asks for the next one.
For PNG files, [this is proven, too](#rows), and for TIFF files it isn't. The
proofs follow one stream at a time. If two conversions take turns, and each of
them has a stream that isn't finished, they say nothing about the bytes. They
also don't say that the checksum at the end fits, because the reader doesn't
look at it. [Another program](../native/test/enough.mjs) goes through all complete codes
to show that the tables have enough room.

## Rows

**PNG.** The decompressed data of a PNG file has all rows one after the other.
Each one begins with the number of its filter, and most filters refer to the row
above. The reader gets this data in pieces of any size, so a row can be split
anywhere. It keeps only a part of it, which it moves in its memory from time to
time. It restores one, two or four rows at once, recognizes rows that are the
same as the one above, and hands them on eight at a time. An interlaced picture
has up to seven smaller ones inside, one after the other.

It is proven that none of this can lose, repeat or mix up anything. Take any
data for which [the definition](../native/proofs/Spec/PngPixels.lean) gives a
picture, in any pieces. Once the reader says that it has all rows, exactly one
of them has each pixel, and it was made from the filter, the bytes and the row
above that the definition says. This is true for all sizes up to the limits, all
kinds of pixels, with and without the resizer. The reader also never waits for
data that it already has.

Again there are two proofs with a program between them:

- [Lean proves](../native/proofs/Spec/PngReading.lean) this for a program with
  six steps: get bytes, move them, restore one or two rows, repeat a row, hand
  rows on, and begin the next of the smaller pictures. They can come in any
  order in which each one is allowed. Four rows at once are two of these steps.
- CBMC proves that [the reader](../native/png-reader.c) only takes [these
  steps](../native/proofs/memory/png-says.h), and only when they are allowed. It
  follows one byte of the data and one byte of the pixels, which can be any. It
  has to refuse [wrong versions](../native/proofs/memory/faults.c) that change
  the first or the last byte they move, that lose one, or that move them one
  place too far.

The steps are small functions in C. [A script](../native/proofs/memory/lean.mjs)
translates them to Lean, where [another proof](../native/proofs/Spec/PngSame.lean)
says that whatever they do, the program can do too, with the same numbers. That
the reader takes a step where it says so can only be seen by reading [the
macros](../native/proofs/memory/png-rows.h) around its calls.

The bytes come from [the decompressor](#deflate-data). Its data is cut into chunks,
and a file can arrive in pieces:

- [Lean proves](../native/proofs/Spec/PngOffered.lean) that a reader which goes from
  chunk to chunk, and offers the new bytes of each one with image data, offers the
  stream of the definition, however the file is cut. And [with such
  calls](../native/proofs/Spec/PngInflated.lean), the bytes in its window are the first
  ones of the decompressed data. If the file is valid, there is never a reason to
  refuse the data, and nothing is missing for the rows when all of it has arrived.
- CBMC proves for each call of `zlib_read()` that the next part begins where the
  stream goes on, or that it's the same part again, and that the window has the last
  32,768 bytes. This is also true if the reader has to stop in the middle of a part,
  because somebody has to take the rows first. It has to refuse [wrong
  versions](../native/proofs/memory/planted/png.mjs) that skip a byte, offer one twice,
  or keep one too few.

The chunks in front of the image data say what the samples mean. For each valid file,
the reader finds [what the definition says](../native/proofs/Spec/PngColors.lean): the
sides, the type and depth, all colors of the palette or the levels of gray, the
transparent ones, the exponent for a gamma, and whether there is a color profile and
all of its bytes. This is also split:

- [Lean proves](../native/proofs/Spec/PngInfo.lean) it for a program that takes one
  chunk after the other. The definition looks for each chunk in the whole file, so this
  depends on the rules about their order and number.
- CBMC proves that [the reader](../native/png-reader.c) has the same numbers as [that
  program](../native/proofs/memory/png-info.h) behind each chunk. It follows one color
  of the table, one sample of a transparent pixel and one byte of the profile, which can
  be any. [Lean proves](../native/proofs/Spec/PngInfoSame.lean) that the program in C is
  the one in Lean. The bytes of a profile come from [the
  decompressor](#deflate-data), so [they are those of its
  stream](../native/proofs/Spec/PngProfileSame.lean).

If a profile has the right header for the samples, but its data breaks off or has another
size than it says, the file isn't valid, and nothing is promised about its colors.

Between two pieces, the caller must not change what is there already of the file.
Two things are not a part of this:

- **The arithmetic of a row.** The proofs [above](#arithmetic) cover it, in
  selected sizes. This one says that it gets the right bytes, and that its result
  stays where it belongs.
- **The orientation**, and what is behind the image data. That is tested.

**BMP.** A bitmap has a palette, or masks which say where the bits of each color
are, or neither. Its rows begin at the top or at the bottom, and they can consist
of runs, which can also skip pixels. Take any file that [the
definition](../native/proofs/Spec/Bmp.lean) can read, with up to 8 MiB, 8,192
pixels on each side and 4,194,304 in all. It is proven that [our
reader](../native/bmp.c) accepts it, with the right size, and that each pixel has
the color of the definition. A color from a mask is the nearest one of 256 levels.
Pixels that no run has, and indices behind the end of the palette, are black. The
color behind a pixel that is fully transparent doesn't count.

This has the same parts as the proof for PNG:

- [Lean proves](../native/proofs/Spec/BmpRuns.lean) that a program which looks for
  a single pixel finds the color of the definition.
- CBMC proves that the reader always has the same numbers as [small functions in
  C](../native/proofs/memory/bitmap.h): the layout, an entry of the palette, the
  bits of a mask, the place of each row, and each step through the runs. The
  entry, the bits and the pixel that it follows can be any.
- These functions are translated to Lean as well, and [the last
  proof](../native/proofs/Spec/BmpSameRows.lean) says that they give the pixels of
  the program.

Again, people have to read the macros which compare the reader with these
functions. The proof says nothing about files that the definition refuses. The
reader may take them or not, and the picture can be any then, but it still can't
[read or write outside of its data](#memory-safety). What happens to the pixels
behind the reader, such as a change of their size, isn't a part of this either.

## Blocks

**JPEG.** A block of 8 × 8 pixels is stored as 64 numbers, the *coefficients*. Each one
is a code and a few more bits. [ITU-T
T.81](https://www.w3.org/Graphics/JPEG/itu-t81.pdf) finds a code bit by bit. Our reader
looks up the next bits in tables, which give a coefficient, or pass
several of them at once. If the codes of a file are valid, and [the
definition](../native/proofs/Spec/Jpeg.lean) gives a block from some bit on:

- [Lean proves](../native/proofs/Spec/JpegPlaces.lean) that each code can be read from
  the next 16 bits, and that a small program which does so has the coefficients of
  the definition.
- CBMC proves for all valid codes that every entry of [the
  tables](../native/jpeg-bits.h) says the same as this calculation. An entry that passes
  several coefficients says the same as their codes one after the other.
- CBMC also proves that [our reader](../native/jpeg-reader.c) ends the block at the same
  bit as [this program](../native/proofs/memory/jpeg-squares.h). Each coefficient that the
  size of the result needs has the right value and the right place. That is proven for
  one that can be any, for the full size, a half, a quarter and an eighth, and for mean
  colors.

[A test](../native/test/readers/squares.mjs) compares the two versions of this program, as
for GIF.

These bits are the right ones, too. In the file, a zero stands behind each byte 255 of a
scan, and restart markers between its segments. [Our reader](../native/jpeg-bits.h) and [the
loops that read several places at once](../native/jpeg-lanes.h) both copy up to 16 or 64
bytes at a time into memory of their own. For all data:

- [Lean proves](../native/proofs/Spec/JpegScanPlaces.lean) that a [small
  program](../native/proofs/memory/jpeg-scan.h) has the bytes of
  [the definition](../native/proofs/Spec/JpegMarkers.lean) after any steps: runs of bytes
  without 255, a 255 with a zero, and markers. That is proven for [the program in
  C](../native/proofs/Spec/JpegScanSame.lean), too.
- CBMC and z3 prove that every byte in both memories is the one of this program, also after
  some have been used and others were added, and that the list of restart markers is right.
- Copying only stops for a reason: at a marker, if the memory is full, or if nothing but bytes
  255 is left of the data so far.

The proofs are about one block of a baseline file, whose tables are those of
its scan. Only tests show that the reader finds the scan and its tables, and that blocks follow
each other in the right order, also over restart markers. The same goes for progressive
files, and for what the loops at several places find, with [tables of their
own](../native/jpeg-steps.h).

**Lossless WebP.** Compressed files write frequent symbols with fewer bits. Such a
*prefix code* follows from the number of bits for each symbol alone. To read quickly, a
decoder makes a table with an entry for each value of the next bits, and longer
codewords have a second table. A wrong entry gives wrong pixels only for some files, so
tests with many pictures can miss it.

[CBMC](https://www.cprover.org/cbmc/) with CaDiCaL and z3 proves the way
from the bits of a file to these tables, for the C code in [vp8l-codes.c](../native/vp8l-codes.c):

- **Bits.** The next bits are those of the file in their order, with zeros behind its
  end.
- **Header.** A file writes a code in a short or in a long form. The short one has one or
  two symbols: the code has exactly these, without those that are too large for its
  alphabet. For the long one, the first code gets its 19 lengths in the order of RFC 9649,
  and the limit for the numbers that follow is the one in the file.
- **Lengths.** Next to our loop, the proof runs [a program](../native/proofs/memory/vp8l-lengths.h) that
  follows RFC 9649 line by line: 0 to 15 is a length, 16 repeats the last one that isn't
  zero 3 to 6 times (8 at the beginning), and 17 and 18 skip 3 to 10 or 11 to 138
  symbols. After each step both are at the same bit, with the same last length and as many
  symbols left. The reader only stops where the program does, too: no symbol is left, or as
  many numbers as the limit allows are read. In the end, each symbol of the alphabet is in
  the code with the length that this program gives it, and with no other one. It isn't there
  if it has none. [Lean proves](../native/proofs/Spec/Vp8lSame.lean) that the steps of this
  program give the lengths of the definition, for all files in which the definition finds
  some.
- **Order.** The symbols are sorted by their lengths, and those with the same length
  keep their order. No symbol is there twice, all are in the alphabet, and the code is
  complete.
- **Valid codes.** The reader refuses a code only if its lengths are no complete code, if
  they or their limit go beyond the alphabet, if a short form has no symbol of the
  alphabet, or if the data ends too early.
- **Tables.** Take any complete code that is sorted like this, and any 15 bits. Then the
  entry which these bits lead to has the symbol whose codeword they begin with, and
  its length. And all 15 bits begin with exactly one codeword, so nothing is left out.
- **Several symbols at once.** Some tables give up to three pixels, a whole color, two
  places in the color cache, or a distance with its extra bits for a single look-up.
  These are the same values, and as many bits, as one look-up after the other gives.
- **Near pixels.** The first 120 distances stand for pixels nearby. The table for them has
  the distances of RFC 9649 for pictures of every width.
- **Copies.** For a large picture, memory only has the last rows: from time to time, the
  pixels move back to its beginning. Take any pixel. From when it is read until no copy can
  reach it any more, it stays as it is, in its place or where it was before the last
  move. And each copy gets the pixels that its distance leads to. The proofs have to refuse
  [mistakes in this code](../native/proofs/memory/planted/vp8l-pixels.mjs).
- **Until they are read.** A large picture can have more tables than there is memory for. Then
  a table gives its place to another one, and is built again later. When a loop starts to
  read, each tile of the line leads to the tables of its own group, and all of their bytes
  are as they were built.
- **Opaque pictures.** A file only gives a hint whether it has transparent parts. We don't trust it,
  but if the codes have no literal that can make a pixel transparent, we don't look at the
  pixels either. [Lean proves](../native/proofs/Spec/Vp8lOpaque.lean) that they are all opaque
  then. With predictions the alpha of each literal has to be 0, and without them 255. With a
  color table, every color has to be opaque that a literal can reach, and numbers behind the end
  of the table mean a transparent one. CBMC proves that the reader accepts only such literals,
  and that it looks at all of them in each group of codes that it keeps. One case is left:
  a place in the color cache that nobody has written also gives transparent black. The fast loops
  stop at such a place, and from there on we look at the pixels.

These proofs take four things as given:

- A line of tiles never needs more tables than there are places. The reader checks this when
  it opens a file, but no proof is about the check. If it were wrong, some colors would be
  wrong, too, but the reader would still stay inside of its memory.
- A code that was read once can be read again from the same bits.
- The fast loops stop at each place in the color cache that nobody has written. CBMC proves that
  all places are marked like that at the start, and tests with such files compare the pixels.
- In Lean, the symbols of the first code are already there. That the C program finds the
  same ones follows from the statement about its tables and from Codewords.lean below, but
  only people have put these together.

People still have to read how these statements fit together, because each proof is about a
single function. The proof about valid codes counts the symbols with the same length. This
number is defined step by step along the list, and Lean proves that each list has such
numbers. No proof says yet that the loops put the pixels that these tables give to the
right places. Tests compare all of this with libwebp.

The definition of a codeword is in [vp8l-codes.h](../native/vp8l-codes.h). It says at
which number each codeword begins, if all sequences of 15 bits are numbers from 0
to 32767. Two comparisons show that this is the usual definition:

- [Codewords.lean](../native/proofs/Spec/Codewords.lean) has the same calculation. Lean proves for
  all lengths that it says the same as the trees which define a lossless WebP file: when a
  code is complete, and which codeword each symbol has.
- [codes.c](../native/test/codes.c) compares it, and the tables themselves, with the
  procedure in RFC 1951, for all codes with up to 6 symbols and for random ones with up
  to 2328.

The reader always finishes the table of a complete code whose codewords have up to 8 bits:
that is proven. Longer ones have second tables, and the reader refuses a code that has too
little room for them. The room is always enough, but that is no proof about the code:
[enough.mjs](../native/test/enough.mjs) calculates the largest size over all complete
codes, for each number of symbols that a file can have, and codes.c shows for each
of its codes that the tables take exactly the size of this calculation.

## Files that we write

A writer collects codes and other
numbers in a word of 64 bits, and moves complete bytes from there to the file. If
a number had a bit above its length, that would change the next one.

- [Lean proves](../native/proofs/Spec/WriterBatch.lean) that the file has the bits
  of all numbers in their order, wherever the writer moves bytes, if none has such
  a bit. This is also so if some of them are joined first.
- CBMC proves for each number that the DEFLATE and WebP writers add that it has no
  such bit, that the word has none above its end, and that there is room for it.
  The one writer without this proof is in the list below.
- DEFLATE has fast ways for four literals, up to three, pairs of literals, and a
  match. CBMC proves that each gives the same bits as [one code after the
  other](../native/proofs/memory/fast.h). It looks at one bit, which can be any.

The proofs have to refuse [mistakes in the
writers](../native/proofs/memory/planted/writers.mjs), such as a code that is left
out or two in the wrong order. These things are open:

- For JPEG it is proven that adding a number works if it has no bit above its
  length, and that four at once are the same as one after the other. The SIMD
  functions which make most numbers only make such ones, that is proven, too. For the
  rare ones, and for the way of all of them through memory to the place where they
  are added, it is only tested, whenever one is added.
- Lossless WebP pictures with many colors have a fast writer of their own for the pixels. It
  is only proven that it stays inside its memory. That its numbers are like that is
  tested, whenever one is added.
- That the statements for CBMC and those in Lean mean the same can only be seen by
  reading them side by side.

**New code that adds a value** has to show that nothing else changes:

- `put()`, `add_bits()`, `append_code()` and `append_bits()` need a value below 2^n, and room for
  n bits. If one of them is an argument, say in `needs()` how large it can be.
- For a value from a table, `needs()` says that all of it is right, for example with `CODES_RIGHT` or
  `ENTRIES_RIGHT` from [clean.h](../native/proofs/memory/clean.h). Read it with a small function like
  `code_at()`, which has "Proof: choose". Whoever fills the table promises the same.
- To add several codes at once, promise the same bits as one after the other, like
  `deflate_four()`, and add a mistake to `planted/writers.mjs`.
- JPEG values which SIMD code does not make are only tested: `native/test/run.sh` stops at each wrong one.
- Then run `prove.mjs --file FILE.c` and `planted.mjs FILE.c`. If a proof is slow, try "cases",
  "z3" or "no-tables".

## Tests

Except for GIF files, the header, modes and levels of lossy WebP files, the rows
of PNG files, deflate data, BMP files, and the blocks of baseline JPEG files, no
proof says that the parsers and the entropy coders understand a file in the right
way, and nothing here proves the libraries for AVIF and HEIC, the compilers and
V8. These tests cover them:

- [Checks of the C code](../native/test/) compare thousands of random files with
  the results of exact models and of [other
  libraries](../native/test/references.sh). Sanitizers stop at any wrong access
  and at undefined behavior. Many of the files are damaged.
- [The whole module](../native/test/module.mjs) converts pictures of every size
  up to 20 × 20 pixels, and animations, under the same sanitizers.
- [Valid files with unusual properties](../test/valid.test.mjs) have to convert,
  and so do files of the largest sizes.
- [Comparisons](../native/test/readers/) of files from random writers, ffmpeg
  and libvips: the package and the other programs have to show the same pixels,
  transparency and times.
