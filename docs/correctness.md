# What is proven, and what is tested

[API](api.md) · [Contributing](../CONTRIBUTING.md)

A valid image of a supported kind should always convert to a correct picture,
up to the [documented sizes](api.md#resource-bounds). Tests alone cannot show
that, because there are too many possible images. So a computer checks proofs
of the parts where a rare input could cause trouble. Tests cover the rest.

| Question | Answer |
| --- | --- |
| Do all steps accept the sizes that they get, without an overflow? | [Proven for all sizes](#sizes) |
| Is there enough memory for each accepted size? | [Proven for the common module](#memory), with two assumptions that are tested |
| Does the SIMD code compute what the formats prescribe? | [Proven for all samples](#arithmetic) for the readers, the resizers and the lossy WebP encoder, on the compiled code. [A list](simd.md) has the rest |
| Can a damaged file make the code read or write outside of its data? | [Proven to be impossible](#memory-safety) for BMP, animated PNG, EXIF data and SVG, tested for the rest |
| Does everything else work, such as the parsers and the entropy coders? | [Tested](#everything-else) against other decoders, also with damaged files |

`npm run test:native` checks the proofs and compares the C code with other
decoders. `npm test` and `npm run test:formats` test the whole package.

A computer can check a proof, but not whether it proves the right thing. What
people have to read for that is in these files, and the proofs themselves are in
others:

| File | What it has |
| --- | --- |
| [Rules.lean](../native/proofs/Rules.lean) | The definitions of the rules, which also become the code |
| [Claims.lean](../native/proofs/Claims.lean) | What is claimed about them, and what the code around them has to do |
| [Allocator.lean](../native/proofs/Allocator.lean) | What malloc does, as a program |
| [formulas.py](../native/test/formulas.py) | What the SIMD functions have to compute |
| [contracts.h](../native/contracts.h) | The words for promises about memory, which stand next to the functions |

## Sizes

[Rules.lean](../native/proofs/Rules.lean) defines which sources are accepted,
how large a result is, and how far a JPEG file is reduced while it is decoded.
The code in C and JavaScript is generated from these definitions. For every size of a source and every bounding box:

- The result fits into the box, is never larger than the source and has the
  same proportions, up to a pixel.
- The resizers accept whatever the readers pass on.
- No step leaves the range of its integer type, whatever a file claims.

## Memory

The common module can have 64 MiB of memory. These 67,108,864 bytes are for the
data of the program, its stack, and every block that the code gets from malloc,
with a copy of the file and the result. If a conversion can't have a block that
it needs, it ends with `LIMIT_EXCEEDED`. A proof in three steps says that this
never happens for sources up to the first column of
[the table](api.md#resource-bounds), whatever the size and the format of the
result:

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
measurements with files that need the most memory. A drawing can need any amount,
because each layer and each filter has its own pixels. The proof also says nothing
about Cloudflare's limits for CPU time and for the memory of a whole isolate.

## Arithmetic

The decoders and encoders work on up to 16 samples at once. They use
approximations and change the order of steps where that is faster.
[formulas.py](../native/test/formulas.py) has the plain formulas from the PNG
specification, libjpeg, RFC 6386 and the definition of an average.
[prove.py](../native/test/prove.py) executes the compiled functions with unknown
samples, and the solver [z3](https://github.com/Z3Prover/z3) shows that every
result equals its formula, whatever the samples are. Where a definition has real
numbers, [reals.py](../native/test/reals.py) proves how far away from them a
result can be.

| Format | What is proven |
| --- | --- |
| PNG | Whole rows of every kind of pixel: the five filters, palettes, hidden colors, and the conversion to 8 bits |
| JPEG | The inverse transform with all coefficients and quantization tables. Those for a reduced size are at most 0.95 away from the exact sum of cosines, unless it is far outside of what a sample can be. The interpolation of reduced colors, the conversion to RGB and gray, and black in CMYK files |
| Lossy WebP | The conversion to the colors of BT.601, at most 0.51 away from the exact number. The prediction of blocks in all modes and sizes, and the errors that decide between them. The transforms in both directions. The quantization, which moves no coefficient by more than half a step and the dead zone |
| Lossless WebP | The transforms in the simple way to write a file, the search for equal pixels, and indices that share a byte |
| GIF | Transparent pixels above other ones |
| Resizing | Averages of areas and of 2 × 2 pixels, and sums with the weights of any kernel. With transparency, the mean color of what is visible. Results are at most 0.501 away from the exact number, except averages of many rows, which round the weight or the product of each row. With 509 rows for 8 new ones, they are up to 1.85 away |

These runs have a few pixels each, since more of them only repeat the same
steps. A proof has to go each way at each branch, and it has to account for
every byte that the code reads or writes. The functions are compiled with the
options of the package, but in modules of their own. The tables with the weights
of the resizers come from floating point numbers, so [a
test](../native/test/weights.c) compares them with the kernels.

A mistake in the tool could hide one in the code. So there are checks for it:

- It has to refuse [wrong code and wrong formulas](../native/test/faults.py).
- [One test](../native/test/instructions.py) compares its idea of each
  instruction with plain definitions, and [another one](../native/test/terms.py)
  does that for each way to simplify a term.
- [V8 repeats the runs](../native/test/replay.mjs) with random samples, and
  every byte has to be the same.

Parts of the loops that read the codes of PNG and JPEG files are in assembly. The
sanitizers and the proofs about memory only see the C code next to it, and
[twins.py](../native/test/twins.py) proves that both do the same.

[A list of all functions with SIMD](simd.md) tells which ones have such a proof,
which ones are only tested, and how. It has to be complete.

## Memory safety

A function that reads a file has a `PROMISE` in the source: which arguments it
accepts, what it writes to, and what is true afterwards. The model checker
[CBMC](https://github.com/diffblue/cbmc) proves for all such arguments, so for
files of any content, that

- every read and write stays within its data,
- no signed integer overflows, and
- each loop ends.

Sizes have 32 bits in the proofs, as in WebAssembly, so a product that wraps
around there can't hide. [prove.mjs](../native/proofs/memory/prove.mjs) proves all
functions with a promise. A proof looks at one of them, and calls in it count
as if they did anything that their own promise allows. The SIMD instructions, the libraries and the decoder for the
frames of an animation are part of what the proofs trust: they have [simple
models](../native/proofs/memory/).

This covers the readers for [BMP](../native/bmp.c), [animated
PNG](../native/apng.c) and [EXIF data](../native/exif.c), and the whole [SVG
renderer](../native/svg/). Pictures inside of an SVG file go to the reader for
their own format. It is a statement about the C code, not about the compiled
module.

An SVG file can ask for a lot of work with few bytes. So everything that draws
has [a price](../native/svg/work.h), and a file whose sum gets too high is
refused after a few seconds. [Tests](../test/svg-limits.test.mjs) do that with
the released module, and also nest elements of all kinds as deep as possible:
at least a third of the stack is still free then.

## Everything else

There are no other proofs for the parsers, the entropy coders, the libraries, the
compilers and V8. These tests cover them:

- [Checks of the C code](../native/test/) compare thousands of random files with
  the results of exact models, libjpeg-turbo, libpng, zlib-ng and libwebp.
  Sanitizers stop at any wrong access and at undefined behavior. Many of the
  files are damaged.
- [The whole module](../native/test/module.mjs) converts pictures of every size
  up to 20 × 20 pixels, and animations, under the same sanitizers.
- [Valid files with unusual properties](../test/valid.test.mjs) have to convert,
  and so do files of the largest sizes.
- [Comparisons](../native/test/readers/) of files from random writers, ffmpeg
  and libvips: the package and the other programs have to show the same pixels,
  transparency and times.
