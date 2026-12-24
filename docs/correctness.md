# What is proven, and what is tested

[API](api.md) · [Contributing](../CONTRIBUTING.md)

A valid image of a supported kind should always convert to a correct picture,
up to the [documented sizes](api.md#resource-bounds). Tests alone cannot show
that, because there are too many possible images. So a computer checks proofs
of the parts where a rare input could cause trouble. Tests cover the rest.

| Question | Answer |
| --- | --- |
| Do all steps accept the sizes that they get, without an overflow? | [Proven for all sizes](#sizes) |
| Is there enough memory for each accepted size? | [Proven for the common formats](#memory), with two assumptions that are tested |
| Does the SIMD code compute what the formats prescribe? | [Proven for all samples](#arithmetic), on the compiled code |
| Can a damaged file make the code read or write outside of its data? | [Proven to be impossible](#memory-safety) for BMP, animated PNG and EXIF data, tested for the rest |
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
| [formulas.py](../native/test/formulas.py) | What the SIMD functions have to compute |
| [contracts.h](../native/contracts.h) | The words for promises about memory, which stand next to the functions |

## Sizes

[Rules.lean](../native/proofs/Rules.lean) defines which sources are accepted,
how large a result is, how far a JPEG file is reduced while it is decoded, and
where the JPEG writer keeps its data. The code in C and JavaScript is generated
from these definitions. For every size of a source and every bounding box:

- The result fits into the box, is never larger than the source and has the
  same proportions, up to a pixel.
- The resizers accept whatever the readers pass on.
- No step leaves the range of its integer type, whatever a file claims.
- The JPEG writer reuses the memory of the pixels. It never overwrites one
  that it still needs.

## Memory

The common module can have 64 MiB of memory. There is a proof in three steps
that no request for memory fails:

1. **The allocator.** A plan tells how much a conversion requests in each of
   its parts. Then its blocks never reach further than the plan says,
   wherever malloc puts them.
2. **The plans.** There is a formula for each kind of conversion, with the
   size of the file, of the picture and of the result.
3. **The sums.** No plan needs more than 64 MiB, for any size up to those in
   the first column of [the table](api.md#resource-bounds).

This relies on two assumptions, and [a test](../test/memory.test.mjs) checks
both. malloc has to reuse gaps as described there. And the code must not
request more than its plan. For this, conversions close to the limits run in a
module that has exactly as much memory as the plan says. The test also knows
how much some conversions need, so it notices code that requests more.

Pictures that are hard to compress can need more than that at first. Then
Kotsubu starts again in a new instance and writes the file in a simpler way.
Such a WebP file is lossless and larger than usual.

There are two limits for the size of a file. A result of an animation can have
12 MiB. And the proof covers JPEG results up to 25,000,000 bytes. Random noise
at the largest size and Q100 takes 19.4 million.

The modules for AVIF and HEIC and the readers for APNG and BMP have no such
proof. Their limits follow from measurements with files that need the most memory. The proof also
says nothing about Cloudflare's limits for CPU time and for the memory of a
whole isolate.

## Arithmetic

The decoders and encoders work on up to 16 samples at once. They use
approximations and change the order of steps where that is faster.
[formulas.py](../native/test/formulas.py) has the plain formulas from the PNG
specification, libjpeg and RFC 6386. [prove.py](../native/test/prove.py) executes
the compiled functions with unknown samples, and the solver
[z3](https://github.com/Z3Prover/z3) shows that every result equals its formula,
whatever the samples are.

| Format | What is proven |
| --- | --- |
| PNG | All five filters, for RGB and RGBA |
| JPEG | The inverse transform with all coefficients and quantization tables, the interpolation of reduced colors, the conversion to RGB, and black in CMYK files |
| Lossy WebP | The prediction of blocks in all modes and sizes, both inverse transforms, and the conversion from the range of samples in JPEG, which is at most 0.502 away from the exact number |
| Lossless WebP | The transforms in the simple way to write a file |
| Resizing | The average of 2 × 2 pixels |

These runs have a few pixels each, since more of them only repeat the same
steps. The functions are compiled with the options of the package, but in
modules of their own. To check the tool itself, [another
test](../native/test/replay.mjs) repeats the runs with random samples in V8 and
compares every byte.

## Memory safety

A function that reads a file has a `PROMISE` in the source: which arguments it
accepts, what it writes to, and what is true afterwards. The model checker
[CBMC](https://github.com/diffblue/cbmc) proves for all such arguments, so for
files of any content, that

- every read and write stays within its data,
- no signed integer overflows, and
- each loop ends.

Sizes have 32 bits in the proofs, as in WebAssembly, so a product that wraps
around there can't hide. [prove.py](../native/proofs/memory/prove.py) proves all
functions with a promise. A proof looks at one of them, and calls in it count
as if they did anything that their own promise allows. The SIMD instructions, the libraries and the decoder for the
frames of an animation are part of what the proofs trust: they have [simple
models](../native/proofs/memory/).

This covers the readers for [BMP](../native/bmp.c), [animated
PNG](../native/apng.c) and [EXIF data](../native/exif.c), and those parts of the
[SVG renderer](../native/svg/) that read numbers and paths and compute areas. It
is a statement about the C code, not about the compiled module.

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
- [Another test](../test/formats.py) compares the pixels, transparency and
  timing of files from other encoders with Pillow.
