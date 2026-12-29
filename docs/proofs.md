# The proofs in detail

[What is proven](correctness.md) · [Every SIMD function](simd.md) · [Contributing](../CONTRIBUTING.md#changes-to-proven-code)

This page is for people who read or change the proofs. It says how they fit
together, what each one covers, and where a mistake could still hide.

Everything here is about [version 0.4.1](correctness.md#which-code-the-proofs-are-about). That
page also names the functions that changed later and have no new proof.

## How they fit together

A definition of a format reads a file bit by bit, and keeps lists of what it finds.
Our readers take many bits at once, look them up in tables, and write into buffers.
We compare them through a smaller program in between, which does one thing after the
other, but with places in memory like the reader.

| Step | Tool | Where |
| --- | --- | --- |
| The program gives what the definition says | Lean | [Spec/](../native/proofs/Spec/) |
| The program in C is the one in Lean | [lean.mjs](../native/proofs/memory/lean.mjs) translates it, and Lean compares both | `*Same.lean` and `*Followed.lean` in [Spec/](../native/proofs/Spec/) |
| The reader has the same numbers as the program in C, at each step that we compare | CBMC | [native/proofs/memory/](../native/proofs/memory/), next to the promises of the functions |
| A function with loops and tables, but without SIMD, does what a theorem says | [lean.mjs](../native/proofs/memory/lean.mjs) translates the function itself, and Lean proves the theorem | [WriterMade.lean](../native/proofs/Spec/WriterMade.lean) |
| The compiled functions with SIMD give what a formula says | z3 | [formulas.mjs](../native/test/formulas.mjs) |

CBMC follows one byte, one pixel or one entry of a table, which can be any. So what
it proves is true for all of them. Only the steps of the program may change the
program's numbers.

The programs for deflate data and for the blocks of JPEG files have no translation.
There, tests compare the version in C with the one in Lean:
[deflate.mjs](../native/test/readers/deflate.mjs) and
[squares.mjs](../native/test/readers/squares.mjs).

[JpegLimitsFit.lean](../native/proofs/Spec/JpegLimitsFit.lean) calculates what a square
of a JPEG file loses at most, for every quality. For that, each wave has a limit.
[jpeg-limits.mjs](../native/test/readers/jpeg-limits.mjs) compares these limits with those of
the writer, and tries the division by the steps with all numbers that there are. How
precise the transform before it is, is proven for all pixels (`jpeg_strengths` in
[formulas.mjs](../native/test/formulas.mjs)). [JpegSquares.lean](../native/proofs/Spec/JpegSquares.lean)
goes from the waves to the 64 values that a decoder shows. Nothing is proven yet about
squares that the edge of the picture cuts.

The writer lets some white and black samples get brighter than white or darker than
black, and looks at each such square itself. [JpegPushed.lean](../native/proofs/Spec/JpegPushed.lean)
proves that its answer is enough if its numbers are precise. That they are is proven for
the compiled code (`jpeg_behind`, `jpeg_values` and `jpeg_losses` in formulas.mjs), one
step at a time. That the steps belong together is only tested: jpeg-limits.mjs calculates
many squares again that the writer took, with exact waves.

A prover can't tell whether a statement says the right thing. For that, people have
to read these files:

| File | What it has |
| --- | --- |
| [Contract.lean](../native/proofs/Spec/Contract.lean), [Results.lean](../native/proofs/Spec/Results.lean) | What the package promises, and all rules for a right result |
| [Spec/](../native/proofs/Spec/) | What is in a file of each format. [Strict.lean](../native/proofs/Spec/Strict.lean) has the rules for files that we write |
| [Rules.lean](../native/proofs/Rules.lean), [Claims.lean](../native/proofs/Claims.lean) | The rules for sizes and memory, and what is claimed about them. The code for sizes is generated from these rules |
| [Allocator.lean](../native/proofs/Allocator.lean) | What malloc does, as a program |
| [contracts.h](../native/contracts.h) | The words for the promises of C functions |
| [formulas.mjs](../native/test/formulas.mjs) | What the functions with SIMD have to compute |
| [never.mjs](../native/test/never.mjs) | Ways through their code that no proof goes, and why |

## Where an error keeps the contract

[`always`](../native/proofs/Spec/Contract.lean) says for which valid files only a right
result keeps the contract. They have to pass
[`Job.sure`](../native/proofs/Spec/Limits.lean). For all others, `LIMIT_EXCEEDED` keeps
it, too:

- Files and results above the [guaranteed limits](api.md#resource-bounds).
- All TIFF, AVIF, HEIC and SVG files. The limits for the first three depend on how a file
  is made, and the contract has no definition of that. For TIFF, there is still [a plan of
  the memory](correctness.md#memory). An SVG file can need any amount.
- Animations whose file could have more than 12 MiB in the worst case. This counts each
  frame as a whole picture that doesn't get smaller, with 4 bytes for each pixel and 128
  more in WebP. So four frames with 1024 × 1024 pixels are too many, even if their file
  would be tiny.

## Readers

Every statement here is about files that the definition can read. **Open** means that
no proof covers it, and only tests do. For most of the open points, we know a wrong
version of the code that all proofs accept.

Lossy files store a square of samples as numbers for waves. The code calls these numbers
coefficients in JPEG files, and levels in WebP files.

### GIF

- Lean: [`fromFile`](../native/proofs/Spec/GifPlacesProof.lean) for the size, the
  frames, the times and the plays, [`toScreen`](../native/proofs/Spec/GifPlacesProof.lean)
  for the pixels, [`statement`](../native/proofs/Spec/LzwPlaces.lean) for the
  codes, and [`counted`](../native/proofs/Spec/GifCounted.lean) for the pixels that
  all frames count together.
- CBMC: [blocks](../native/proofs/memory/gif.h),
  [codes](../native/proofs/memory/lzw.h) and
  [pixels](../native/proofs/memory/gif-canvas.h). Each pixel that differs from the
  frame before has a mark, and the writer relies on that. Other pixels can have
  one, too.
- A canvas for lossy animations has a number for each color, with its brightness and its two
  color parts. `video_color()` makes one, and `video_colors()` four at once. CBMC proves that both
  give the same number for every color, that no part is negative or too large, and that no opaque color
  gets the number 0, which stands for a transparent pixel. How near the number is to the exact
  color isn't part of this.
- From one call to the next, a conversion keeps its state. The first call makes a right one, and each step
  has to leave a right one behind, also after an error.
- The reader refuses a file with at least one image only if a request for memory fails,
  or if one of these is above the [limits](api.md#resource-bounds): the sides, the pixels
  of the canvas or the result, the number of frames, or the pixels of all frames
  together. An image without pixels counts like one with a single pixel.
- **Open:** the writer of an animation may say that its file is too large, without a
  reason.

### BMP

- Lean: [`complete`](../native/proofs/Spec/BmpSameRows.lean), for files up to 8 MiB
  with sides up to 8,192 and 4,194,304 pixels. CBMC: the assertions in
  [bitmap.h](../native/proofs/memory/bitmap.h). The reader has to accept each of
  these files. Then `read_bmp()` in [codecs.c](../native/codecs.c) can only fail because
  of a lack of memory or the size of the result.
- Pixels that no run has, and indices behind the end of the palette, are black. The
  color behind a fully transparent pixel doesn't count.

### PNG

- **Whole files.** Lean: [`statement`](../native/proofs/Spec/PngRunsProof.lean). It is about
  each file with one picture that the definition accepts, of up to 8 MiB, with sides up to
  8,192 and 12,000,000 pixels. All requests for memory succeed, and the result is one that
  `dimensions_limit()` allows. [`next`](../native/proofs/Spec/PngRuns.lean) has everything
  that the reader can do at some moment. Whatever it chooses, it can always go on, it
  comes to an end, and then it has not refused the file. The size and the orientation are right, each
  row is there once and in its order, and each pixel is the nearest one. If the reader says
  that no pixel is transparent, none is.
- **This guarantee has a condition:** the code has to do what `next` says. CBMC proves
  each step of it, and [a table](../native/proofs/Spec/PngRuns.lean) names the promise or the
  assertion for each one. But only people can see that this table is right and complete.
- **Chunks in front of the image data.** Lean:
  [`info_statement`](../native/proofs/Spec/PngInfo.lean) and
  [`learned_shows`](../native/proofs/Spec/PngInfoSame.lean). CBMC compares the
  reader with [png-info.h](../native/proofs/memory/png-info.h), and proves which
  chunks it refuses. An animation goes on to another reader.
- **Compressed data.** The chunks give the stream of the definition
  ([`from_file`](../native/proofs/Spec/PngOffered.lean),
  [`from_stream`](../native/proofs/Spec/PngInflated.lean)). CBMC proves that each
  call of `zlib_read()` gets the next part or the same one again, and that the window
  has the last 32 KiB. The decompressor only waits for the next part if it can't go on
  without that, or if the next chunk has more data. So the end of the data is always read.
- **Color profiles.** The reader looks at the profile of each file that has one. Only gray
  files without a gamma don't need it. Then it has the bytes of the stream,
  and decides as the definition does whether the profile counts
  ([`profile_kept`](../native/proofs/Spec/PngProfileSame.lean)). A profile that counts replaces
  the gamma, also if the result [leaves it out](#writers).
- **Rows.** [`complete`](../native/proofs/Spec/PngSame.lean): when the reader says
  that it has all rows, each pixel was made once, from the right filter, bytes and
  row above. The reader never waits for data that it has
  ([`never_waits`](../native/proofs/Spec/PngReading.lean)). CBMC checks each step with
  [png-says.h](../native/proofs/memory/png-says.h).
- **The pixels of a row.** CBMC proves for each loop over a row that any byte of its
  result is what [png-row.h](../native/proofs/memory/png-row.h) says: the byte in the
  file, and what the filter gives for the ones to the left, above, and above to the
  left. That includes the ways that restore two or four rows at once, also if each has
  another filter, or copy the row above. For any color of a pixel, it proves which sample or which entry of the palette
  that is. Lean: these formulas are those of the definition
  ([`restored_byte`](../native/proofs/Spec/PngRowSame.lean),
  [`painted`](../native/proofs/Spec/PngRowSame.lean),
  [`looked_up`](../native/proofs/Spec/PngRowSame.lean)).
- **The table for a gamma** is taken as given. The reader calculates it with `pow()`.
  [A test](../native/test/readers/png.mjs) compares all entries with the definition for the
  gammas 1/2.2 and 1.0, and for the smallest and the largest one that the reader uses. With an
  sRGB chunk, the reader ignores the gamma.
- **The orientation and the end of the file.** Lean:
  [`ends_statement`](../native/proofs/Spec/PngEndsSame.lean), for files up to 8 MiB. If the
  image data has all rows, the reader finds no reason to refuse a chunk, and gets to the
  last one. The orientation is that of the definition, whether its chunk comes before or
  behind the image data. CBMC compares each step with
  [exif-says.h](../native/proofs/memory/exif-says.h) and
  [png-info.h](../native/proofs/memory/png-info.h), and Lean shows that these are the steps
  of the statement ([`turn_said`](../native/proofs/Spec/ExifSame.lean),
  [`answer_said`](../native/proofs/Spec/ExifSame.lean)).
- **Not a part of this:** a change of the size, turning the picture, and the frames of an
  animation.
- **Refused files.** CBMC proves that the reader only refuses a file for one of these
  reasons: a chunk in front of the image data has a mistake, or the file is an animation.
  The picture or the result is above the [limits](api.md#resource-bounds), or a request for
  memory fails. A chunk has more than 8 MiB. The decompressor finds a mistake or an end
  before the last row. The file ends before its last chunk, or other chunks begin before the
  image data is complete.

### Deflate data

- Lean: [`statement`](../native/proofs/Spec/DeflatePlaces.lean) and
  [`calls_statement`](../native/proofs/Spec/StreamCalls.lean). CBMC:
  [zlib-says.h](../native/zlib-says.h).
- The caller has to keep the last 32 KiB of the output, or all of it if it's shorter,
  and to give the same part of the data again until the reader asks for the next one.
  The PNG reader is proven to do that. The TIFF reader isn't.
- The proof looks at bytes below 2 GiB, in the data and in the output. It follows one
  stream at a time. If two conversions take turns with unfinished streams, it says
  nothing. Nobody looks at the checksum at the end.
- The reader refuses a right stream only if a table needs more entries than it has room
  for. Each table for long codewords has as many bits as its longest one needs, and
  [enough.mjs](../native/test/enough.mjs) calculates that no code of the format has too
  many of them. So this never happens, but no proof joins these two parts.
- At the end, the caller learns how many bytes are left behind the last block. That is the
  number of the definition.

### JPEG

These proofs are about baseline scans with 8 bits.

- **Codes.** [`codes`](../native/proofs/Spec/JpegPlaces.lean): the next 16 bits are
  enough to find each code. CBMC proves that every entry of [the
  tables](../native/jpeg-bits.h) says the same, also one that passes several waves.
- **Blocks.** [`squares`](../native/proofs/Spec/JpegPlaces.lean): a block ends at the
  right bit, with the waves of the definition. CBMC compares [the
  reader](../native/jpeg-reader.c) with
  [jpeg-squares.h](../native/proofs/memory/jpeg-squares.h), for the full size, a half, a
  quarter, an eighth, and for means alone. The first wave of a block is stored as the
  difference to the block before. The reader adds it to the number that it has for this
  component, and leaves those of the others as they are.
- **Places.** [`places_right`](../native/proofs/Spec/JpegWaves.lean): a [table for the
  proofs](../native/proofs/memory/jpeg-waves.h) has the zigzag order of the definition.
  CBMC proves that the reader's tables say the same, for all four sizes.
- **Bytes of a scan.** [`says_right`](../native/proofs/Spec/JpegScanSame.lean): the zero
  behind each byte 255 is gone, and markers are found. CBMC and z3 compare this with
  [both ways to copy the data](../native/proofs/memory/jpeg-scan.h). The loops for several
  places keep a list of the markers. Each one gets into it, and none leaves it before it
  was passed.
- **Several places at once.** For large scans, [these loops](../native/jpeg-lanes.h) use
  [tables of their own](../native/jpeg-steps.h). An entry can have several codes with
  their values, and CBMC and z3 prove that it says the same as these codes one after the
  other. They also compare a loop with
  [jpeg-squares.h](../native/proofs/memory/jpeg-squares.h). If it begins at the start of a
  block, with the right tables, it's at the same bit and wave after each of its 48 rounds,
  or it gives up. A block with all 64 waves has no code for its end. There, the loop can
  go too far, and then it reads the block again code by code. Each place writes only into its
  own part of the lists, and never over what it has found, unless it has lost its way and
  throws all of it away.
- **Progressive files.** CBMC proves that an entry of [their tables](../native/jpeg-scans.h) gives
  the same as its codes, one after the other.
- **One color for 2 × 2 pixels.** If the color of each pixel was asked for, the reader can still
  change to this. CBMC proves that it only does so if the file has brightness and two colors with
  at most 8 bits, each color has at most one sample for 2 × 2 pixels, the picture keeps its size, and
  `colors` is `"auto"`. The writer always learns about it. The same goes for JPEG data in a TIFF
  file. This says nothing about the colors themselves.
- **No valid file is refused** for its scan by a program that goes from block to block
  ([`scans_valid`](../native/proofs/Spec/JpegValid.lean)). Nothing compares the reader with this
  program yet.
- **Open:**
  - The codes and the steps in memory have to be those of the file.
  - A restart marker has to set the numbers for the first waves back to 0.
  - A segment has to begin without any bits that are left from before.
  - The choice of the tables, the order of the blocks, and all else about progressive files.
  - For several places at once: that each part of a scan gets its tables, that the blocks
    are put together in the right order, and that each value gets to its place.

### Lossy WebP

- **Header and modes.** [`headers_and_modes`](../native/proofs/Spec/Vp8HeadersAndModes.lean),
  with [`header_same`](../native/proofs/Spec/Vp8SameHeader.lean),
  [`follows_modes`](../native/proofs/Spec/Vp8SameModes.lean) and
  [`follows_row`](../native/proofs/Spec/Vp8SameModeRows.lean) for the programs in C.
- **Levels.** [`macroblocks_right`](../native/proofs/Spec/Vp8Places.lean) and
  [`levelRows_right`](../native/proofs/Spec/Vp8LevelRows.lean), with
  [`follows`](../native/proofs/Spec/Vp8Same.lean) and
  [`follows_next`](../native/proofs/Spec/Vp8SameRows.lean). z3 proves the tables, from
  `lossy_bool` to `lossy_token`. CBMC proves the loops around them, in `VP8_MEANS()`.
- **Samples.** [`rows_right`](../native/proofs/Spec/Vp8DrawnFrom.lean): if all conditions
  in `Shown` are true, each sample in a finished row is the one of the definition. The
  definition draws a whole frame and smooths it afterwards. Our reader draws and smooths
  a few rows at a time. [`smoothed_together`](../native/proofs/Spec/Vp8Smoothed.lean) and
  [`sides_right`](../native/proofs/Spec/Vp8Sides.lean) say why that is the same.
  [`some_run`](../native/proofs/Spec/Vp8DrawnSome.lean) shows that the conditions don't
  contradict each other.
- **The conditions.** z3 proves what the functions for drawing and smoothing do with
  their arguments: `lossy_small`, `lossy_small_block`, `lossy_drawn`, `lossy_placed`, and
  `lossy_seam` for the limits, which are others at the edges between macroblocks than inside.
  CBMC looks at the arguments in [samples.c](../native/vp8/samples.c). If the filter is
  on, inner edges are smoothed in a macroblock with small predictions or with levels.
- **Samples around a macroblock.** [vp8-samples.h](../native/proofs/memory/vp8-samples.h)
  says which ones a prediction gets. Lean compares this with the definition
  ([`sides_followed`](../native/proofs/Spec/Vp8DrawnAround.lean)), and the places in
  memory, too ([`place_right`](../native/proofs/Spec/Vp8DrawnAround.lean)), also after
  rows have moved ([`kept_right`](../native/proofs/Spec/Vp8DrawnAround.lean)).
- **From one function to the next.** The levels of a macroblock are read with the segment
  that the file has for it. What the transforms make of them is still the same when it's
  added to the prediction. A row goes on with the state in which the last one in its
  partition stopped. Each macroblock of a row is drawn once and put into the picture once,
  from the left to the right, and nothing else but moving rows changes a sample there. For
  that, the programs in [vp8.h](../native/proofs/memory/vp8.h) and
  [vp8-samples.h](../native/proofs/memory/vp8-samples.h) calculate each value from what they
  know, and the function that uses it has to get this one. They never take over a value of
  the reader that no proof compares. Samples are the exception, because z3 looks at these:
  the program notes them where the function that z3 has proven ends.
- **All rows.** [`every_row`](../native/proofs/Spec/Vp8DrawnRows.lean): the rows that the
  reader gives away leave none out.
- **Mistakes.** The proofs refuse [mistakes in the
  code](../native/proofs/memory/planted/vp8-levels.mjs), also [between two
  functions](../native/proofs/memory/planted/vp8-drawing.mjs) and [in what z3 looks
  at](../native/proofs/memory/planted/vp8-compiled.mjs).
- **Open:**
  - A condition in Lean and the promise or formula that is named next to it are in
    different languages. Only a reader can see that they say the same.
  - z3 looks at `put_smoothed()` for two distances between rows, 40 and 1234 bytes. For all
    others, CBMC only proves which rows it writes to.

### Lossless WebP

A code has a length for each symbol, and everything else follows from these lengths.

- **Codes.** [`always_agree`](../native/proofs/Spec/Codewords.lean): our calculation of the
  codes is the one with trees in the definition. [`follows`](../native/proofs/Spec/Vp8lSame.lean):
  the program that reads the lengths gets those of the definition.
- **Tables.** CBMC proves for each complete code and any 15 bits that a finished table
  leads to the right symbol and length ([vp8l-codes.h](../native/vp8l-codes.h)). Entries
  that give several symbols at once say the same as one look-up after the other. So
  does the table for near pixels, for each width.
- **Look-ups.** Whenever a loop looks into these tables, it finds the codewords that the
  file has at this bit, in the codes for this tile. The next look-up begins right behind
  them. That holds for each part of a color, for lengths and distances, and for places in
  the color cache ([vp8l-symbols.c](../native/vp8l-symbols.c)).
- **Damaged codes.** The reader refuses a code only if its lengths are no complete code,
  if they or their limit go beyond the alphabet, if a short form has no symbol of the
  alphabet, or if the data ends before the code does.
- **Copies.** A pixel that is still needed stays as it is when rows move in memory. Each
  function that copies gives every pixel the color that the distance leads to, also if
  the copy has just written that one itself. In the loops, the distance and the extra bits
  of the length are those behind the codeword.
- **Tiles.** Each tile of a picture can have other codes. The reader takes the tables of
  the tile that the next pixel is in, wherever the last copy has ended
  ([vp8l-symbols.h](../native/vp8l-symbols.h)).
- **Small pictures.** Some pictures in a file only say how to read the large one: which
  codes each tile has, what the transforms do, and the list of colors. Next to the function
  that reads them, a program takes one codeword after the other
  ([vp8l-follow.h](../native/proofs/memory/vp8l-follow.h)). CBMC proves that both have the
  same pixels and the same color cache, and end at the same bit.
  [`told_picture`](../native/proofs/Spec/Vp8lReads.lean): if the file is valid, these are
  the pixels of the definition.
- **Pictures with only green.** The same program also runs next to the loop for large
  pictures whose other parts have a single value each, without a color cache
  ([vp8l-loops.h](../native/proofs/memory/vp8l-loops.h)). Most planes with transparency are
  like that. The reader can put the levels of a table into the codes there, instead of their
  numbers. [`leveled_picture`](../native/proofs/Spec/Vp8lReplaced.lean): that gives the
  same picture, and ends at the same bit. With a color cache, nothing is proven about this.
- **Opaque pictures.** [`readImageStream_opaque`](../native/proofs/Spec/Vp8lOpaque.lean)
  says from which codes it follows that all pixels are opaque. Otherwise the reader
  looks at the pixels.
- **Open:**
  - That the loops for other large pictures, with a color cache or with whole colors, write
    what the codewords say: each part of a color to its pixel, and the copies with these numbers.
  - That nobody changes a large picture between two calls that read some of its rows.
  - That a row of tiles never needs more tables than there are places.
  - That a code is the same when it's read again.
  - That the fast loops stop at a place in the color cache that nobody has written.
  - The reader may refuse a table whose codes have more than 8 bits.
    [enough.mjs](../native/test/enough.mjs) calculates that these have enough room.

### Animated WebP and PNG files

- Lean: `counted` for [WebP](../native/proofs/Spec/WebpCounted.lean) and
  [PNG](../native/proofs/Spec/ApngCounted.lean). The canvas has the right size, the
  number of frames is right, and each frame has the right place. Each one counts once
  for the [limits](api.md#resource-bounds), with the [same
  code](../native/frame-sum.h) as in a GIF file. So no file is refused for the pixels
  of its frames if they are within the limits.
- CBMC: the steps from chunk to chunk, in
  [webp-walk.h](../native/proofs/memory/webp-walk.h) and
  [apng-walk.h](../native/proofs/memory/apng-walk.h).
- **Open:** the reader may call a frame damaged without a reason. Then the whole
  conversion fails. The time of a frame, and what drawing it does to the canvas, are
  only tested.

## What only people can check

No tool compares the statements of two provers. These links need a reader:

- The macros around the calls in our readers say which step of the program a call
  stands for, for example [png-rows.h](../native/proofs/memory/png-rows.h).
- A promise in C, a formula and a condition in Lean mean the same, where one names the
  other. For lossy WebP, that is the list in `Shown`.
- For the pictures in lossless WebP files, somebody has written two things again in Lean:
  what [vp8l-picture.h](../native/vp8l-picture.h) promises about the reader
  (`SMALL_FOLLOWED` and `PICTURE_FOLLOWED` there, `Told` in
  [Vp8lReads.lean](../native/proofs/Spec/Vp8lReads.lean)), and what the reader tells the
  program at each step (`follow_entry()` in
  [vp8l-follow.h](../native/proofs/memory/vp8l-follow.h), `step` in
  [Vp8lSteps.lean](../native/proofs/Spec/Vp8lSteps.lean)).
- Three C functions write a lossless WebP file with a table of colors, one after the other:
  `write_index_head()` in [vp8l.c](../native/vp8l.c), and `write_index_start()` and
  `write_last_items()` in [vp8l-any.c](../native/vp8l-any.c). The theorem `table_file` takes
  as given that each of them gets what the one before has written, and that these bytes stay
  the same when the file moves in memory. `write_indices()` and `write_with_care()` do that.
  In the same way, `frame_lossless` relies on `parse_colors()`, `vp8l_colors()` and
  `append_tokens()`, which find the tokens of a frame in a copy without what is between its
  rows, sort its colors, and write both. It also takes as given that the file only says it
  has no transparency if that is so.
- [WriterHold.lean](../native/proofs/Spec/WriterHold.lean) has the same eight bytes as
  `hold` in [webp.c](../native/webp.c).
- The program there reads the codewords in `codewords[]` of
  [vp8l-codes.h](../native/vp8l-codes.h). One proof says that the lengths of these codes
  are those of the definition, and another one that the tables follow from the lengths. No
  statement puts both together.
- A function in the proofs of CBMC is the one with the same name in those of z3. Their
  arguments are the only link.
- `put_smoothed()` does the same for all widths. z3 looks at rows that are 40 and 1234
  bytes apart. For other widths, CBMC proves which rows it changes, but not which
  columns.
- The callers keep the bytes of a file as they are while it arrives in pieces.
- The pieces of the output in memory are the list in [Pieces.lean](../native/proofs/Pieces.lean).
- Our tools: the translation of C to Lean, the calculation with unknown numbers, and the
  search for all functions that need a proof.

## Arithmetic

[prove.mjs](../native/test/prove.mjs) executes a compiled function with unknown
samples, and z3 compares each result with its formula. Each proof has a few sizes and
settings. Together, those of a function should go each way at each branch.
[never.mjs](../native/test/never.mjs) has the exceptions, with a reason for each: ways that
nothing can go, and ways that only tests look at.

The proofs fail if they leave out a way that isn't in this list, or if they go one that is.

| Format | What is proven | Largest error |
| --- | --- | --- |
| PNG | Reading: all five filters for every kind of pixel, palettes, transparent colors, 8 bits from 16. Writing: the filters, joining indices, checksums. Most tables for gamma are only tested | None |
| JPEG | Reading: the full transform with all coefficients and steps, the reduced ones, larger colors, and the conversion to RGB. Coefficients that are too strong for the reduced ones take another way, which is only tested. Writing: the conversion to planes, the transform, and the levels for three examples of tables. Where neighbouring colors are very different: the colors of 2 × 2 pixels, and the numbers of which the brightness is made. A plain model tests the rest of that | Reduced transforms: less than 1 level away from the sum of cosines. The one to 6 × 6 samples, which only `effort: "fast"` uses: at most 2.03 |
| Lossy WebP | Reading: predictions, transforms, smoothing, the conversion to RGB. Writing: the conversion of opaque pixels, predictions, transforms, the steps for every quality, also those for photos, and the rounding of levels. Where neighbouring colors are very different: the colors of 2 × 2 pixels, and the numbers of which the brightness is made. A plain model tests the rest of that | To RGB: 0.54. From RGB: 0.51 |
| Lossless WebP | Reading: all 14 predictions, indices that share a byte. Writing: the differences for predictions and between colors, and comparisons of pixels | None |
| GIF | Drawing above a picture, and restoring what was there | None |
| Resizing | Averages of areas and of 2 × 2 pixels, and sums with weights. For areas, [Lean](../native/proofs/Spec/AreaWeights.lean) proves which rows and columns a new pixel gets, and that their weights are never negative and never all 0. That the weights are as large as the shares of the area is only tested | In the sizes that we looked at, opaque pixels: 0.5001. One size, 509 rows for 8, has 1.85. Others: 0.52 for the opacity, 0.6 for the colors |

An error is the distance to the exact number, in levels of 255. If a definition has cosines
or other real numbers, [reals.mjs](../native/test/reals.mjs) proves how far away a result can
be.

[definitions.mjs](../native/test/definitions.mjs) compares some formulas with the
definitions in Lean: predictions, transforms, smoothing, edges and neighbours of lossy
WebP, predictions and color transform of lossless WebP, and the filters of PNG.
[Terms.lean](../native/proofs/Spec/Terms.lean) turns these definitions into plain sums
and shifts for that. The conversion of lossy WebP to RGB isn't among them.

These checks look for mistakes in our tools:

- [faults.mjs](../native/test/faults.mjs) has wrong code and wrong formulas, which have
  to be refused.
- [instructions.mjs](../native/test/instructions.mjs) compares each instruction with a
  plain definition, [terms.mjs](../native/test/terms.mjs) each way to simplify a term,
  and [ranges.mjs](../native/test/ranges.mjs) what is known about the range of small
  numbers.
- [replay.mjs](../native/test/replay.mjs) repeats runs in V8 with random samples. The
  results and the memory have to be the same, except for the stack and for bytes that no
  formula says anything about.
- z3 can't see that the code takes one value for another if both are the same in the proof,
  like a width that is also the distance between rows. So the proofs give them different
  numbers, and have to refuse [code that mixes them
  up](../native/proofs/memory/planted/compiled.mjs).

## Memory safety

- Sizes have 32 bits in these proofs, as in WebAssembly. So a product that wraps around
  has its wrong value there, too.
- CBMC unrolls loops with a fixed number of rounds. All others name a number that gets
  smaller in each round and never falls below 0.
- [unproven.txt](../native/proofs/memory/unproven.txt) has a line `trusted` for promises
  without a proof, one for functions that only z3 looks at, and one for functions that
  need more than their callers in other files can see. For the last ones, all functions
  of their file prove that they leave it like this.
- [The models](../native/proofs/memory/) of the C library and of the SIMD instructions
  are plain C code. [simd.sh](../native/test/simd.sh) compares the instructions with the
  real ones.
- The sanitizers and CBMC see the C code next to each piece of assembly.
  [twins.mjs](../native/test/twins.mjs) proves that both do the same.

The promises of four functions in [output.h](../native/output.h) and [output.c](../native/output.c) are only trusted. The output is a
list of pieces. [Pieces.lean](../native/proofs/Pieces.lean) proves for such a list how many pieces fit into the memory, and
where a byte is, also behind an empty piece. But CBMC can't see that a caller has a whole list of
pieces that are still in use. [output.c](../native/test/output.c) tests that with sanitizers:

| Function | What is trusted | What the test looks at |
| --- | --- | --- |
| `piece_at` | A link leads to a piece that is still there | The header, the room and the block of each piece |
| `source_at` | A saved place still has its bytes after more was written | All saved places after each step, and copies from them |
| `pieces_left` | There are never more pieces than its limit | A chain of 128 pieces with empty ones, which is copied, cut and used again |
| `fits_memory` | The bytes that are there and the new ones fit into the memory together | The sum of all pieces after each step |

The proofs of [our code for AVIF](../native/complete/avif.c) use the types of libavif, and [a
model](../native/proofs/memory/avif-model.h) of its functions. Each call can fail there. If it doesn't, a picture is there, and a
part that was cut out of it lies inside of it. For every such part and orientation, each pixel that we read and write
is in its place in memory. A finished file has at most 12 MiB, and is never empty. These proofs say nothing about libavif itself, the
JavaScript that calls this code, or the colors.

These proofs also say a few things that are about more than memory:

- **Equal rows.** If a picture gets smaller, the filter for areas looks for rows that are the
  same, to save work. For that, it keeps a copy of the last row. While it compares rows, each byte
  of this copy is the one of the row that came last. An older copy has a number that is too small, and
  doesn't count. The first row of a picture is never compared with itself. If the filter stops comparing for
  a while, it forgets the rows that it has finished, so it can't take one of them again. This isn't about
  the arithmetic of the filter.
- **No memory for a smaller picture.** If a request for memory fails in the filter for areas, it
  hasn't read or written any pixel. That is proven for the compiled code, for each request in a few sizes.
- **Animations that we write.** Between two calls, the writers for WebP and PNG have to be ready for another frame,
  with the right counters and buffers. Each step gives them back like that, or closes them. In WebP, that includes the
  time that a frame still has to get.
- **Tables for deflate data.** The loop with SIMD that doubles a table gives both halves the same bytes as
  before, for each size from 4 to 8,192 bytes.
- **Old TIFF files with JPEG data.** If the file has a distance between restart markers and a strip
  has fewer units, the number of the strip counts.
- **Fax data in TIFF files.** Both tables for the codes start without any code, whatever was in
  their memory before. That the codes are right is only tested.
- **SVG files.** The reader looks for some words, to know if shapes can be mixed with what is
  behind them. This stays inside of the file, and the answer is kept. That the colors are mixed in the
  right way is only tested.

[planted.mjs](../native/proofs/memory/planted.mjs) puts mistakes into the code and into
the programs. A refusal only counts if the same run accepts the right version.

## Time

[passes.mjs](../native/test/passes.mjs) counts the rounds of each loop in a special
version of the module, so the result doesn't depend on the computer. Copying 16 bytes
counts like a round. Loops with a fixed number of rounds don't count. The test fails if
a loop has more rounds than [its limit](../native/test/passes.txt), or if it never runs
and nobody has said why. In CI, it also converts the files that the C and format tests
have made.

A loop can grow with something that its limit lacks, and still stay below it for all of
these files. So [other inputs](../native/test/stretch.mjs) come in two sizes, and only one
thing changes between them: the pixels, the width, the height, the colors, the frames, or
the bytes of the file. The test draws a line through both numbers of rounds, up to the
largest size that a file can have, and compares its end with the limit. It misses a loop
that only grows faster than this line for larger files. A question mark in the table means
that no such input reaches the loop, so its limit may be too small for larger files.
Small changes of an animation count with the squares of 16 × 16 pixels that they touch.

A proof of these limits would need more: loops inside each other don't all reach their
maximum together, so the product of their limits allows far more than any file can
cause.

[worst.mjs](../native/test/readers/worst.mjs) makes the slow files, one kind for each
idea that we had.

## Writers

A writer collects values in a word of 64 bits, and moves complete bytes from there to
the file. If a value had a bit above its length, it would change the next one.

- Lean: [`Buffer.groups_bits`](../native/proofs/Spec/WriterBatch.lean) says that the file
  and the word together have the bits of all values in their order, wherever bytes are
  moved, if no value has such a bit. [`Calls.finish`](../native/proofs/Spec/WriterBatch.lean)
  is about the finished file. It needs valid tables, and exactly the values of the
  definition.
- CBMC proves that in the writers for DEFLATE and lossless WebP, no value has such a bit,
  and that there is room for it ([clean.h](../native/proofs/memory/clean.h)).
- DEFLATE has fast ways for four literals, up to three, pairs of them, and a match. CBMC
  proves that each gives the same bits as [one code after the
  other](../native/proofs/memory/fast.h).
- These ways get the codes from a table. CBMC proves that each entry has the code of its
  symbol with the right extra bits, and that each length has the symbol of the format.
- A [small program](../native/proofs/memory/block.h) goes through the list of a DEFLATE
  block. CBMC proves that the writer adds the literals and matches of this list in their
  order, and then the end.
- CBMC also proves what this list stands for ([list.h](../native/proofs/memory/list.h)). In
  the proofs, each match and the literals in front of it have two more numbers: where they
  begin in the data, and where these literals are. Each one begins where the one before it
  ends. Each literal is the byte at its place, and each byte of a match is the one that is
  its distance before it. So each block stands for exactly the bytes since the block before
  it, and the last one ends with the data.
  This is about all ways to search, in small and large pictures, also for the cheapest way that
  `effort: "small"` looks for, and when a match replaces others or takes bytes from the one before it. It takes as given that all rows together have
  at most 2^29 bytes. The largest picture has a bit more than 2^28.
  Every PNG file needs this: whatever the colors and filters are, all of them go through such
  a list. [ways-png.mjs](../native/proofs/ways-png.mjs) counts which other ways of writing
  they need.
- Lossless WebP: Lean proves [`made`](../native/proofs/Spec/WriterMade.lean) for the
  search for the lengths of codes, on a translation of the C code itself. For any uses of
  up to 1,304 symbols, each symbol gets a length, the numbers of codes are those of these
  lengths, and the code is complete. It takes as given that all uses together fit into 32
  bits. A picture has at most 2^26 pixels.
- The lengths of a code are written as runs, up to the last symbol that is used. Lean proves
  [`says`](../native/proofs/Spec/WriterRuns.lean): a reader that expands these runs gets
  the length of each of these symbols. [`read_runs`](../native/proofs/Spec/WriterHead.lean)
  says the same about a file: if the codewords of the runs and their additional bits are in
  it, the definition of the format reads these lengths.
- Lean proves [`written`](../native/proofs/Spec/WriterCodeWritten.lean) for the functions that
  write such a code, again on a translation of the C code: a reader gets a valid code from the
  bits that they write, and the bits in the table of the writer lead it to the right symbol.
- The simplest way for lossless WebP, which never fails for its size, plans the size of its
  file first. Lean proves [`exact`](../native/proofs/Spec/WriterPlain.lean): it writes exactly
  as many bytes as planned, or memory runs out. It takes as given that the plan was made for
  the same pixels, and what [output.h](../native/output.h) promises.
- For this way, Lean also proves [`lossless`](../native/proofs/Spec/WriterPlainWhole.lean): the
  definition of the format reads exactly the given pixels from these bytes, and the bytes keep
  its strict rules. This is about the picture itself, without the header of the WebP file. That
  the C code stays in its arrays and that its loops end are proofs of CBMC. The functions of
  output.h have to keep their promises.
- Many lossless WebP files of drawings have a table of colors, indices and copies. For still
  pictures with one group of codes, Lean proves
  [`table_file`](../native/proofs/Spec/WriterTableFile.lean): from the bytes that the C code
  writes for a list of indices and copies, a reader gets the same indices and their colors
  back, and the bytes keep the strict rules. CBMC proves that each pixel has the index of its
  color ([vp8l-table.c](../native/vp8l-table.c)). That the list stands for these indices isn't
  proven yet. So no such file counts as proven to the end.
- The frames of an animation often have such a table, too, but another function finds their
  copies, only in the row above and on the left. For these, CBMC proves that each one stands
  for pixels that are the same, and Lean proves
  [`frame_lossless`](../native/proofs/Spec/WriterFrame.lean): a reader gets all pixels of the
  frame back. Where nothing changes, a frame has eight bytes that are always the same.
  [`hold_right`](../native/proofs/Spec/WriterHold.lean) says that they are a transparent pixel.
  The first frame can also go through the search for the smallest file, which has no such proof
  yet. For the files that [we counted](correctness.md#files-that-we-write), that made no
  difference: without the search, their lossless frames have the same bytes. With
  `effort: "small"`, all frames go through this search, so the counts are only for the default.
- All other files have several groups of codes, a cache or predictions. For them only tests
  say that the pixels are right.
  [ways.mjs](../native/proofs/ways.mjs) counts how many files have which way.
- For lossless WebP, a [program that follows a reader](../native/proofs/memory/vp8l-steps.h)
  gets the symbols that say which group of codes each tile has. CBMC proves that it finds
  the same groups ([vp8l-groups.c](../native/vp8l-groups.c)). That the file has the bits of
  these symbols isn't proven.
- A table of colors in lossless WebP can change its order twice. CBMC proves that no color
  gets lost, and that the number of each color is its place.
- For JPEG, adding a clean value works, and four at once are the same as one after the
  other. The values of the functions with SIMD are clean.
- **Color profiles.** A result leaves out a profile that says the same as sRGB. CBMC proves that the
  code asks this once about the whole profile, and that all bytes of a profile that stays are copied.
  The answer can only be yes for a profile of version 2 or 4 with colors as X, Y and Z, for a screen, a
  scanner or a color space, with 6 to 21 parts. Whether it says the same as the definition in Lean isn't
  proven. [srgb.mjs](../native/test/readers/srgb.mjs) compares both with exact whole numbers, for 12,258 profiles
  that are just inside of the limits or just outside.
- **Open:**
  - Whether this answer is the one of our definition (`saysSrgb` in
    [Files.lean](../native/proofs/Spec/Files.lean)). Both calculate with rounded numbers, and only
    tests compare them.
  - The rare values of JPEG files, and the way of all values through memory.
  - The pixels of lossless WebP pictures in all ways but the simplest one, in
    [vp8l.c](../native/vp8l.c) and [vp8l-any.c](../native/vp8l-any.c). Except for the groups
    and the order of the colors, it is only proven that they stay in their memory.
  - A PNG writer with enough time can divide the list of a DEFLATE block into several blocks. No
    proof says that each of them begins where the one before it ends.
  - DEFLATE has a table for pairs of literals. It is right when it is made, and the writer
    reads the right places of it. No proof says that it is still the one of this block.

Only tests look at the open points. `native/test/run.sh` stops when a writer adds a value
with a bit above its length. It can't notice a value that is missing.
[writers.mjs](../native/test/readers/writers.mjs) compares some tables, streams and calls
with Lean.

### What a lossy animation leaves out

If an animated WebP file doesn't have to be lossless, it can keep what is on the screen,
although the new picture is a bit different. [The definition](../native/proofs/Spec/Loss.lean) allows
that if the screen is still close enough to the new picture (`rightScreen`). It has the
limits of a still picture. They don't say that nobody sees a difference:

- **Small rests of the last screen can stay.** At quality 80, a patch of 4 × 4 pixels
  can be 28 levels too blue on average, if half of its pixels are exact. Thin letters can be
  16 levels too blue.
- **Something can look uneven,** if a part of it is exact and the rest shares colors.

The encoder has stricter limits for what it leaves out: for the brightness and both colors
of each pixel, and for their means in 2 × 2 and in 8 × 2 pixels
([slack.h](../native/slack.h)). The squares of 2 × 2 begin at even columns and rows. If the
pixels of a square change in opposite directions, its mean changes less, or not at all. So
a flat area can stay flat, although the new picture has a weak pattern there. This table
has two examples, with the largest contrast that our encoder leaves out:

| Quality | Single pixels that alternate: gray | Red, green, blue | Stripes of two columns, from an even one: gray | Red, green, blue |
| ---: | ---: | --- | ---: | --- |
| 80 | 12 | 32, 26, 38 | 6 | 16, 6, 18 |
| 90 | 6 | 16, 12, 18 | 4 | 8, 4, 10 |
| 99 | 2 | 4, 2, 4 | 0 | 2, 0, 2 |

No pattern can lose more than the first example, except in the opaque GIF files below
quality 90 that become brightness and colors at once, without RGB between. There, a color is
already the mean of 2 × 2 pixels. At quality 80, a gray pattern can lose a contrast of 15.

### If you add a value to a file

- `put()`, `add_bits()`, `append_code()` and `append_bits()` need a value below 2^n, and
  room for n bits. If one of them is an argument, say in `needs()` how large it can be.
- For a value from a table, `needs()` says that the whole table is right, for example with
  `CODES_RIGHT` or `ENTRIES_RIGHT`. Read it with a small function like `code_at()`, which
  has "Proof: choose". Whoever fills the table promises the same.
- To add several codes at once, promise the same bits as one after the other, like
  `deflate_four()`, and add a mistake to
  [planted/writers.mjs](../native/proofs/memory/planted/writers.mjs).
- Then run `prove.mjs --file FILE.c` and `planted.mjs FILE.c`.

[The guide for contributors](../CONTRIBUTING.md#changes-to-proven-code) has the rules for
all other changes.
