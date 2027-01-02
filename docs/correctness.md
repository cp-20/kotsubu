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
  should never read or write outside of its memory, and its loops should end.
  [Proofs](#memory-safety) show that for nearly all of the code, and [random
  tests](#random-tests) search for mistakes in all of it. A file can still take
  longer than a Worker allows.
- **The proofs are about version 0.6.0.** All of them passed for its code. [Code that changes
  later](#which-code-the-proofs-are-about) gets its name on this page until it's proven again.
- **AVIF and HEIC** are different, because there are only [tests](#avif-files). Our own code reads and writes AVIF files,
  and reads HEIC files. It has no proof.

| Question | Proven for 0.6.0 | Only tested |
| --- | --- | --- |
| [Is the picture right?](#right-pixels) | Many steps of our readers for GIF, BMP, PNG, JPEG and WebP. The arithmetic of 523 of the 897 functions with SIMD, for a few sizes and settings | Whole conversions, and nearly everything about TIFF and SVG files |
| [Can a file overrun memory, or loop forever?](#memory-safety) | The C code stays within its memory, and each loop ends, if four small functions of the output keep their promises | The compiled module, our code for AVIF and HEIC, and that no earlier picture shows up |
| [Is the memory enough?](#memory) | The planned blocks fit into 64 MiB within the guaranteed limits, if a JPEG result isn't larger than we assume | That conversions need no more than planned |
| [How long can it take?](#time) | Each loop ends | How often loops run in test files. No CPU time is guaranteed |
| [Are our files right?](#files-that-we-write) | In PNG and lossless WebP files, most codes are put together without changing each other | Everything about AVIF files, the structure of JPEG, PNG and WebP files, and whether results show their source |

**We trust these things without a proof:**

- The provers Lean, CBMC and z3, and our own tools around them. The tools have to
  find mistakes that we put into the code.
- The compiler, the C library, and V8, which runs the module.
- Our definitions of the formats. We wrote them after the specifications. Tests
  compare them with other programs.
- Our models of the C library and of the SIMD instructions, which the proofs of
  the C code use.
- What JavaScript does with the C code, and [four small functions](#memory-safety).
- The links between proofs. In some places, [only people can
  see](proofs.md#what-only-people-can-check) that two speak of the same thing.

If you only want to know whether to use the package, you can stop here.

## Which code the proofs are about

Proofs take hours, and each change of a function can need new ones. So releases
don't wait for them: they need all tests, and somebody starts the proofs by hand.

**On December 30, 2026, all proofs passed for the code of version 0.6.0:**

| Proofs about | Tool | Result |
| --- | --- | --- |
| Memory, and loops that end | CBMC | All 4,015 passed |
| Formats, sizes and our definitions | Lean | All 653 parts passed, without gaps |
| Functions with SIMD | z3 | All 3,214 cases passed |

**This doesn't mean that all of the code is proven.** It means that each statement with a proof
is true for that version, if the things that [we trust](#what-is-proven-and-what-is-tested) are
right. Much has no such statement, and this page names it: whole conversions, for example, nearly
everything about the pixels of TIFF and SVG files, [some ways through the functions with
SIMD](#arithmetic), and all of the code that [repacks JPEG files](api.md#repacked-jpeg-files). For
that one, [random files](../native/test/jpeg-repack.c), also damaged ones, go through it with checks for wrong accesses. In each result,
libjpeg has to find the same pixels as in the source. Only a damaged file with several scans may change.

**Changed since then, and not proven again:** `gif_open`, `gif_next` and `gif_close` in
[gif.c](../native/gif.c), which read GIF files that become AVIF, and there also `new_source`, `gif_arrives`, `gif_room`, `scan_on`, `frames_arrived`, `gif_arrived`, `gif_finish`,
`gif_turns` and `gif_arrival_free`, which are new and convert GIF files while they come. [One test](../native/test/gif-tries.c) gives them files in random pieces, also damaged ones, and
[another one](../test/arriving-gif.test.mjs) compares whole results with those of the complete files. Also `gif_new` and `read_header` in
[gif-reader.c](../native/gif-reader.c), which know the order of the colors, `profile_is_srgb` in
[profile.c](../native/profile.c), and what passes on color profiles in [codec.c](../native/complete/codec.c):
`free_output`, `encode_still`, `finish`, `read_pixels`, `all_frames`, `sequence_new`, `sequence_output`
and `sequence_free`. `encode_webp` in [webp.c](../native/webp.c) and `configuration` in [codec.h](../native/codec.h) know `quality: "auto"`. `choose_way` and `write_gradient` in
[vp8l-any.c](../native/vp8l-any.c) choose another way for some lossless WebP files, and `write_drawing`, `find_drawing_tokens` and `search_carefully` there search longer in large
pictures if `time_for_file` or `time_for_drawing` in [format-choice.c](../native/format-choice.c) finds that there is time. `lossless_file` and `make_lossless` in webp.c know whether they did, and `try_lossless` there keeps the smaller one of two lossless files. `may_simplify`, `simpler_is_smaller` and `take_simpler` in [webp-choice.c](../native/webp-choice.c) decide when a file gets fewer colors, and `make_simpler`, `is_simpler` and `time_so_far` in webp.c are new for that. For that, `paint_band`, `paint_root` and
`draw_root` count rows of SVG files. Lossless WebP files with predictions choose them for each quarter of a tile, and other
factors between the colors: `survey_all`, `survey_quarters`, `predict_view`, `refine_factors`, `write_quarters`, `hide_colors`, `clear_hidden`, `way_for_all`, `is_late` and the functions that they call are new,
and `copy_view`, `view`, `predict_band`, `count_noisy`, `relate_all`, `write_photo_head`, `write_drawing_tokens`, `write_photo`, `write_gradient`, `write_from_left`, `write_predicted`, `write_smaller`,
`write_best`, `write_steady`, `write_chosen`, `write_as`, `write_checked`, `try_part`, `photo_begin` and `vp8l_any` have changed for that. [One test](../native/test/predict.c) compares them with plain code. The
code that chooses the quality, [look.c](../native/look.c), [jpeg-look.c](../native/jpeg-look.c) and [avif-look.c](../native/avif-look.c), is new and only has [tests](../native/test/look.c), and `write_jpeg` in codec.c has changed for it, and asks `loses_nothing`, which is new. For AVIF animations, `choose_quality` in [avif-moving.c](../native/complete/avif-moving.c) calls it, and for WebP
animations, `choose_quality` in webp.c. For that, `movie_add`, `movie_add_planes`, `add_only_exact` and `add_exact` there and `send_planes` in [gif.c](../native/gif.c) have changed.
In [webp-near.c](../native/webp-near.c), colors can move farther with `quality: "auto"`, and runs of a color take less time: `may_change`, `change_less`, `run_end`, `separate_shades` and `moving_pixels` are new, and `side_of`, `nearest`, `keep_shade`,
`merge_shades`, `most_power`, `count_row`, `change_row`, `change_rows` and `simplify_colors` have changed, like `make_simpler`, `try_simpler`, `try_lossless`, `encode_lossy` and `encode_webp` in webp.c, which call it.
Alpha can move at edges, too: `merge_colors`, `finds_alphas`, `alphas_match` and `alpha_of_cell` are new for that, and `make_fewer` in webp.c, and `count_color`, `sums_of`, `square_of`, `above` and `cell_of` have changed.
For lossy files, `simplify_alpha` does that, with `count_alphas`, `is_sloping`, `merge_alphas`, `move_alphas` and `restore_alphas`, which are new, and `encode_lossy` in webp.c and `may_simplify` in webp-choice.c have changed for it.
`settle_quality` and `simplifies_from` are new there. The [test](../native/test/webp-near.c) knows both ways.
For `format: "auto"`, also `proxy_convert` and `svg_convert` changed. What decides there is
new and has only tests: `first_look`, `must_hurry`, `drawing_must_hurry`, `encode_if_smaller`, `encode_below`, `webp_below`,
`avif_pays_until` and the functions around them.
In [vp8/encoder.c](../native/vp8/encoder.c), macroblocks can have finer or coarser steps: `needs_flat`, `worth_of`, `kind_of`,
`use_steps`, `set_steps`, `set_prices`, `finer_step`, `coarser_step`, `smoothing_for`, `share_of_zeros`, `leave_out_steps`, `sample_picture`, `set_varied`, `strip_at`,
`strip_of_planes` and `code_row` are new, and `set_quantizers`, `write_settings`, `begin_batch`, `is_plain`, `put_nothing`, `code_macroblock`,
`take_macroblock`, `code_column`, `code_strip`, `set_scores`, `find_least`, `need_stronger_waves` and `add_picture` have changed for that, and `lossy_open` and
`try_lossless` in [webp.c](../native/webp.c), too. In opaque macroblocks, `sharpen` and what it calls also move colors now.
Lossy pictures compare modes by the bits of their levels: `cost_of_levels`, `code_cheapest_split`, `compare_modes` and `cost_of_large` are new, and `choose_mode`, `code_split`,
`try_colors`, `code_chroma`, `set_matrix` and `begin_strip` have changed. `guess_modes`, `guessed_cost`, `guessed_split` and `guessed_large` only have
new names. `is_drawn` chooses the macroblocks for that. A [test](../native/test/lossy.c) compares it and these costs with plain code.
No proof of `add_macroblock`, `vp8_flush` and `hand_over` passes for this version. codec.c reads animated WebP and PNG files for AVIF in another way:
`movie_open`, `movie_next`, `movie_close` and `draw_changes` have no proof, nor what `sequence_open`, `sequence_add`, `add_frames` and
`add_animation` share with them. Without marks, only a first frame is drawn now, so `animation_next`, `apng_next`, `webp_next` and what they
call to draw have changed. `mcus_to_row` in [jpeg-reader.c](../native/jpeg-reader.c) tells `read_few` in
[jpeg-coefficients.h](../native/jpeg-coefficients.h) which blocks of a page need only their mean, and that one looks
at fewer codes at first. `lanes_help` and `lanes_loss` there choose the lanes for more files with restart markers. If a function
with a proof changes, it gets a line here. Where this page says "proven", it doesn't mean that function then. The proofs of its
callers would be wrong, too, if it broke its promise.

## A correct result

[A contract](../native/proofs/Spec/Contract.lean) in Lean says when
`convert()`, `optimize()` and `metadata()` keep their promise: a result has to be
right for the image and the options, and an error needs a reason. It is about
calls with the whole file in memory. It leaves out `optimize()` for SVG files, and
for JPEG files that it [repacks](api.md#repacked-jpeg-files).

For JPEG, PNG, GIF, BMP and WebP, the contract uses [definitions of the
formats](../native/proofs/Spec/). They are programs that read a file bit by bit,
without regard to speed. For TIFF, AVIF, HEIC and SVG files, it takes the word of
another program for what is in the file.

A right result of `convert()` has the requested format, the right size, and the color profile if [the API
says so](api.md#formats). An animation shows each frame of the source for its time in whole milliseconds. If nothing
changes, one frame of the result can stay for several of them ([`spread`](../native/proofs/Spec/Results.lean)). For its pixels, [these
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
  definition doesn't ask how a file was made. This is version 4, from January 2027. It is the first one that lets the
  opacity of a pixel move in a still WebP picture: by up to 8 of 255 levels, and never from or to fully opaque or fully
  transparent. Then all limits have to hold for what you see in front of every color. PNG files and animations keep the
  exact opacity. In still AVIF files with losses, it can move a little, too, and this definition isn't about them.
  We test our files with it, and have no proof that all of them keep it. Before
  this release, we judged 5,328 random results. 26 were refused, nearly all of them lossy WebP
  files from photos of 1 to 60 pixels, most of them after memory had run out. Of 24,329 random
  photos as lossy WebP, 12 were refused.
- **Public pictures:** on January 1, 2027, we judged the 6,636 files that version 0.14.0 makes
  from 873 public pictures: WebP and JPEG, up to 360 and 1000 pixels wide, at Q80 and Q90. **17 of
  them are slightly beyond the limits,** the same as in version 0.13.0. 16 are WebP files made from photos in JPEG or lossy
  WebP files. In 1 to 17 blocks each, they lose up to 18 % more detail
  than allowed, nearly always in brightness. The last one is a recording: one block of it loses 7 % more.
  340 of these files are animations, and of each one, we judged up to 4 screens.
  Four pictures don't count, because their addresses give other files now: `phone/004`,
  `phone/016`, `scans/008` and `scans/010`. More than 900 of these files come from SVG files. We compared
  them with our own drawing, so for them, this only checks what the compression loses.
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
  quality 70 on). That was before photos as lossy WebP got coarser steps. Small patterns with
  strong colors in a JPEG file can lose much more.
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
| JPEG, baseline | Each code ([`codes`](../native/proofs/Spec/JpegPlaces.lean)). If a block starts at the right bit, with the right tables and the right mean before it, then it ends at the right bit, and its waves have the right values ([`squares`](../native/proofs/Spec/JpegPlaces.lean)). Each wave gets to its place ([`places_right`](../native/proofs/Spec/JpegWaves.lean)), and the mean of a block is added to the last one of its component. The bytes of a scan ([`says_right`](../native/proofs/Spec/JpegScanSame.lean)). Large scans are read at four places at once. The tables for that say the same as the codes, and a loop that starts at the right bit with the right tables stays at the same bit and wave as the definition | That the codes and steps in memory are those of the file, that each restart marker sets the means back to 0, the choice of the tables, and the order of the blocks. For the four places at once, also that each part of a scan gets its tables, and that each value gets to its place |
| JPEG, all others | In a progressive file, one look-up gives the same as its codes, one after the other | Everything else, such as how the scans come together |
| Lossy WebP, one picture | The header and the modes ([`headers_and_modes`](../native/proofs/Spec/Vp8HeadersAndModes.lean)), the numbers behind them ([`levelRows_right`](../native/proofs/Spec/Vp8LevelRows.lean)), and the samples of brightness and color, if a [list of conditions](proofs.md#lossy-webp) is true ([`rows_right`](../native/proofs/Spec/Vp8DrawnFrom.lean)). Each condition has a proof about our code | Whole pictures. Only people can see that Lean and the proofs of the code mean the same by these [conditions](proofs.md#lossy-webp) |
| Lossless WebP | The lengths of all codes ([`follows`](../native/proofs/Spec/Vp8lSame.lean)), and the tables that are made of them. Each code is read with the tables of the right tile, and each look-up finds the codewords that the file has there. A copy of earlier pixels has the colors that its distance leads to. All pixels of the small pictures that say how to read the large one ([`told_picture`](../native/proofs/Spec/Vp8lReads.lean)), and of large ones where only green changes and there is no color cache. That a picture is opaque, if its codes and the color cache can't give any other pixel ([`readImageStream_opaque`](../native/proofs/Spec/Vp8lOpaque.lean)) | That the other loops for large pictures write what these codewords say, each pixel to its place |
| WebP, everything around the pictures | For an animation, the size of the canvas, the number of frames, and the place of each one ([`counted`](../native/proofs/Spec/WebpCounted.lean)) | Alpha, times, and how the frames of an animation come together |
| TIFF and SVG | | Everything, except for some functions with SIMD |

### Arithmetic

Functions with SIMD work on up to 16 samples at once. They use approximations,
and another order of steps than the specification. For 523 of these 897
functions, [a proof](../native/test/prove.mjs) executes the compiled code with
unknown samples. It shows that each result equals [a plain
formula](../native/test/formulas.mjs), or is as close to it as the formula says.
That is true for all samples that the formula allows, but only for the few sizes
and settings that each proof looks at. Whether a formula is the one of the format has
to be checked by reading. In 11 compiled functions, only tests go
[some of the ways](proofs.md#arithmetic) that the code has. For many formulas of WebP and for the filters of PNG,
[z3 compares them with our definitions](../native/test/definitions.mjs), too.

These proofs take each function on its own, compiled for speed. In the npm package, functions that take little time are
compiled [for a small size](../native/parts.mjs), which no proof covers. [A test](../go/testdata/reference.mjs) compares
the package with a module where all of them are compiled for speed: thousands of random files have to give the same bytes.

[A list](simd.md) says for each function whether it is proven, or which test
checks it. [Another table](proofs.md#arithmetic) says how large the rounding
errors can be.

A few SIMD instructions give different results on different processors, for some
operands. The code avoids these, and [a check](../native/test/relaxed.mjs) looks
through the finished module for other such instructions. So we expect the same
file on each computer. That isn't proven.

Safari 27 doesn't know these instructions at all. There, [other ones](../src/engine/relaxed.mjs) take their place while
a module is loaded. [A test](../test/relaxed.test.mjs) makes files of most formats with such modules, and they have to be the same.
In Safari 27.2, we have also made 120 files from 12 pictures again and again, 2880 files on Macs with processors of Apple and of Intel, and none was different.

Compilers of older versions make mistakes in code that runs often. There, up to 71 of 120 files were different at first, and some had wrong pixels. Now these
instructions avoid that, too. [A test](../scripts/test-webkit.mjs) makes 270 files in WebKit 26.0 and 26.4 for each change, on a Mac and on a computer with x86. We also made
414 files from 69 pictures of our benchmark in 18.2, 26.0, 26.4 and 26.5, twice each, and none was different. Of Safari itself, we have only tried 27.2.

Bun 1.3.14 doesn't know them either, but there we leave it at an error. Its compiler makes mistakes with other instructions: in our trial, 58 to 62
of 140 files had other bytes, and some had wrong pixels. Bun 1.5.0 makes the same files as Node.js.

## Memory safety

The model checker [CBMC](https://github.com/diffblue/cbmc) looks at the C code of
the common module. That is what reads and writes all formats but AVIF and HEIC. The npm package has a part of it for each
format, and all parts share one memory. Whatever a file contains, CBMC has proven for [version 0.6.0](#which-code-the-proofs-are-about) that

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
- **Four small functions** whose promise is only trusted: `piece_at`, `source_at`, `pieces_left` and
  `fits_memory`. They find places in the output, which is a list of pieces, and count its bytes.
  [The details](proofs.md#memory-safety) say what is proven about such a list, and which tests look at the rest.
  All other functions of these two parts have a proof. The run of all proofs fails if one has none
  and isn't in [this list](../native/proofs/memory/unproven.txt).
- **Our [reader](../native/avif-reader.c) and [writer](../native/avif-writer.c) for AVIF.** Each of them works in a module of
  its own, and has [only tests](#avif-files).
- **Our [decoder](../native/hevc/decoder.h) for HEIC,** and the code around it, which is that of the reader for AVIF. It also works in a module
  of its own, and has [only tests](#heic-files).
- **[The Go package](../go/README.md).** Its two modules come from the same C code, but have [other
  instructions](../native/simd.h) in place of four kinds of relaxed SIMD. For one of them, the sum of
  products, CBMC proves that the C code is right. No proof covers the others, or the compiled modules.
  Tests compare its results with those of the npm package, byte for byte.

Tests also run the whole common module with sanitizers, which stop at wrong
accesses, on valid and damaged files. [One
test](../test/leftovers.test.mjs) checks that damaged files give the same bytes,
whatever was converted before. [Random tests](#random-tests) do both with many more files,
and with the code of this release. [Another test](../test/painted.test.mjs) writes three
values to all unused memory before a conversion, and expects the same file each time. A
variable without a value makes a difference then. MemorySanitizer would find it, too, but
doesn't exist for WebAssembly.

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
that fails, Kotsubu starts again in the way that the plan is for. A WebP file can
then be lossless, and larger than usual. This first happens in the same instance,
because all of its blocks are free again, and the memory of two would be too much for
a Worker. The plan is proven for a new instance. So if the memory isn't enough in the
old one, there is a third attempt in a new one.

These things are not covered:

- **JPEG results above 38,000,000 bytes.** The plans have no room for them, and
  nobody has proven that there are none. The largest that we made has about half
  of that. A larger one would end with `LIMIT_EXCEEDED`.
- **SVG files.** A drawing can need any amount, because each layer and each filter
  has its own pixels.
- **AVIF and HEIC.** Each of these three modules can have 64 MiB. Their limits come
  from measurements.
- **The memory and the CPU time of a whole Worker,** which Cloudflare limits.

## Time

It is proven that each loop ends, for the code [that the proofs are
about](#which-code-the-proofs-are-about). No CPU time is guaranteed, and it isn't proven that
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
| PNG | 1 ns, photos 7 ns | 20 ns | 91 ns | 3.6 s, with 512 frames. A still picture 0.75 s |
| GIF | 0.4 ns | 10 ns | 13 ns | 0.6 s, with 2000 frames |
| Lossy WebP | 6 ns | 52 ns | 20 ns | 1 s, with 500 frames |
| Lossless WebP | 2 ns | 30 ns | 240 ns | 2.4 s, with 512 frames |
| TIFF | 1 ns, photos 3 ns | 35 ns | 230 ns | 0.11 s |
| BMP | 0.7 ns | 3 ns | 1.6 ns | 0.012 s |

- **For each pixel:** the slowest file with at most 6 bytes for each pixel. In animations, each
  frame counts with all pixels of the canvas, also those that stay the same.
- **For each byte:** the slowest file with at least one byte for 10 pixels. A file with fewer
  bytes can take much longer for each of them.
- **Usual:** the median of 14 to 37 public pictures.
- **How we measured:** on December 29, 2026, with commit 740dc5b1a, after a few conversions to
  warm up. The times are medians of six machines. One of them took 20 % longer than the others,
  and an EPYC 7763 up to 1.4 times as long. The slowest animations are from December 31, when they could have more pixels. Most results were PNG files with a width of 16 pixels.
  JPEG files can skip work for small results, so we read most of them in full size, without writing
  a file.

Writing usual pictures at quality 80 takes 5 to 19 ns for each pixel as WebP, 7 to 24 ns as PNG and
3 to 6 ns as JPEG. Small pictures get a more thorough search. With 1,000 to 20,000 pixels, that took
up to 220 ns for each pixel as WebP and 360 ns as PNG, but at most 2 ms for a whole picture. The
slowest animations took 0.4 to 0.5 s until 0.12.0. They have 32 frames of 720 × 720 pixels, or 64 of 512 × 512,
with noise. Now that an animation can have eight times as many pixels, the slowest file that we made takes 5 s as
WebP and 10 s as AVIF: an animated PNG file with 512 frames of 1024 × 1024 half
transparent pixels, 16 bits for each number and Paeth filters, which becomes half as wide.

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
counted this for the public pictures of the benchmarks at the default quality, with commit
740dc5b1a from before the release:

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
- That lossless WebP files with fewer colors keep their limits.
- That each color profile that a result leaves out says the same as sRGB by our definition, and each short one the same as
  that of the source. [What is
  proven about profiles](proofs.md#writers) is less.
- That a file has all the right parts in front of its pixels and behind them.

For that, [a test](../native/test/readers/results.mjs) converts random pictures, and
checks the structure of the JPEG, PNG and WebP files by [strict
rules](../native/proofs/Spec/Strict.lean). For example, the data of a lossless WebP
picture has to end in the byte with its last pixel. Another test compares results with
their sources, by [the rules above](#a-correct-result).

### AVIF files

Nothing about [our reader](../native/avif-reader.c) and [our writer](../native/avif-writer.c) is
proven, not even that they stay in their memory. Their modules have memories of their own, so a mistake there can't change data
of the common one. These tests run for each change, with sanitizers:

- Frames with random settings and random data go through [the decoder](../native/test/av1-decoder.c), and through libaom. Each
  sample has to be the same, for 8, 10 and 12 bits, all kinds of filters and film grain. Only frames with impossible numbers
  can be different, because decoders may do anything then. Then both get damaged data. [Another
  test](../native/test/av1-movie.c) does the same with frames that refer to others.
- [Files that libavif writes](../native/test/avif-reader.c) have to look the same as in libavif: with tiles, transparency,
  turns, animations, any size and any meaning of the colors. A level can be off by one. Then the files get damaged,
  also in the numbers that say where things are.
- [The static analyzer of Clang](../native/test/frees.sh) looks for pointers that are freed but never got a value, in all C files.
- Random pictures of up to 20,000 pixels and with every quality go through [the encoder](../native/test/av1-encoder.c). libaom has to
  decode each file, and get exactly the pixels that the encoder expected. Some have settings
  that no conversion uses. In animations, parts of the picture move, also by quarters of a pixel, come back, change completely, a little or not at all.
  In many of them, blocks of all sizes get any vectors that can be written, up to the edges of the picture.
  The search for the smallest files also gets random settings, so that it chooses blocks, predictions and transforms that it hardly ever would otherwise.
  The encoder knows what comes back unchanged by a number with 64 bits for each 8 × 8 pixels. Others could have the same number and
  then look wrong, but that is as unlikely as one in 2^64 for two random squares.
- Pictures with one color all around have to keep it at their edge: exactly if it's white or black, and about for others. [Another script](../bench/edges.mjs)
  counts this for real pictures.
- [Whole files](../native/test/avif-writer.c) go through libavif with its strict rules. The result can't be too far from the
  source, and has to be the same at quality 100.
- [Results of whole conversions](../native/test/readers/heif.mjs) have to look right in FFmpeg and libvips.
- The tables come from the text of the AV1 specification, and [a script](../native/av1/encoder-tables.mjs) compares them.

A picture that gets at most half as wide and high is decoded without the filters that smooth it. In 15 photos with a very low to
usual quality, that changed the result by 0.4 points of SSIMULACRA2 or less.

### HEIC files

[The reader](../native/complete/avif-link.sh) is the same one as for AVIF, with [another decoder](../native/hevc/decoder.h): for pictures of
H.265 (HEVC) that don't refer to others. Nothing about it is proven.

- [Small streams from x265](../native/test/hevc.c), made with many different settings, have sums of their samples. Our decoder has to get these sums
  for 8, 10 and 12 bits, and for all ways to share colors. Then the test puts them into files, as grids, on top of each other, with transparency,
  turned or cropped, and damages all of that. This runs for each change, with sanitizers.
- [Whole conversions](../native/test/readers/heif.mjs) have to show the samples that FFmpeg decodes. Where pixels share their colors, these change smoothly, as in AVIF files. libheif
  repeats them instead, so edges between strong colors can look different there.
- The same test reads grids in two more ways: cell by cell, as [several threads](api.md#threads) do, and with only the first bytes of the file, as if the rest were still coming. The pictures
  have to be the same, and so do the errors.
- We sent 342 public HEIC files as streams with pieces of random sizes, also cut and damaged: 1,320 conversions gave the same files and errors as with all bytes at once.
- Before the first release, we compared it with two other decoders, libde265 and the one of FFmpeg: 5,680 pictures in public HEIC files, 567 random
  streams from x265, and those for testing decoders of H.265, as far as they don't refer to other pictures. All samples are the same, except where our decoder
  refuses a picture or the two others don't agree.

The color of 2 × 2 pixels counts for the middle of them. H.265 would have it at their left side if a file says nothing, but phones don't keep to that. We measured
it in 54 public photos, by how the colors follow the light at edges. Pixels to the right of the middle count as positive:

| Public photos | What the files say | Measured, median |
| --- | --- | ---: |
| iPhones and iPads, 17 files | The middle | 0.09 |
| iPhones and iPads, 20 files | Nothing | 0.01 |
| Samsung phones, 8 files | Nothing | −0.05 |
| Sony cameras, 4 files | Nothing | 0.12 |

No file said anything else than the middle. The color of 2 × 1 pixels is at the left one, as H.265 says. In 5 files of Sony cameras, we measured −0.55.

A picture that gets at most half as wide and high is decoded without the filters that smooth it, as for AVIF. If it gets at least four times as small,
the averages of 2 × 2 or 4 × 4 samples become pixels.

## Random tests

These tests make pictures, files and options from random numbers, and check a sentence that has
to be true for each of them. Nobody has to think of the case that goes wrong. On December 29,
2026, we searched with many machines at once. Most of these searches ran before the last changes
of the code, and shorter ones after them.

| Question | How it was checked | How much |
| --- | --- | --- |
| Do we read a file as others do? | Files in real sizes, mostly from sharp, FFmpeg and libjpeg, compared with what these programs read | 125,000 files |
| Do our sentences hold? | [Properties](../test/properties/properties.mjs), such as "a turned photo has the same pixels" | 10.9 million examples |
| Are our own files right? | sharp reads each result again, and [our rules](#a-correct-result) judge what it lost | 72,925 results |
| Does the C code stay in its memory? | The whole module with sanitizers, for valid and damaged files. In some of them, requests for memory fail | 1.7 million files |
| Does anything of an earlier picture stay? | The same file in a used and in a new instance, also with other bytes in unused memory | 1.4 million files |
| Do the functions with SIMD compute their formulas? | The compiled code, with random numbers on each way that the proofs go | 1.4 million results |

**They found five mistakes that a user could meet, and all are repaired.** Large interlaced PNG
files could get colors of the wrong row. Damaged fax data in TIFF files could give other rows after
another picture. In SVG files, shapes in some frames weren't mixed with what is behind them, and
others were mixed that shouldn't be. And some old TIFF files with JPEG data were refused.
[The changelog](../CHANGELOG.md) names those that version 0.3.0 had.

**What they still find:** 129 of the 72,925 results are beyond our limits for losses. All are small
made pictures with very strong colors. For 124 of them, the reason is that our readers and our
definition handle such colors or odd sides in slightly different ways, and both follow the
specification.

**What they can't show:** that there are no more mistakes. We also planted mistakes to see what
the tests notice. In one try, a minute of searching for each found 397 of 544. Most of the others need
damaged files, very large ones, or show only in the memory. AVIF, HEIC and very large files were
tested much less. [Our reader for AVIF](#avif-files) is newer than these searches. It had its own
ones: 60 hours of CPU time with about 10 million random and damaged frames and 2 million files, each
compared with libaom or libavif. They found eight mistakes, which we repaired. The part for animations
came later. It read 970,000 random frames and 33,000 files just as libaom and libavif do, and 313,000 damaged ones.
Of those, one side refused three that the other one showed. libavif also shows some damaged pictures made of several cells,
because it takes the header of another cell for them.

To search yourself, run `node test/properties/run.mjs --seconds 1800 --seed 7`. [This
page](../test/properties/README.md) describes all of these tests.

## Tests

| Command | What it checks |
| --- | --- |
| `npm test` | The package: its API, unusual valid files, files of the largest sizes, memory, and about 16,000 random examples |
| `npm run test:formats` | Random files of all formats, against ffmpeg, libvips and the definitions. Most comparisons are exact. Some allow a small difference, and a few files are left out because other programs disagree about them |
| `npm run test:native` | The C code, against other libraries and exact models, with sanitizers. The functions with SIMD, against their formulas for random numbers |
| `npm run test:proofs` | The proofs with z3 and CBMC, and those about sizes and memory. It takes hours |
| `lake build`, in `native/proofs` | All proofs in Lean |
| `npm run test:planted` | Whether the proofs refuse more than 200 mistakes that we put into the code |

CI runs the first three for each pull request, on the main branch and before a release. The
others are in [a workflow of their own](../.github/workflows/proofs.yml), which somebody
starts by hand.
