# Properties

These tests make thousands of pictures, files and options, and check sentences that have to be true for each of
them. `npm test` tries about 16,000 examples in half a minute. A longer search with other examples is
`node test/properties/run.mjs --seconds 1800 --seed N`.

**To add a property,** write an entry in [properties.mjs](properties.mjs). `make(random)` returns an example
`{ w, h, frames, source, options }` from random numbers: [`picture`](pictures.mjs) draws pixels that aim at borders, and
[`sourceFor`](files.mjs) chooses a form of file. `holds(example, engine)` converts it, and throws an error if the sentence is
wrong. `weight` tells how often it gets a turn; let slow ones have few. Then give it a number of examples in
[properties.test.mjs](../properties.test.mjs). Try it with `run.mjs --only NAME`, and also with a mistake that it should
find. A failure is made as small as possible and printed as a line for [examples.mjs](examples.mjs), where it stays as a test.
Before you blame the code, look whether [the documentation](../../docs/api.md) promises what the sentence says.

**What it finds:** `planted.mjs` plants known mistakes in the C code and searches for each of them. On 2026-12-28,
one minute on one CPU found 397 of 544 (73 %), half of those within half a second. This was one search with one seed, and
before large files were added and the weights changed. Most of the others need damaged files, very large ones, or show only
in the memory.

`planted.mjs --past` does the same with 44 mistakes that were really there: [past.mjs](past.mjs) puts back what was repaired
after version 0.3.0 in readers, writers and animations. On 2027-01-01, one minute on one CPU found 35 of the first 43 with one seed. Of the other 8, two were
found with only their own property (`--only squares` and `--only film`). Three of animations were missed again in 100 seconds with each of three
seeds. Two were never found here. `native/test/readers/trails.mjs` tests empty groups that borrow
a color across an edge, and `native/test/jpeg-writer.c` squares of a JPEG file that get brighter because of samples behind white.
**After repairing a mistake that no property found,** add it to past.mjs, and write down the sentence that it breaks instead of
its picture.

`sizes.mjs OLD NEW` looks for results that got larger, with pictures and with [animations that change their
character](turns.mjs) in the middle.

**Ordinary pictures.** [ordinary.mjs](ordinary.mjs) draws photos, screens, text, charts, icons, scans and recordings in the sizes
that people use. [relations.mjs](relations.mjs) has properties for them that compare results with each other, so nobody has to know the right
one. Two more programs search with these pictures, and also look at the time. Run both with `node --no-liftoff`:

- `versions.mjs OLD NEW` compares two copies of `dist/`: larger files, more time, or a worse look. Not each line that it prints is a
  mistake: a new version may make better files that are a bit larger.
- `slowest.mjs DIST` begins with random pictures, and then changes the slowest ones a little, again and again.

**Damaged files and the memory:** `states.mjs` converts valid and damaged files of all formats, with modules that `states.sh`
builds. It looks for wrong accesses, blocks that are never free again, conversions without an end, requests for memory that
fail, and anything of an earlier picture in a result. `native/test/readers/states.mjs` runs a few thousand examples. For a
longer search, start `node test/properties/states.mjs MODE --seconds 1800 --jobs 4 --seed N`. Its first lines say what the
modes are. `states-planted.mjs` plants mistakes for it. What a damaged file looks like isn't tested.

**What it never reaches:** `coverage.mjs` counts how often each condition in `native/` is true and false during the search,
and does the same for each branch of the module in the package. There, a function in C can have become several ones, with
branches for vectors of their own. `node test/properties/coverage.mjs build`, then `run OUT`, then `report OUT` lists what is
never or rarely taken. `also OUT NAME -- COMMAND` counts for other tests that use `dist/`, such as those of the readers.
After adding a kind of picture or option, look whether the code that it is for runs now.
