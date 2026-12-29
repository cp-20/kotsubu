# Benchmark page

The [published page](https://cp-20.github.io/kotsubu/) answers these questions
from top to bottom. Nothing has to be chosen before a number is visible.

| Section | Question |
| --- | --- |
| The title and one dot for each picture | How many pictures fit into the 10 ms of the free plan? |
| What to expect for your kind of picture | How do time, size, quality and memory compare, for my kind? |
| What the difference in quality looks like | What does a score mean? |
| Other limits | What do I get from more time? |
| Will your picture fit into 10 ms? | What about my format and size? |
| More numbers, closed at first | Other sizes and formats, the method, and every picture |

The picture in both READMEs has the first answer and three numbers.

A second page, docs/compare.html, is for those who don't use a Worker. The first
one only has a link to it, so that it stays short.

| Section | Question |
| --- | --- |
| On a server | Do I take this, sharp or FFmpeg? Where are the others better? |
| Another runtime | How fast is it in Go, Rust or another browser engine? |
| Options | Which one should I change? |
| 0.4.0 | What do I get from an update? |

## Review checklist

- On the first page, compare with the latest version of wasm-image-optimization only.
- Show all measures of a kind at once, with our bar above the other one. Also
  show where the other package is better.
- Each title says what the numbers say. report.mjs and app.mjs calculate it, so
  that it's still right after the next run.
- A bar starts at 0. If a few are much longer than the others, they have a gap
  instead of making the others tiny. There is no logarithmic axis.
- A picture that a package refuses counts as too slow for it, but in no median.
- Choose the pictures to look at by a rule, not by their look.
- The second page has no script. It says where the others are better before the first
  chart, in letters of the same size, and compare.mjs finds these places in the numbers.
- Use one accent for Kotsubu, gray for the other package, an outline for a third one, and one more shade of
  the accent only for the table of formats. Name everything where it is.
- Say where a time comes from: local workerd, or Cloudflare.
- The page is one file and works without a network. It has no local path and no
  account in it.
- Look at it in light and dark, at 360, 390, 730, 1000 and 1280 pixels: five
  measures next to each other on a computer, three columns on a tablet, and two on
  a phone. It also works with the keyboard, and a table has all numbers.
