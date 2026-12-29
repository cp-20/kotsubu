# Benchmark pages

Two pages for people who choose a package: [in a Worker](https://cp-20.github.io/kotsubu/)
next to wasm-image-optimization, and [on a server](https://cp-20.github.io/kotsubu/compare.html)
next to sharp and FFmpeg. Both tell the same story in the same order, with the same parts:

| Part | Question |
| --- | --- |
| The first screen | Which one is faster, and by how much? And its memory, quality and file size? |
| Speed | How long does the usual picture take? And one of my format? |
| Memory | The same for the memory that a picture needs |
| Quality | Does the result look as good? What does a score mean? |
| File size | How many bytes does it have? |
| What isn't good yet | When should I take another one, or wait? |
| The other page | And where I run it? |
| All numbers, closed | Each kind of picture, other sizes, the method, and every picture |

Each measure has a title that says who is better, a large pair of bars for all pictures, and
then a row for each format of the source: JPEG, PNG, WebP, AVIF, GIF and SVG. The results differ
much more between formats than between packages, so one number never stands alone.

The first page also says how many pictures fit into the 10 ms of the free plan, after the four
measures. The second one also has Go and other runtimes.

Kotsubu (小粒) means a small grain, so one grain is one picture. It falls when its picture is
done, and both pages show one real second.

The picture in both READMEs is the first screen of the first page. The table below it has the
rows by format.

## Look

- One bright thing on each page: the grains on the dark green tray, in light and
  dark mode alike. The rest is quiet, and only the most important number of a
  section is large.
- `page.css` has all colors, and `parts.mjs` all parts. Green is Kotsubu, gray is everybody
  else. A difference that isn't good for us is gray, too.
- Bricolage Grotesque for titles and large numbers, the letters of the system for the
  rest. The page contains the font, with only the letters that it needs.
- A title on the left and its content on the right, and below each other on a phone.

## Review checklist

- On the first page, compare with the latest version of wasm-image-optimization only.
- Each title says what the numbers say. The code calculates it, so that it's
  still right after the next run, also if another program is better then.
- A bar starts at 0. If one is much longer than the others, it has a gap instead of
  making the others tiny. There is no logarithmic axis.
- Both pages say what isn't good yet in one place, after the four measures. The code finds
  these places in the numbers, so one appears as soon as another program is better.
- A factor is the median of the factors of all pictures, not the ratio of two medians. The page
  says so, because the bars next to it are medians.
- A picture that a package refuses counts as too slow for it, but in no median.
- Choose the pictures to look at by a rule, not by their look.
- Name everything where it is. Say where a time comes from: measured, or our
  estimate for Cloudflare.
- Numbers to look up are in a table, with the three programs next to each other.
- All numbers are there without motion, and the second page also works without its script.
- A page is one file and works without a network. It has no local path and no
  account in it.
- Look at it in light and dark, at 360, 390, 768, 1100 and 1280 pixels, with all parts
  open, too. It also works with the keyboard.
