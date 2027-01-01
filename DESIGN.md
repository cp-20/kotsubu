# Website

[The front page](https://cp-20.github.io/kotsubu/) is for everybody who sees Kotsubu for the first time. It shows
instead of telling, with fewer than 200 words, and a test counts them:

| Part | What it shows |
| --- | --- |
| One second | A wall of real pictures that grows in real time, next to that of wasm-image-optimization |
| In and out | The same photo before and after, with a slider between them |
| Sharp screens | A photo with and without `dpr`, as large as on a phone |
| Try yours | Kotsubu itself, running in the page |
| Four numbers | Speed, memory, code and file size, as circles of these sizes |
| The code | All that a Worker needs, as in the README |

Two pages have the numbers, for people who choose a package:
[in a Worker](https://cp-20.github.io/kotsubu/numbers.html) next to wasm-image-optimization, and
[on a server](https://cp-20.github.io/kotsubu/compare.html) next to sharp and FFmpeg.
Both tell the same story in the same order, with the same parts:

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

The page about Workers also says how many pictures fit into the 10 ms of the free plan, after the four
measures. The one about servers also has Go and other runtimes.

The picture in both READMEs is the first screen of the front page, with a square for each picture,
and the numbers to remember. The table below it has the
rows by format.

## Look

- Black, white and one color, `#d4ff3a`. It is Kotsubu, and gray is everybody else. Nothing else has a color, apart from
  the pictures.
- One large thing at a time. Whole surfaces change their color, without boxes, shadows or ornaments.
- Real pictures instead of symbols. Nothing moves only to move: a tile appears when its picture is done.
- `front.css` is for the front page, `page.css` for the other two, and `parts.mjs` has all of their parts. A difference that isn't good for us is gray, too.
- Bricolage Grotesque for titles and large numbers, the letters of the system for the
  rest. Each page contains the font, with only the letters that it needs.
- A title on the left and its content on the right, and below each other on a phone.

## Review checklist

- In a Worker, compare with the latest version of wasm-image-optimization only.
- Each title says what the numbers say. The code calculates it, so that it's
  still right after the next run, also if another program is better then.
- A bar starts at 0. If one is much longer than the others, it has a gap instead of
  making the others tiny. There is no logarithmic axis.
- Both pages with numbers say what isn't good yet in one place, after the four measures. The code finds
  these places in the numbers, so one appears as soon as another program is better.
- A factor is the median of the factors of all pictures, not the ratio of two medians. The page
  says so, because the bars next to it are medians.
- A picture that a package refuses counts as too slow for it, but in no median.
- Choose the pictures to look at by a rule, not by their look.
- Name everything where it is. Say where a time comes from: measured, or our
  estimate for Cloudflare.
- Numbers to look up are in a table, with the three programs next to each other.
- All numbers are there without motion and without a script.
- Both pages with numbers are one file and work without a network. No page has a local path or an
  account in it.
- Pictures on the front page have no logo, no face that somebody could recognize, and a license that allows
  it. Each page has a link to their authors.
- Look at all of them at 360, 390, 768, 1100 and 1280 pixels, with all parts
  open, too. It also works with the keyboard.
