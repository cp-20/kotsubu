# Benchmark pages

Two pages for people who choose a package: [in a Worker](https://cp-20.github.io/kotsubu/)
and [on a server](https://cp-20.github.io/kotsubu/compare.html). Each one has one
thing to remember, which the title says and the first screen shows. Everything
below answers the next question, and the numbers behind it are closed at first.

Kotsubu (小粒) means a small grain, so one grain is one picture. It falls when its
picture is done. On the first page, that shows how many are done after 10 ms, 300
times slower than in reality. On the second one, it is one real second.

| First page | Question |
| --- | --- |
| The grains | How many pictures fit into the 10 ms of the free plan? |
| So many times as fast | And time, size, quality and memory? |
| From … to … | Does my kind of picture fit? And my format and size? |
| With 20 ms | What do I get from more time? |
| The points of quality | What does a score mean? |
| All numbers, closed | Each kind, other sizes and formats, the method, and every picture |

| Second page | Question |
| --- | --- |
| The grains | How much faster than sharp and FFmpeg? |
| Its files | Smaller, too? |
| When to take another one | Where are the others better? |
| Faster for … | Also for my kind of picture? |
| Little to install | What does it need on my server? |
| In Go | How fast is it without Node.js? |
| Options, and the version before | Which one should I change? What do I get from an update? |

The picture in both READMEs is the first screen of the first page.

## Look

- One bright thing on each page: the grains on the dark green tray, in light and
  dark mode alike. The rest is quiet, and only the most important number of a
  section is large.
- `page.css` has all colors. Green is Kotsubu, gray is everybody else.
- Bricolage Grotesque for titles and large numbers, the letters of the system for the
  rest. The page contains the font, with only the letters that it needs.
- A title on the left and its content on the right, and below each other on a phone.

## Review checklist

- On the first page, compare with the latest version of wasm-image-optimization only.
- Each title says what the numbers say. The code calculates it, so that it's
  still right after the next run, also if another program is better then.
- A bar starts at 0. If one is much longer than the others, it has a gap instead of
  making the others tiny. There is no logarithmic axis.
- The second page says where the others are better before the first chart of our speed,
  and finds these places in the numbers.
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
