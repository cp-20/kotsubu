# Changelog

## 0.22.0

### More pictures at the same time in Node.js, Bun and Deno

- **`convert()` of `new Kotsubu(node())` uses all CPUs but one.** Until now, there were never more than four threads. With 8 CPUs of an Intel Core i9-10980XE, it made
  1,145 WebP files with 360 pixels in a second, and 757 before. With 17, it was 2,390 and 935. If a container has little memory, there are fewer threads.
- **Threads need about half the memory,** because they let go of each source as soon as its picture is ready: with three of them on an EPYC 7763, a process that makes WebP files with 360 pixels takes 192 MB in place of 382. The pixels for an AVIF file go at once, too, also without threads.
- **The first page is ready sooner with many CPUs.** Only four threads start at once, and more of them if the work doesn't end.
- **A server in a small container isn't ended any more.** With 1 GB for 12 CPUs of an Intel Core i9-10980XE, Node.js 24, and 24 new pictures with 400 pixels at any time, `fetch()` of version 0.21.0 needed more
  than that, and the process was ended in both tries. Now it needs up to 728 MB.
- **In Deno, threads are more than ten times as fast.** With 8 CPUs of the same computer, Deno 2.7.14 made 1,204 WebP files with 360 pixels in a second, and 81 before, with 608 MB in place of 1,877. Deno takes very long to
  pass on a `Uint8Array`, so threads get the same bytes in another form.
- [How many threads there are, and how much memory they need](docs/api.md#threads).

### Cards and SVG files

- **SVG files inside of SVG files are drawn.** Until now, a logo, an icon or an emoji that was embedded as `data:image/svg+xml` was missing in the result, without an error. Programs such as
  draw.io and Satori write such files. They are as sharp as the rest of the drawing, count towards the same limits, and stay in the SVG that `optimize` returns. This changes no other SVG file.
- [Cards for social networks](docs/cards.md): how to make them with Satori, in a Worker and in Node.js.
- **Text in HTML inside of an SVG file no longer vanishes without an error.** Mermaid wrote the labels of its diagrams like that up to version 12, and only a browser can draw them. Now `convert` fails with
  `UNSUPPORTED_FORMAT` and says what helps, `optimize` returns the original, and `images.fetch()` sends it. If the file also loads something from elsewhere, as some of Mermaid do, `optimize` fails, too. Nothing changes for files that have another text for other programs, such as those of draw.io.
- **Variables of CSS in SVG files:** `fill="var(--fill, blue)"` was always black, and now has the color of the variable, or the one behind the comma.
- A Worker with `kotsubu` has 910 KB after gzip, and not 905. With `kotsubu/lite`, it's 600 and not 596. The Go package draws the same things.

## 0.21.0

### One class for everything that answers requests

**`new Kotsubu(cloudflare())` takes the place of `serve()`, and `images.fetch(request)` answers.** Everything that had to be put together is in the provider now: `cloudflare()`, or `node()` for Node.js, Bun and Deno. This is the whole Worker for the pictures of `example.com`:

```js
import { Kotsubu } from "kotsubu";
import { cloudflare } from "kotsubu/cloudflare";
export { Images } from "kotsubu/cloudflare";

const images = new Kotsubu(cloudflare());

export default {
  fetch: request => images.fetch(request, { origin: "https://example.com", widths: [400, 800, 1600] }),
};
```

**`serve()` is gone, so whoever uses it has to change their code.** [What to write in place of what](docs/moving.md). `convert()`, `optimize()`, `metadata()`, `placeholder()` and `warmUp()` of `kotsubu` stay.

- **The same class also converts single pictures:** `images.convert(photo, { width: 800 })` works in an object of Cloudflare or in a thread of Node.js.
- **A file of R2 can be the original as it is:** `source: () => env.BUCKET.get(name)`. So can a `Blob`, or bytes.
- **With `Cookie` or `Authorization` in a request, `source` runs each time.** So one address can have another picture for each visitor, and nobody gets that of somebody else.
- **Eight options are gone, and Kotsubu decides:** `patience`, `cacheControl`, `key`, `maxBytes`, `strip`, `objects`, `each`, and `accept` of `serve()`. Each of them is an error that says what to write.
- **A Worker with `kotsubu/cloudflare` only has the formats of its `Kotsubu`.** With `import { Kotsubu } from "kotsubu/lite"`, it has 300 KB less after gzip. Until now, it always had all of them.
- `kotsubu/custom` has the same class with the option `formats`, in place of `createKotsubu()`. Such a Worker for JPEG and PNG to WebP has 313 KB after gzip, and had 298.
- **`kotsubu/webp` and `kotsubu/avif` are gone.** Use `kotsubu/lite`, or [put the same formats together with `kotsubu/custom`](docs/moving.md#kotsubuwebp-and-kotsubuavif).
- `kotsubu/nodejs` is called `kotsubu/node` now, and `imagesBinding()` is in `kotsubu/cloudflare-images`.
- **Somebody else's queue, server or bucket can be a provider, too.** It needs one function. [How to write one](docs/provider.md)

### Fewer options

**`colors` and `cpuMs` are gone, `effort` says what both were mostly used for, and `lossless` is only `true`.** Whoever set none of these doesn't have to change anything: every file is the same, byte for byte. An option that is gone is the error `INVALID_OPTIONS`,
whose text says what to write instead.

| Until now | From now on |
| --- | --- |
| No `effort`, or `effort: "balanced"` | Nothing. The default is now called `"fast"`, and makes the same files. |
| `cpuMs: 10` | Nothing |
| `cpuMs: Infinity`, or a number above 10 | `effort: "balanced"`, which has as much time as it needs |
| `cpuMs` below 10 | Nothing, or `format: "webp"`, which takes the least time |
| `effort: "small"` | The same. With `cpuMs` next to it, leave that out. |
| `effort: "fast"` | Nothing. The shorter filter is gone: its files were 3 to 12 % larger, and it saved little time. |
| `colors` with any value | Nothing. For the color of each pixel in a JPEG file, `quality: 90` or more is enough. |
| `lossless: "auto"` or `false` | Nothing. Without it, Kotsubu takes the smaller kind of file. |
| `format: "auto"` with `accept` | Only `accept` |
| `format: "auto"` without `accept` | Nothing, for the same WebP file. [A `kotsubu/custom` without WebP](docs/moving.md#options-that-are-gone) needs `accept: null`. |
| `warmUp({ format: "auto" })` | `warmUp({ format: "avif" })` |

- **There is either `format` or `accept`,** and `accept` alone says that Kotsubu picks the format. Both together are an error.
- **`"balanced"` means something else now.** With `accept`, public animations with 1000 pixels take 46 % fewer bytes than without it, in 1.8 times the time, and still pictures 6 %. With a fixed `format`, it changes nearly nothing. [All numbers](docs/api.md#how-long-a-conversion-should-take)
- `images.fetch()` and `kotsubu/astro` still take as much time as they need if you set no `effort`.
- **The Go package has the same options:** `Effort` is `Fast` (the default), `Balanced` or `Small`, `Lossless` is a `bool`, and `Colors`, `CPUTime` and `Unlimited` are gone. Write `Effort: kotsubu.Balanced` in place of `CPUTime: kotsubu.Unlimited`, and
  `Lossless: true` in place of `kotsubu.Exact`. `AutoFormat` is gone, too: `Accept` alone is enough.

### Smaller pictures for a whole website

**`images.fetch(request)` without `origin` and `source` makes the pictures of your own website smaller, and no page has to change.** For a website whose domain is on Cloudflare, a Worker of five lines is enough, also on the free plan. `/photo.jpg` stays `/photo.jpg`, and browsers that show AVIF or WebP get such a file there. 30 public photos
became 73 KB on average and not 338, and 12 screenshots 11 KB and not 222, with the same number of pixels. [How to use it, and what visitors notice](docs/website.md)

- It also works in Node.js, Bun and Deno.
- **Pictures behind a login stay as they are,** and nobody else gets them. Your website still decides for each request who may see what.
- The first visitor in a data center waits for the new pictures, for 0.5 to 0.8 s on a page with 42 of them, and everybody else for 4 to 10 ms more than before.
- **Each request for a picture counts for the free plan then,** which has 100,000 in a day. For static files of a Worker, these were free before.

### Pictures for visitors from many cities

**On Cloudflare, data centers near each other can share their pictures.** Until now, each of them made a picture again for its first visitor. If somebody nearby has it, this visitor of a photo of 5 MB now waits for 103 ms and not 347, and gets the smaller file
at once. Export `Pictures` from `kotsubu/cloudflare`, and add one line to the configuration. [How it works, who needs it, and what it can cost](docs/cloudflare.md#visitors-from-many-cities)

- Your own code still runs for every request, so it can still decide who may see a picture.
- The first visitor of a region waits for about 0.04 s more.

### Nobody makes the same picture again

**With the new option `keep`, results stay when their time in the cache is over.** Until now, somebody waited for the same conversion again after that, which is every four hours for Next.js, and every day if nobody has said anything else. Now the next visitor gets the old file at once, and then
Kotsubu asks the source if it's still the same. On Cloudflare, this visitor waited for 35 ms and not
148 if somebody had been there two minutes before. After 12 minutes without anybody, it was 57 and not 169 ms for the first picture of a page, and 31 and not 188 for the next one.

- **On Cloudflare,** `cloudflare({ keep: true })` keeps them in the storage of a Durable Object, also on the free plan. `withImages()` for Next.js and `kotsubu/astro` have this option, too.
- **In Node.js, Bun and Deno,** `node({ keep: "./pictures" })` keeps them in a folder, also after a restart.
- It's off unless you turn it on. [How old a file can be, what never stays, and the limits](docs/serve.md#keep-what-is-made)
- A file of R2 now passes on its `ETag`.

### Smaller files for busy pages, too

**If there was no time for [the smaller file](docs/serve.md#smaller-files-when-nobody-waits), it now comes ten minutes later.** Until now, the cache kept the larger one as long as `Cache-Control` says, which is a day if nobody has said anything. That happened with many
large photos on a page: with one thread for all objects, 24 of 30 kept their first file. Now the next visitor after ten minutes still gets that one at once, and then, when nobody waits, all 24 became smaller within 15 s. The page then had 3.4 % fewer bytes with 1000 pixels, and 5.4 % with 360. On Cloudflare, where more of them
find time at once, 11 and 9 of the 30 became smaller later, for 1.6 % and 2.5 %.

- This is for `cloudflare()` and `node()`. The source is read once more for it.

### The first picture after a while comes sooner

**On Cloudflare, an object starts while the source is on its way,** and not only when it's there. After 12 minutes without any visitor, a photo was ready 78 ms after its source had answered, and not 127, in the median of 40 each.
Right after an upload of the Worker, it was 55 ms instead of 115. The source answered after 0.15 s. If it's there at once, less is saved. [More about it](docs/cloudflare.md#how-it-works)

- Such a picture takes one more request to an object. Nothing changes for pictures that are in the cache, and for objects that have just answered.

### Visitors who scroll

**No new picture waits for the smaller file of another one any more.** [Such a file](docs/serve.md#smaller-files-when-nobody-waits) can take more than a second, and until now, an object made it whenever nobody had come for half a second. So somebody who scrolled often came right after that. We asked Cloudflare for 42 new
pictures, always six and then a second without any, eight times each. Both have everything else of 0.21.0:

| | Before | Now |
| --- | ---: | ---: |
| Pictures that took more than 0.5 s | 53 of 336 | 13 |
| 9 of 10 pictures came within | 0.74 s | 0.30 s |

- Other objects make the smaller files now, with the same class, so your configuration doesn't change. Each picture still needs two calls.
- **`node()` on a computer with one or two CPUs** has one thread for both, so it waits for two quiet seconds. With three threads, nothing was slow before, either.

### Photos next to large GIF files

**On Cloudflare, photos don't wait for large animations any more.** A GIF file can need several seconds, and until now, photos on the same page could get the same object, behind it. Now animations with 256 KiB or more have 16
objects of their own. We asked Cloudflare for 10 GIF files of 2.8 to 7.3 MiB and 20 photos at once, 12 times, in Japan, the USA and Germany. These are the times until the Worker had the new file:

| | Median before | Now | 9 of 10 before | Now |
| --- | ---: | ---: | ---: | ---: |
| The photos | 3.0 s | 0.38 s | 9.0 s | 0.77 s |
| The GIF files next to them | 5.3 s | 3.1 s | 11.7 s | 4.9 s |
| 30 GIF files alone | 11.2 s | 4.4 s | 21.0 s | 8.7 s |
| 30 photos alone | 0.51 s | 0.47 s | 1.0 s | 0.97 s |

- **Files that stayed as they were:** 2 of these 1,080 before, because requests had waited too long for an object, and none now.
- **You don't need to change anything.** They use the same class.
- That is also for animated WebP, AVIF and PNG files. Their first bytes say that they move.
- **Objects that share a thread have at most 32 MiB of sources together,** and not 16 for each of them. On Cloudflare, each one mostly has a thread of its own.

## 0.20.0

**Kotsubu doesn't read HEIC files any more.** HEVC, the codec in them, has patents. Nothing else changes: all other files become the same results, byte for byte.

- **A HEIC file is the error `UNSUPPORTED_FORMAT`,** with a message that says what to do. `kotsubu/read/heic` is gone, and so is the format `"heic"` in the types and in `accept`.
- **If people send you photos of iPhones,** a form can ask for JPEG files, or you make them before. [How that works](docs/api.md#heic-photos)
- **`serve()` treats HEIC files as all others that it can't convert:** visitors get them without what the camera has written, or the answer 415. [What is gone](docs/serve.md#what-originals-dont-tell)
- **A Worker with `kotsubu` has 904 KB after gzip, and not 970.** All other entries are as large as before, or up to 1 KB smaller.
- Threads don't share the work for one picture any more, because only HEIC photos allowed that. Each picture still has a thread of its own with `kotsubu/nodejs`, `kotsubu/browser` and `threads()`.

## 0.19.0

### `serve()`

**Pictures that can't be converted don't tell any more where they were taken.** Visitors get them with the same pixels, but without what the camera has written, and without a film or a second photo behind the first one, as phones
add them. [What is gone](docs/serve.md#what-originals-dont-tell)

- **TIFF files, and HEIC files of Samsung phones, get the answer 415 if they can't be converted.** Until now, visitors got them as they were. Most browsers can't show them anyway.
- **`serve({ strip: false })` sends everything as before.**

**Visitors don't wait for several [second files](docs/serve.md#smaller-files-when-nobody-waits) any more.** `kotsubu/cloudflare` makes smaller AVIF files when nobody waits. Once it had begun, it made all that were left
without a break, and who came meanwhile waited for all of them. Now it looks for visitors after each one, and only begins when nobody has come for half a second.

- On Cloudflare, the slowest of 320 photos took 1.3 s instead of 3.0 s, on pages that followed each other. The median stayed at 0.16 s, because each object had a thread of its own there.
- Where all objects share one thread, as with `wrangler dev`, the median was 0.6 s instead of 5.8 s, with 2 s between two pages.
- On such a thread, with a new page every two seconds, 35 of 50 pictures got a second file, and not all 50, because it has to begin within 20 s. The others keep their first file.

### Large JPEG photos are converted while they come

**Large JPEG files become small ones while they come.** Before, nothing began until the last byte was there, and the file had to fit into memory twice. Now they are never in memory as a whole.

- **JPEG files can have 256 MiB, and not only 32,** with `convert` and `serve()`. It's still 32 MiB for progressive files, for `colors: "fine"`, for results above 4 megapixels, and for all other formats.
- **Files above 8 MiB don't wait for each other any more** with `kotsubu/cloudflare`, if they are such photos. Up to four come at the same time.
- **`threads()`, `kotsubu/nodejs` and `kotsubu/browser` begin early, too.** A photo that comes with 9 MB/s was ready 31 ms after its last byte, and not 65, for one of 50 megapixels with 1000 pixels as AVIF. With
  eight photos at the same time, the process needed at most 221 MiB, and not 321. This is for an Intel Core i9-10980XE.

### HEIC photos are converted while they come

**While a photo of an iPhone is still on its way, `convert` already works on the part that is there.** Such a photo consists of 48 cells, and each one becomes pixels as soon as it has arrived.
Only a few ms of work are left after the last byte. This needs a stream with at least 256 KiB, such as the body of a request or of `fetch()`. Results have the same bytes as before.

| A photo with 12 megapixels, sent with 100 Mbit/s | After the last byte, before | Now |
| --- | ---: | ---: |
| WebP with 360 pixels | 110 ms | 7.1 ms |
| AVIF with 1000 pixels | 165 ms | 34 ms |

These are times on an AMD EPYC 9V74.

- **A visitor who uploads a photo waits less:** in workerd, with 3.9 MB that came with 9 MB/s, the picture was there after 0.51 s, and not after 0.73.
- **It needs less memory,** because the bytes of a cell go as soon as it is decoded. For a photo with 3.9 MB and a result with 360 pixels, the module had 64 pages of 64 KiB, and not 91. With 48 megapixels and 8.7 MB, it was 91, and not 170.
  That is also so if you give `convert` all bytes at once.

### Animated GIF files are converted while they come

**`convert` begins with a large animated GIF file as soon as its first frames are there.** Until now, it waited for the last byte. Now only the last frames are left to do then.
This works for streams of files above 1 MiB that become WebP, AVIF or PNG files. The results are the same, byte for byte.

This is how long it took until the result was there, in workerd on a server of ours. The files are public recordings, which another server sent in 1, 2 or 5 s:

| | Comes in | Before | Now |
| --- | ---: | ---: | ---: |
| 7.7 MB, 250 frames, to WebP with 800 pixels | 1 s | 1.62 s | 1.12 s |
| | 2 s | 2.62 s | 2.12 s |
| | 5 s | 5.65 s | 5.15 s |
| 5.8 MB, 92 frames, to AVIF with 360 pixels | 1 s | 1.69 s | 1.03 s |
| | 2 s | 2.66 s | 2.04 s |
| | 5 s | 5.65 s | 5.07 s |
| 3.0 MB, 178 frames, to AVIF with 360 pixels | 1 s | 1.46 s | 1.02 s |
| | 2 s | 2.45 s | 2.02 s |
| | 5 s | 5.45 s | 5.02 s |
| 5.8 MB, 92 frames, to WebP with 360 pixels | 1 s | 1.34 s | 1.09 s |
| | 2 s | 2.35 s | 2.10 s |
| | 5 s | 5.34 s | 5.10 s |

- **If the source comes at once, nothing changes.** What is saved is the time for the conversion, as far as the source takes longer than that.
- **`kotsubu/cloudflare` still waits for the last byte of a GIF file.** Such a file can keep an object busy for seconds. In a trial where they began early, Cloudflare ended far more objects if many large
  ones came at once. It can still happen, as before: 1 of 350 visitors got the GIF file as it was, and 2 of 420 with version 0.18.0.
- **Sometimes the work begins again,** if a late frame shows that another format or way is right. If the last frame of a file is the first one with a transparent pixel, the result comes as late as before,
  and takes twice as much CPU time. None of the 28 recordings did that, but one had so many pixels that it changed its effort on the way, and took twice as much CPU time, too. If you pay for CPU
  time and nobody waits, give `convert` all bytes at once.
- **`convert` doesn't know how long a stream is.** So with `format: "auto"` and the usual `cpuMs`, it only begins early with files that have too many frames for AVIF. `format: "webp"` and `"avif"` always do.
- The file is only once in memory, and not twice. That saves as many bytes as the file has.
- **The memory of a module grows by at most 1 MiB more than it needs.** Before, it was a fifth more. This is for all formats: 170 conversions of public files, each in a new instance, had 4 % less memory
  together and took as long. A recording with 1920 × 1080 pixels has 33.9 MiB at 1000 pixels, and not 40.2.
- Files below 1 MiB, files with one frame, `optimize`, `metadata` and `frame` work as before.

### Photos of iPhones in a third of the time

**With `import { convert } from "kotsubu/nodejs"`, a HEIC photo of an iPhone takes 39 ms and not 119,** and the thread that asks for it stays free. Up to four threads decode such a photo together.
Results have the same bytes as before. [How long each number of threads takes, and how much memory](docs/api.md#threads)

| Photos with 12 megapixels, as WebP files with 360 pixels | One photo | The first one in a new process | Other code waits for at most |
| --- | ---: | ---: | ---: |
| `kotsubu` | 119 ms | 313 ms | 280 ms |
| `kotsubu/nodejs` | 39 ms | 212 ms | 5 ms |

These are medians of 12 photos on an Intel Core i9-10980XE.

- **`threads()` for `serve()` does that, too,** with the threads that have no work. A photo takes 53 to 56 ms and not 125 to 142 with four threads, and the process needs no more memory.
- Cloudflare Workers have no threads, so nothing changes there.

### Smaller photos before an upload

**`kotsubu/browser` converts pictures in a web page, also HEIC photos of iPhones,** and the page stays usable meanwhile. It works with Vite and webpack, and without a bundler, in Chrome, Firefox and Safari. [How to set it up](docs/api.md#in-web-pages)

### Something to see before the picture is there

**The new function `placeholder()` makes a tiny blurred picture that fits into the HTML.** So visitors see the colors and the rough shape at once, and nothing moves when the picture arrives:

```js
const { dataURL, width, height, color } = await placeholder(input, { width: 800 });
```

- **The `data:` URL has at most 260 characters.** Those of plaiceholder have 430 in the median of 118 public pictures, and their colors are further off.
- It works for all formats, animations, transparent pictures and `fit: "cover"`, and as `blurDataURL` in Next.js.
- It took 1.4 ms in the median of 275 public pictures on an EPYC 9V74, and 8.4 ms for photos of phones with 12 megapixels.

[How to use it](docs/api.md#placeholderinput-options)

### Also new

- **Our modules work in Safari, too.** It doesn't know relaxed SIMD, so `kotsubu/browser` puts other instructions in their place while it loads them. It also avoids what compilers of older versions get wrong.
  The files are the same. They take longer than with relaxed SIMD: WebP files up to 8 %, AVIF files of photos with 1000 pixels 6 to 10 %, and those of screenshots, charts and drawings 14 to 21 %.
- In a version of Bun before 1.5, the error says now which one is needed. Before, it was only "The image codec failed."
- **All functions take a `Blob`,** such as a file of a form. Before, this needed `blob.stream()`.
- `threads()` also works if Node.js runs with `--input-type`, and its threads don't load what `--import` names any more.
- HEIC files that mix cells with different settings could have a few wrong pixels where two cells meet. None of 330 public HEIC files has such a place.
- Workers are 4 to 8 KB larger after gzip, mostly because of the code that converts files while they come. One with everything has 970 KB, and not 962.

## 0.18.0

### Pictures in Astro and Next.js

**With one line in the configuration of Astro, `<Image>` and `<Picture>` get their files from Kotsubu:** `integrations: [kotsubu()]` of `kotsubu/astro`. It makes them while the website is built, and for
pages on demand, on Cloudflare and in Node.js. [How it works, and what differs from sharp](docs/astro.md)

**`next/image` gets them, too,** with two lines for vinext, and a small file for OpenNext. All others can use a route of their own, also in the edge runtime of Next.js. [All three ways](docs/next.md)

- There is no limit for the number of pictures, as Cloudflare Images has on the free plan.
- Results stay in the cache, and later visitors get smaller files. With Cloudflare Images, vinext 1.4.9 and OpenNext 1.21.2 ask for every picture again, unless you add a cache yourself.
- We have tried all three once on Cloudflare, on the free plan.

**`imagesBinding()` of `kotsubu/cloudflare` has the methods of the binding for Cloudflare Images,** for code that calls `env.IMAGES`. [What it can do](https://github.com/cp-20/kotsubu/blob/v0.19.0/docs/serve.md#in-place-of-the-binding-for-cloudflare-images)

### `serve()`

- **`serve({ convert, maxBytes: 1_000_000 })` leaves larger files as they are,** also those that don't say their size. [How it works](https://github.com/cp-20/kotsubu/blob/v0.19.0/docs/serve.md#no-large-files)
- **`patience` sends the original if a conversion takes too long,** and the smaller file to the next visitors. Originals can tell where a photo was taken, so this is only for you to turn on. [How it works](https://github.com/cp-20/kotsubu/blob/v0.19.0/docs/serve.md#if-nobody-should-wait-long)
- **Visitors of a new Worker on Cloudflare get smaller files right from the start.** Before, 17 of 101 got the picture as it was, and now none of 99: if a Durable Object can't start, or hasn't after 0.7 s, another one makes the picture. Workers that exist already never had this problem in our tests. [What we measured](docs/limits.md#the-first-half-minute-of-a-new-worker)
- **`heavy` can call the `convert` of any entry** in TypeScript: `heavy: ({ body, options }) => convert(body, options)` was an error with `kotsubu/lite` and `createKotsubu()`.
- **A `heavy` that fails at once leaves no error in the log of a Worker any more.** The answer was right, but with a `compatibility_date` before 2026-03-03, the log also had an unhandled rejection.
- [How to use it with Workers Cache](https://github.com/cp-20/kotsubu/blob/v0.19.0/docs/serve.md#workers-cache), which answers before your Worker runs.

### Half the memory after `warmUp()`

**A Worker that calls `warmUp()` keeps 3.1 MiB of linear memory for most pictures, and not 6.1.** It wrote to 8 MiB in advance, and then nobody got that memory back. Now it only keeps what its own pictures
need. In local `workerd` on an EPYC 9V74, the whole process has 3 MB less, and starts about 2 ms sooner.

- For a picture that needs more, such as a photo with many megapixels, the first one in each new isolate takes about 1 ms longer. All others, and all later ones, take as long as before.

## 0.17.0

### Photos of iPhones

**Kotsubu now reads the HEIC photos that iPhones and Samsung phones make, with 12, 48 and even 200 megapixels.** Before, files with more than 4 megapixels were refused,
so that only reduced copies of such photos worked. The library for HEIC is gone. Our own code reads these files now.

| Public HEIC files | | Before | Now |
| --- | ---: | ---: | ---: |
| Photos of iPhones and iPads | 66 | 3 | 64 |
| Photos of Samsung phones | 13 | 0 | 13 |
| Photos of Sony cameras | 12 | 1 | 12 |
| All, also test files of other programs | 342 | 180 | 288 |

Two of the photos of iPhones end too early. Most of the others that don't work are damaged, or movies, or don't say which picture is the main one.

**A photo of 12 megapixels takes about 105 ms** for a WebP file with 360 pixels, in the median of 51 photos of iPhones on an EPYC 9V74. That is too long for a Worker
on the free plan, but [a Durable Object](https://github.com/cp-20/kotsubu/blob/v0.19.0/docs/serve.md#cloudflare-workers) has the time.

- **The module for HEIC has 63 KB after gzip,** and not 291.
- **No part of the package has the LGPL any more.** Only the library for HEIC had it. So `dist/relink/` is gone, too.
- A photo of 12 megapixels needs 9 MiB of memory for a result with 360 pixels, and one of 48 megapixels 8 MiB.
- Photos of cameras by Sony and Canon work, too: 10 bits, and colors for 2 × 1 pixels.
- Files that refer to other pictures, as in movies, still fail with `UNSUPPORTED_FORMAT`.
- Where pixels share their colors, these now change smoothly from one to the next, as in AVIF files. Before, they changed in steps of two pixels. So edges between strong colors look different, mostly if a picture keeps its size.

### Cut pictures to a shape

**With the new option `fit: "cover"`, a picture fills `width` and `height`, and what is too much is cut off.** `position` says which part stays, as `object-position` does in CSS:
`{ width: 1200, height: 400, fit: "cover", position: { y: 0.3 } }` makes a banner with a bit more of the upper part, where people's heads usually are.

Most of what is cut off isn't read or made smaller first. So this also saves time and bytes, here for 24 public landscape photos and all files together, on an EPYC 9V74:

| | All of the picture | With `fit: "cover"` | Time | Bytes |
| --- | ---: | ---: | ---: | ---: |
| 1200 × 400 | 22.4 ms | 14.4 ms | -36 % | -47 % |
| 640 × 360 | 11.9 ms | 10.5 ms | -11 % | -18 % |
| 360 × 640 | 14.1 ms | 11.9 ms | -16 % | -57 % |
| 320 × 320 | 7.8 ms | 7.4 ms | -5 % | -24 % |

- HEIC photos of phones consist of cells, and nobody decodes those outside of the part. In the median of 27 public photos with 12 megapixels, 1200 × 400 takes about a third less time.
- It works for all formats, animations, turned photos and SVG, with `dpr`, and in `optimize` and `metadata`. In `kotsubu/serve`, the height follows from `?w=`, so the shape stays. The Go package has `Fit` and
  `Position`.
- A small picture doesn't grow. It only gets the shape.
- We don't look for the best part. For 112 public pictures, a fixed `y: 0.3` lost what matters less often than `attention` of sharp did. [The numbers, and when to use the middle](docs/api.md#cut-to-a-shape)
- Without `fit`, all files stay the same, byte for byte, and take no longer.

### Larger pictures

**PNG, WebP, TIFF and AVIF files can have 50 megapixels now, instead of 12 or 16.** Each side can have 16384 pixels instead of 8192, or 16368 in a WebP file. So panoramas and the screenshots of very long
pages fit, if the result has at most 8192 pixels on a side. Before, PNG and TIFF files with more than 12 megapixels also needed a result of at most 1024 pixels, and the usual orientation.

- **Most of these files need little memory,** because their rows are reduced one after the other. With 1,200 pixels, our files with 50 megapixels take 11 to 31 MiB, and an AVIF photo 40 MiB.
- **Some still need the picture as a whole:** interlaced PNG files, for example, which fit up to about 24 megapixels. If it's too much, `convert` reports `LIMIT_EXCEEDED`, as before.
- **All pictures that fitted before have the same bytes.**
- For JPEG files, nothing changes: 200 megapixels, with results of at most half the size above 50.

### Much smaller AVIF files if there is time

**With `effort: "small"`, a still AVIF file takes about 8 times as long as in 0.16.0. Photos are then about 10 % smaller than with the usual effort at the same look, instead of 4 to 5 %, and
screenshots and drawings 14 to 21 % instead of 3 to 5 %.** If you use `"small"` and want the time of before, add `cpuMs: 100`. Then only pictures with up to about 77,000 pixels,
such as 320 × 240, take the new way, and all others are made as before.

| `effort: "small"`, compared with the usual effort | Bytes: 0.16.0 | 0.17.0 | Time: usual effort | 0.16.0 | 0.17.0 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Photos, 360 pixels | -4.3 % | -9.7 % | 5 ms | 10 ms | 64 ms |
| Photos, 1000 pixels | -5.0 % | -10.4 % | 15 ms | 48 ms | 394 ms |
| Screenshots and charts, 360 pixels | -3.4 % | -14.3 % | 3 ms | 6 ms | 37 ms |
| Screenshots and charts, 1000 pixels | -4.4 % | -18.2 % | 11 ms | 24 ms | 181 ms |
| Drawings, 360 pixels | -4.1 % | -17.4 % | 3 ms | 6 ms | 39 ms |
| Drawings, 1000 pixels | -4.9 % | -20.6 % | 11 ms | 22 ms | 130 ms |

The bytes are for 80 points of SSIMULACRA 2, on average for 8 to 59 public pictures of each kind that we didn't use to develop this. The times are for whole conversions of 8 to 13 pictures on
an EPYC 9V74. Expect twice as much on Cloudflare.

- **The encoder now tries blocks of all shapes:** squares, halves, stripes and mixtures of them, each with many predictions and transforms. It counts the bits and the errors of each
  way, and keeps the best one.
- **Without a number for `quality`, files with `"small"` now look like those of the usual effort, and not better.** So all that is saved makes them smaller: the quality is up to 3 lower,
  also if `cpuMs` leaves only the time of before. 1,498 public still pictures with `accept` get 10 % smaller on average with 360 pixels, and 11 % with 1000. If they kept the quality of the usual effort,
  it would be 6 and 7 %. 23 of these 2,996 files get larger. With a number for `quality`, it stays as you say.
- **`kotsubu/serve` uses it when nobody waits,** see below.
- The slowest picture that we could make, noise with 6 megapixels, took 6.5 s on our server.
- **With the usual effort, nothing changes,** and animations stay the same with `"small"`, too.
- A Worker that writes AVIF files gets 35 KB larger after gzip.

### Exact files stay exact if they are about as small

**With `accept` and more time than usual, a file without losses now wins if it's up to a fifth larger than the AVIF file,** because it looks better. That is so with `effort: "small"`, in `kotsubu/cloudflare`
and with a higher number for `cpuMs`. Until now, only the bytes counted there, so a drawing could lose 14 points of SSIMULACRA 2 to save less than 1 % of its bytes.

| 1,498 public still pictures, with 360 and with 1000 pixels | `effort: "small"` | `cpuMs: Infinity` |
| --- | ---: | ---: |
| Results that become files without losses, or with fewer colors | 161 of 2,996 | 190 |
| Their points, on average | +9.6 | +10.3 |
| Bytes of all results | +0.11 % | +0.13 % |
| Time of screenshots and drawings with 1000 pixels on an EPYC 9V74 | 132 → 132 ms | 13.0 → 13.5 ms |

- **So more line drawings and screenshots become WebP.** With `"small"`, 72 of the 161 keep each pixel exactly as it was. In the others, colors that are nearly the same become one.
- Two of them, the same picture in both sizes, lose 1.3 points with `cpuMs: Infinity`. All others look better or the same.
- **Some files had losses for nothing:** 15 and 21 of these results get no larger. Kotsubu hadn't even tried a file without losses, because its guess was up to eight times too large. These
  are pictures with thin slanted lines, drawings with a few large shapes, and small screenshots.
- **With the usual settings, hardly anything changes.** The limit is a fifth there, too, instead of a quarter. That changes only 3 of the 2,996 results: two get 29 % smaller and look the same, and one gets 13 % smaller and loses 8 points.

### Visitors no longer wait for the smallest file

**With `kotsubu/serve`, the first visitor gets a usual AVIF file, and all later ones a smaller one.** An object of Cloudflare or a thread makes it with `effort: "small"` when it has nothing else to do, and the
cache only keeps it if it's smaller. [How it works](docs/serve.md#smaller-files-when-nobody-waits)

| `kotsubu/cloudflare` in `workerd` on an EPYC 9V74, 1,000 pixels | 0.16.0 | Only `"small"` | 0.17.0 |
| --- | ---: | ---: | ---: |
| One new picture with `accept`, median of 90 | 37 ms | 236 ms | 20 ms |
| A page with 30 new pictures, until all are there | 1.4 s | 10.1 s | 0.56 s |
| The bytes of these 30 files, for the first visitor and for later ones | 1,902 KB | 1,778 KB | 1,934 and 1,781 KB |

- **The Worker needs as much CPU time as before.** We haven't measured this version on Cloudflare itself.
- **In Node.js, Bun and Deno, `threads()` does the same.** Before, all files there had the usual effort. Now WebP, JPEG and PNG files are small at once, too: that takes about 2 ms more at most on average.
- **If you set `effort`, you get exactly that one,** and nothing comes later.
- A browser with the first file gets the second one when it asks again: each has its own `ETag`.
- **Many large sources at once need less memory,** because an object reads at most 16 MiB of them at a time. For a page with 30 photos of phones, 3.9 MB each, `workerd` takes about 130 MiB more than before it, and not 255. That page takes
  up to 6 % longer, and one with usual pictures the same time. With `threads(3)` in Node.js and 120 such photos at once, the process has 680 MiB at most instead of 1,140.
- **A cache or a `heavy` of your own goes on working.** But a cache can get a second file for the same key now. `serve()` has a new option `after`: if you take only `heavy` and `cache` of `cloudflare()`, take it, too.

### White stays white at the edge of AVIF files

**A product on a white ground no longer shows as a box on a white page.** An AVIF file could make its white a little darker up to the edge, such as 254 or 252 instead of 255. Now still
AVIF files keep the color at their edge if it's the same all around. We converted all such public pictures of ours to AVIF, with up to 360 and 1000 pixels:

| Files with one color at their edge | Files | Most of the edge has another color: 0.16.0 | 0.17.0 |
| --- | ---: | ---: | ---: |
| White or black, which has to stay exactly the same | 255 | 23 | 1 |
| Another color, which can be 2 off in red, green or blue after rounding | 99 | 5 | 0 |

- In the one that is left, the ground is narrower than 8 pixels. Its white is 254.
- **Only files of such pictures change.** Together, they get 0.2 % larger, and 0.9 % on average. 24 of the 354 get more than 5 % larger, which is at most 1 KB. All other
  AVIF files stay the same, byte for byte, and so do animations. It takes no more time.

### One frame of an animation

**With `frame: 0`, an animation becomes a still picture of its first frame,** such as for a list. It can have any format, also JPEG. Nothing reads the
other frames, so this is much faster:

| 132 public animations as WebP | All frames | `frame: 0` |
| --- | ---: | ---: |
| Fit into the 10 ms of a free Worker, up to 360 pixels wide and high | 35 | 128 |
| The same with 1000 pixels | 22 | 101 |
| Time with 360 pixels, median on an EPYC 9V74 | 17.3 ms | 1.8 ms |
| The same for 12 AVIF animations that we made of them, of which 3 are refused as a whole | 131 ms for the other 9 | 2.9 ms |

Other numbers work, too, but take longer: all frames before this one have to be read. [How it works](docs/api.md#one-frame-of-an-animation). The Go package
has the same as `Still` and `Frame`.

### Fixed

- **AVIF animations keep wide colors that only their AV1 data names.** FFmpeg writes such files if somebody sets wide primaries such as Display P3, but not the
  transfer function and the matrix, too. The result then looked paler than the source. Still pictures were right, and so were files of libavif, which always names
  the colors in the file as well. Of 17 public animations, none changes.

### Sizes

**A Worker with everything has 962 KB after gzip instead of 1,153,** because of our own code for HEIC. With `kotsubu/avif`, it has 369 KB instead of 329, because of the larger search for small files. All others are
3 to 5 KB larger.

## 0.16.0

### Large pictures on the free plan of Cloudflare

**`kotsubu/serve` answers requests for pictures.** It gets the source, converts it for this browser, and keeps the result in a cache. It only uses web standards,
so it runs in Cloudflare Workers, Node.js, Bun and Deno. [How to use it](docs/serve.md)

- **With `kotsubu/cloudflare`, a Durable Object does the work.** It has 30 s of CPU time for each picture, also on the free plan, where a Worker has 10 ms. So
  a picture doesn't have to fit into these any more: by our estimate, 67 % of our 1,649 public pictures did with 360 pixels. All of them get an answer now. 10 can't be converted with 360 or 1000 pixels,
  and come back as they are.
- **There is time for smaller files in an object,** so it uses `effort: "small"`. [What that changes](https://github.com/cp-20/kotsubu/blob/v0.19.0/docs/serve.md#cloudflare-workers)
- **With `kotsubu/nodejs`, threads do it,** so that other requests go on.
- **Or it's a function of your own,** for another Worker, a queue or another server.
- **On the free plan, a photo of a phone with 200 megapixels became an AVIF file in 2.5 s,** and one with 48 megapixels in 2 s. The Worker needed 2 to 4 ms for them.
- We sent 95 requests to Cloudflare with a free account. The Worker needed 2 ms in the median, and 8 at most. Two requests took 6 and 11 s, and 11 got the
  picture as it was. With eight at once to a new Worker, it needed 3 ms on average and 7 at most. [All numbers, and what went wrong](docs/limits.md#large-pictures-on-the-free-plan)

### Half the bytes for dense screens

**With the new option `dpr`, photos for phones and other dense screens take about half the bytes.** Such a screen has two or three pixels in the width of one CSS pixel, so most errors
are too small to be seen. `{ width: 360, dpr: 2 }` gives up to 720 pixels, with the quality that the picture needs when it is shown at 360 CSS pixels. `width` and `height` are CSS
pixels then, as in the image services of Cloudflare and imgix. The Go package has the option `DPR`.

| All files together, `dpr: 2` and then `dpr: 3` | With `accept` | WebP | AVIF | JPEG |
| --- | ---: | ---: | ---: | ---: |
| Photos: 452, 119 | -52 %, -67 % | -43 %, -59 % | -52 %, -67 % | -51 %, -64 % |
| Scans and comics: 132, 41 | -47 %, -63 % | -35 %, -50 % | -47 %, -63 % | -45 %, -58 % |
| Screenshots and charts: 401, 91 | -19 %, -14 % | -24 %, -23 % | -18 %, -13 % | -32 %, -30 % |
| Drawings: 349, 101 | -8 %, -8 % | -10 %, -12 % | -11 %, -11 % | -26 %, -26 % |

This compares them with files of the same number of pixels from the same version without `dpr`, for public pictures that we didn't use to find the formula.

- Without `dpr`, all files stay the same, byte for byte. A number for `quality` counts as before, too.
- People who enlarge such a picture see what is missing. So don't use it for maps, or in a viewer for photos.
- No picture gets a higher quality than without `dpr`.
- Letters and thin lines stay readable, so screenshots and drawings save less.
- For now, animations get the larger size, but not a lower quality.
- [What the option does in detail](docs/api.md#dense-screens)

### Files of up to 32 MiB

**A file can have 32 MiB now, instead of 8.** That was too little for the photos that phones take with 48 or 50 megapixels. `MAX_INPUT_BYTES` is 33,554,432 now. If you
use it to refuse uploads, yours can get four times as large.

- We took 15 such photos from Wikimedia Commons, with 9 to 29 MiB, from 12 phones of seven brands. Each one becomes a file with 1200 pixels: as WebP in 50 to 113 ms, and as AVIF in
  63 to 141 ms, on an Intel Xeon Platinum 8573C. That is far above the 10 ms of a Worker on the free plan, so use `kotsubu/cloudflare` there.
- **JPEG files can have 200 megapixels and sides of up to 16384 pixels,** instead of 52 and 8192. So photos with 64, 108 and 200 megapixels fit if they have at most 32 MiB, and
  so do most panoramas. Above the old limits, the result can have at most half of the width and height. Without a `width` or `height`, this is an error that says so.
- We also took 14 photos with 64, 108 and 200 megapixels, and 4 panoramas. All of them become files with 1200 pixels, as WebP and as AVIF, in less than 0.15 s on the machines of
  GitHub.
- The limits for the pixels of all other formats [are the same](docs/api.md#resource-bounds). BMP files and animated PNG files can only have 8 MiB.
- Up to 8 MiB, there is always enough memory, as before. A larger file is tried, and is an error with the code `LIMIT_EXCEEDED` if it needs too much.
- With `kotsubu/cloudflare` and `kotsubu/nodejs`, files above 8 MiB are converted one after another, because one of them can need most of the memory that Cloudflare gives. Without `heavy`, `serve()` only takes up to
  8 MiB.
- Smaller files give the same results, and take the same time and memory.
- The Go package has the same limits.

### Smaller and better

**Animations that get smaller in size need 2 % fewer bytes as lossy WebP files, and look a bit better.** For each square, the encoder now also guesses how many bits
a prediction costs, and no longer only looks at its errors. Without `quality`, for all public animations of ours whose files change:

| | Up to 360 pixels | Up to 1000 pixels |
| --- | ---: | ---: |
| Animations | 224 | 81 |
| Bytes | -2.1 % | -2.0 % |
| Points (SSIMULACRA 2), on average | +0.3 | +0.2 |
| Bytes for the same points, about | -4 % | -3.5 % |
| Time on an EPYC 9V74 | 41 → 43 ms | 67 → 72 ms |

- Half of them get more than 2 % smaller, and 6 % at most. One gets 2 % larger, because it has more frames without losses now.
- A frame without losses stays like that if it takes up to an eighth more bytes than with them. Otherwise, this change would have given a frame with fine stripes losses
  that are easy to see, for 3 % fewer bytes.
- Three of the 305 now take slightly more than 5 ms, which is about 10 ms on Cloudflare. 29 stay below it.
- Animations that keep their size stay the same, byte for byte, and so do still pictures, `effort: "fast"` and `"small"`, and files without losses. There is less other work then,
  and the same change would take 10 % more time.

**Workers get 2 to 4 KB larger** after gzip for all of this: with `kotsubu/webp`, 360 KB instead of 358, and with everything 1,153 instead of 1,149. One with `kotsubu/cloudflare` has everything.

### Fixed

- A damaged AVIF file that is a grid of pictures could make the reader free a place in memory which was never its own. Then the
  conversion could fail in an unusual way, or break later ones in the same module. This began with our own reader in 0.6.0. The memory of
  the module is separate from everything else, so nothing outside of it was in danger.

## 0.15.0

### Read this before you update

**Soft edges in lossy WebP files can change a little, too.** Since version 0.14.0, the opacity of pixels at edges can move by up to 8 of 255 levels in files without losses but with
fewer colors. Now the same is true for still WebP files with losses, with the same limits: fully opaque and fully transparent pixels stay as they are, and so do soft shadows.

| Public still pictures with half-transparent pixels, without `quality` | Pictures | Files that get smaller | Those, on average | All, on average |
| --- | ---: | ---: | ---: | ---: |
| PNG and WebP, up to 360 pixels | 161 | 57 | -13 % | -4.4 % |
| PNG and WebP, up to 1000 pixels | 161 | 54 | -13 % | -4.4 % |
| SVG, up to 360 pixels | 206 | 6 | -4 % | -0.1 % |
| SVG, up to 1000 pixels | 206 | 4 | -4 % | -0.1 % |

- A file without losses only becomes a lossy one if that is clearly smaller, because it looks better.
- In files without losses, the faint outermost pixels of a shadow, next to fully transparent ones, can move by a few levels. That has been so since 0.14.0, but
  its documentation said that soft shadows stay as they are.
- None of these files gets larger, and none of these pictures falls below 71 points of SSIMULACRA2, in front of white or black. At Q80 and Q90, one of them gets up to
  1.1 % larger. Two lose more than 3 points: from 96.9 to 90.9, and from 89.9 to 84.0.
- Pictures with half-transparent pixels take about 0.1 ms longer on average on an EPYC 9V74, and those that get smaller 0.2 to 0.5 ms. Opaque pictures take the same time,
  and stay the same, byte for byte.
- **To keep the exact opacity, use `lossless: true`** or `quality: 100`. PNG files and animations keep it anyway. In still AVIF files with losses, it always could move
  a little, and that stays as it is.

### Smaller and better

**JPEG files of screenshots and drawings get finer colors sooner, and are smaller then.** A JPEG file usually has one color for 2 × 2 pixels. If a picture needed more than
quality 82 to look good with that, it got the color of each pixel instead. Now this starts at 77, because such files need less quality for the same look. That is
only for pictures from PNG, SVG, GIF, BMP and lossless WebP files. For those from JPEG, AVIF, HEIC, TIFF and lossy WebP files, it stays at 82. Of 1,524 files
from public screenshots, drawings and icons, with up to 360 and 1000 pixels and without `quality`, 139 change:

| | 0.14.0 | 0.15.0 |
| --- | ---: | ---: |
| Bytes of the 139 files, on average | | -5.6 % |
| Points (SSIMULACRA 2), on average | 77.4 | 76.9 |
| Files with less than 71 points | 11 | 7 |

- They change by -21 to +13 %. For 1,217 of all files, we also compared the same points: 41 are over 5 % smaller then, and 19 over 5 % larger. Together, all drawings get 0.3 %
  smaller with up to 360 pixels and 0.6 % with up to 1000, and all screenshots 0.3 %.
- One screenshot gets worse, and larger by 3.4 %: from 73.2 to 70.7 points, with up to 1000 pixels.
- With `colors: "simple"` or `"fine"`, you decide it yourself, as before. The time stays the same.

**Animated WebP files with losses leave fewer lines behind on flat places.** The encoder keeps what is on the screen if the new picture hardly differs. Two rows that
changed in opposite directions could stay, and looked like a thin line. Now there are also limits for each four pixels in a row and each two above each other. For 233
public animations with up to 360 pixels, files at quality 80 get 0.1 % larger together, and the points (SSIMULACRA 2) 0.01 higher on average. On an EPYC 9V74, it takes
0.4 % more time. With up to 1000 pixels, recordings of screens get 0.4 % larger together, and 8 of 89 grow by 1 to 2.6 %.

**All still pictures together,** without `quality`, compared with 0.14.0. AVIF files stay as they are:

| 1,282 public still pictures, 360 pixels | Bytes, all together | On average | Points, on average | Below 71 points |
| --- | ---: | ---: | ---: | ---: |
| WebP, the usual format | -0.6 % | -0.6 % | 81.9 → 81.9 | 40 → 40 |
| `accept` with AVIF and WebP | -0.0 % | -0.1 % | 82.2 → 82.2 | 28 → 28 |
| `format: "jpeg"` | -0.3 % | -0.3 % | 78.6 → 78.5 | 28 → 26 |
| `format: "avif"` | 0.0 % | 0.0 % | 79.7 → 79.7 | 26 → 26 |

With 1000 pixels, WebP files are 0.6 % smaller on average, files with `accept` 0.1 % and JPEG files 0.3 %, with the same points within 0.1.

**Workers get 2 to 3 KB larger** after gzip, mostly because of the soft edges: with `kotsubu/webp`, 358 KB instead of 355.

## 0.14.0

### Read this before you update

**Soft edges in WebP files can change a little.** Until now, every pixel of a still WebP picture kept its exact opacity. Now it can move by up to 8 of 255 levels, for pixels at
edges, in files that our encoder stores without losses but with fewer colors. Fully opaque and fully transparent pixels stay as they are, and in front of every color, the
picture keeps the same limits as before. Edges of icons, stickers and cut-out pictures have many levels of opacity that nobody can tell apart, and they took much of these files:

| Public still pictures with half-transparent pixels, without `quality` | Pictures | Files that get smaller | Those, on average | All, on average |
| --- | ---: | ---: | ---: | ---: |
| PNG and WebP, up to 360 pixels | 161 | 40 | -27 % | -6.6 % |
| PNG and WebP, up to 1000 pixels | 161 | 34 | -21 % | -4.4 % |
| SVG, up to 360 pixels | 206 | 7 | -6 % | -0.2 % |
| SVG, up to 1000 pixels | 206 | 3 | -9 % | -0.1 % |

- None of these files gets larger, and none of these pictures falls below 71 points of SSIMULACRA2, in front of white or black.
- These pictures take about 0.1 ms longer on average, and those that get smaller about 0.7 ms. Opaque pictures take the same time.
- **To keep the exact opacity, use `lossless: true`** or `quality: 100`. Photos are then much larger. PNG files, animations and lossy WebP files
  keep it anyway. In still AVIF files with losses, it always could move a little, and that stays as it is.

**Frames in which nothing changes don't take a frame of their own any more, in WebP, AVIF and PNG.** The frame before stays longer instead. **This changes a promise: a
result can have fewer frames than its source.** At each moment, it shows the picture that the source has then, with the losses of its quality. Many recordings
wait for a while, and get much smaller. For 251 public GIF, PNG and WebP animations with up to 360 pixels:

| | Bytes, on average | At most | Files that change | Frames together |
| --- | ---: | ---: | ---: | ---: |
| WebP, Q80 | -1.3 % | -25 % | 82 | 24,596 → 20,087 |
| WebP, Q95 | -0.6 % | -16 % | 68 | 24,596 → 21,650 |
| WebP without losses | -0.4 % | -15 % | 49 | 24,596 → 22,363 |
| PNG | -0.4 % | -14 % | 48 | 22,057 → 19,826 |
| AVIF, Q60 | -0.2 % | -19 % | 48 | 22,684 → 20,453 |

- `frames` in the result is the number in the file. If you count on as many frames as in the source, use its own [`metadata()`](docs/api.md#metadatainput-bounds).
- Frames of up to 10 ms stay, because browsers show them for 100 ms. So do the first two frames, and one that would take longer than the format can say.
- WebP and PNG files show exactly the same pictures as before. AVIF files with losses can differ a little: the encoder remembers earlier pictures by the number of
  frames since then. For 19 of our 250 animations, the points (SSIMULACRA 2) change by at most 0.12, and one file gets 1.3 % larger.
- Safari [needs more time for each frame](docs/api.md#formats) the more frames are before it, so these files also play better there.

### Smaller and faster

**AVIF animations are 4.6 % smaller with the same look, because their parts can move on their own:** people, leaves, or a window over another one. Until now, only
`effort: "small"` looked for that. The gain is where something moves. For 232 public animations with up to 360 pixels and 102 with up to 1000, at the same points (SSIMULACRA 2):

| | 360 pixels | 1000 pixels |
| --- | ---: | ---: |
| Without `quality` | -4.7 % | -4.6 % |
| `quality: 60` | -4.8 % | -4.6 % |
| `quality: 75` | -3.7 % | -3.4 % |
| Time on an EPYC 9V74, the mean of 56 and 55 recordings | 63 → 66 ms | 182 → 201 ms |

- More than a third of the animations are at least 2 % smaller, and some a quarter or more. Half hardly change. 5 of the 232 are more than 0.5 % larger, by 1.8 % at most.
- All 13 of those recordings that took less than 5 ms still do. The slowest files that we could make take at most about half a second longer.
- With `effort: "small"`, animations take 4 % less time at 360 pixels, and have about the same size as before. `effort: "fast"` stays as it is.

**AVIF files with `effort: "small"` take 3 to 7 % less time, and stay the same, byte for byte.** The encoder compares what two ways to code a block cost, and now adds up four
symbols at once. On an EPYC 9V74, photos went from 10.1 to 9.4 ms with 360 pixels and from 55.0 to 51.2 ms with 1000, screenshots from 9.9 to 9.5 and from 30.8 to 29.7 ms,
and drawings from 6.0 to 5.9 and from 19.0 to 18.5 ms.

**The module that writes WebP files is 14 KB smaller**, or 4 KB with gzip. It takes about 0.01 ms longer for that. Another 26 KB, or 7 KB with gzip, moved to the one that reads them, so
it has 317,001 bytes now instead of 356,938. The one for JPEG files is 1 KB smaller.
A Worker with `kotsubu/webp` has 355 KB after gzip instead of 359, and with everything 1,147 instead of 1,149. With `kotsubu/custom` from JPEG and PNG to WebP, it's 287 instead of 297. With
`kotsubu/avif`, it's 327 instead of 319, because that one can [read all WebP files](#fixed) now.

**Small lossy WebP files look a bit better for their bytes.** Up to about 450 × 450 pixels, the encoder chooses by their bits how to predict the squares that look like letters or lines, and no
longer all below rows with many empty squares. For the same points of SSIMULACRA2, public pictures with 360 pixels then take fewer bytes than with 0.13.0:

| | Screenshots | Drawings | Scanned pages | Photos |
| --- | ---: | ---: | ---: | ---: |
| Bytes for the same points | -0.3 % | -0.6 % | -0.6 % | -0.2 % |
| Time without `quality`, on an EPYC 9V74 | +0.02 ms | +0.01 ms | +0.06 ms | +0.03 ms |

- The files themselves are only 0.1 % smaller on average. Most of this is a slightly better picture.
- Of 777 pictures, 47 are more than 1 % larger for the same points, by up to 4.5 %, and 23 more than 3 % smaller.
- Larger pictures, `effort: "fast"`, `effort: "small"` and animations stay the same, byte for byte.

All still pictures together, without `quality` and compared with 0.13.0. Still AVIF files and JPEG files stay as they are:

| 1,282 public still pictures, 360 pixels | Bytes, all together | On average | Points, on average | Below 71 points |
| --- | ---: | ---: | ---: | ---: |
| WebP, the usual format | -0.6 % | -1.1 % | 81.8 → 81.9 | 41 → 40 |
| `accept` with AVIF and WebP | -0.1 % | -0.3 % | 82.2 → 82.2 | 27 → 28 |
| `format: "jpeg"` | 0.0 % | 0.0 % | 78.6 → 78.6 | 28 → 28 |
| `format: "avif"` | 0.0 % | 0.0 % | 79.7 → 79.7 | 26 → 26 |

With 1000 pixels, WebP files are 0.7 % smaller on average and files with `accept` 0.3 %, with the same points. Public recordings of screens, where both changes for animations
add up, are 3.3 % smaller as WebP, 4.1 % with `accept` and 4.2 % as AVIF with 360 pixels, and 1.2 %, 2.2 % and 4.6 % with 1000. Their points stay the same, too.

### Fixed

**`kotsubu/avif`, and `kotsubu/custom` without `write/webp`, now read all WebP files.** Since these entries began with 0.6.0, they refused lossless WebP files and lossy
ones with transparency, with the error `UNSUPPORTED_FORMAT`. Only opaque lossy ones worked. From 0.11.0 on, they also refused to make an AVIF file from any animated WebP or PNG file. The code for
both was only in the part that writes WebP files. `kotsubu`, `kotsubu/lite` and `kotsubu/webp` always have that part, so they weren't affected. With gzip, `read/webp` is now 7 KB larger and
`write/webp` 7 KB smaller, so an app with both doesn't grow. Our tests only used WebP files of our own encoder, and didn't see it. Now they convert files of other encoders
with each pair of a reader and a writer, and the build stops if a part needs another one.

## 0.13.0

### Read this before you update

**Files without a `quality` are smaller again, most of all animations.** For our public pictures, on average:

| | 360 pixels | 1000 pixels |
| --- | ---: | ---: |
| WebP animations | -11.9 % | -8.4 % |
| AVIF animations | -4.6 % | -4.2 % |
| Screenshots and charts as AVIF, for the same look | -4.8 % | -6.1 % |
| Drawings and logos as AVIF, for the same look | -5.0 % | -6.3 % |
| Photos as AVIF, for the same look | -0.7 % | -0.9 % |
| Screenshots, drawings, charts and icons as WebP | -1.7 % | -0.6 % |

All still pictures together, compared with 0.12.0. Photos as WebP and all JPEG files hardly change:

| 1,282 public still pictures, 360 pixels | Bytes, all together | On average | Points, on average | Below 71 points |
| --- | ---: | ---: | ---: | ---: |
| WebP, the usual format | -0.4 % | -1.4 % | 81.8 → 81.8 | 47 → 41 |
| `accept` with AVIF and WebP | -1.6 % | -2.6 % | 82.6 → 82.2 | 27 → 27 |
| `format: "jpeg"` | 0.0 % | 0.0 % | 78.6 → 78.6 | 28 → 28 |
| `format: "avif"` | -1.6 % | -2.5 % | 79.6 → 79.7 | 26 → 26 |

With 1000 pixels, WebP files are 0.7 % smaller on average, files with `accept` 2.2 % and AVIF files 2.7 %, with the same points within 0.2.

- **WebP animations have a new default.** They had Q80, and now each one gets the quality that it needs. For the files of before, write `quality: 80`, or `Quality: 80` in Go.
- **Long animations convert now, instead of ending with `LIMIT_EXCEEDED`,** and that can take seconds. On a free Cloudflare Worker,
  [refuse them first](docs/limits.md#long-animations).
- On slow devices, Safari can play long WebP and AVIF animations too slowly, also those of other encoders. That isn't new, but we only measured it now. [What we saw](docs/api.md#formats)
- `metadata()` doesn't notice damaged pixels in later frames of an animation any more, because it doesn't read them.
- If you keep results in a cache, new ones are different from old ones. Change the key if you don't want both.

### Smaller files

**WebP animations without `quality` get the quality that they need, too.** Until now, all of them had Q80. Now it's between Q50 and Q88, as for still pictures: what the first
frame needs, and more from there on if a later one needs that. For public recordings, stickers and other animations, with up to 12 frames of each:

| | Animations | Bytes, on average | Frames below 71 points | With one quality for all and the same bytes |
| --- | ---: | ---: | ---: | ---: |
| 360 pixels | 238 | -11.9 % | 133 → 145 of 2,624 | 221 |
| 1000 pixels | 160 | -8.4 % | 148 → 120 of 1,782 | 195 |

- These frames have 80 points on average instead of 82, and 79 instead of 81.
- 31 and 37 of the files are more than 1 % larger, because Q80 was too little: up to 1.6 times at 360 pixels, and 2.2 times at 1000. All bytes together are 11.6 % and 3.3 % less.
- It takes 0.3 ms longer at 360 pixels and 0.1 at 1000 (medians, of 17 and 22 ms). Animations that get larger take 11 % longer on average.
- Drawings whose first frame takes fewer bytes without losses stay without them, also if their quality is low.
- With a `quality`, animations stay the same, byte for byte. `quality: 80` gives the files of before.

**AVIF animations without `quality` are 4 to 5 % smaller, and fewer of their frames look bad.** Until now, only the first frame decided. In case that later ones need more, it
got some points to spare, or Q69. Now a later frame can raise the quality from there on, as for WebP. It's between Q55 and Q73:

| | Animations | Bytes, on average | Frames below 71 points | With one quality for all and the same bytes |
| --- | ---: | ---: | ---: | ---: |
| 360 pixels | 238 | -4.6 % | 11 → 5 of 2,624 | 38 |
| 1000 pixels | 160 | -4.2 % | 22 → 11 of 1,782 | 111 |

- These frames have 82 points on average instead of 83, and 81 instead of 82.
- 25 and 21 of the files are more than 1 % larger, by up to 22 % and 42 %.
- It takes 0.3 ms longer at 360 pixels and 0.1 at 1000 (medians, of 34 and 69 ms).
- With a `quality`, these animations stay the same, too.

**AVIF files of screenshots, charts and drawings are 5 to 6 % smaller with the same look.** For small blocks, the encoder compares more predictions
there, also where it would have taken a palette: with letters and thin lines, much depends on the right one. Of 443 public pictures that we didn't tune with:

| Without `quality` | At the same points of SSIMULACRA2 | As they are now | Points | Below 71 points |
| --- | ---: | ---: | ---: | ---: |
| 244 screenshots and charts, 360 pixels | -4.8 % | -5.1 % | 80.1 → 80.0 | 5 → 4 |
| 211 of them, 1000 pixels | -6.1 % | -4.9 % | 78.7 → 78.8 | 4 → 4 |
| 199 drawings and logos, 360 pixels | -5.0 % | -2.1 % | 84.8 → 85.2 | 2 → 1 |
| 151 of them, 1000 pixels | -6.3 % | -2.6 % | 85.9 → 86.5 | 0 → 0 |

- With a `quality` of your own from 45 to 75, files are 0.5 to 5 % smaller, and have 0.2 to 1.1 points more.
- On an AMD EPYC 9V74, a screenshot takes 4.1 ms instead of 3.7 at 360 pixels, and 11.8 instead of 10.4 at 1000. A drawing takes 0.3 and 1.1 ms more.
- Without `quality`, the guess knows about this, so screenshots get smaller and look as before. Many drawings have the lowest quality that there is already, so
  they also look better.

**AVIF files of photos are 0.7 % smaller with the same look at 360 pixels, and 0.9 % at 1000, and take a little less time.** The encoder uses its largest
blocks, of 32 × 32 pixels, more often. And it leaves out what hardly ever helps in a photo: palettes in most blocks, and slanted lines in blocks of 16 × 16 pixels.
That's the mean of 223 public photos and scans that we didn't tune with. A few that are nearly empty become much smaller. All bytes together are 0.2 and
0.4 % fewer. On an AMD EPYC 9V74, a photo in a JPEG file takes 4.2 ms instead of 4.4 at 360 pixels, and 18.7 instead of 19.5 at 1000.

**Small drawings, icons and screenshots without `quality` have cleaner edges and take fewer bytes as WebP.** In a lossless file with fewer colors, rare colors at
edges can now move by up to 16 of 255 levels, and not 6, if a palette can hold the colors after that. More pictures get such a file instead of a lossy one, whose thin red
lines are pale and whose edges have a haze. Of 858 public screenshots, drawings, charts and icons with up to 360 pixels, 137 change, by 10 % on average. All 858 take 1.7 %
fewer bytes on average, or 1.0 % with `accept` for AVIF and WebP, and 0.6 % and 0.4 % less together: small files change the most. With up to 1000 pixels, it's 0.6 % and
0.3 % on average. None of the changed files has less than 78 points of SSIMULACRA2, and 6 are more than 1 % larger, by up to 66 bytes. It takes no more time.
With a `quality` or with `lossless: true`, this changes nothing.

**Small lossy WebP files of screenshots and drawings are up to 1 % smaller with the same look.** The encoder compares the ways to predict each square by the bits and the losses
that they lead to. That takes time for each square with details, and photos have details nearly everywhere. So it does this below rows where at least a quarter of all squares are
empty, and only in pictures with up to about 450 × 450 pixels. These are averages of public pictures with a width of 360 pixels and any height up to 544:

| | Screenshots | Drawings | Scanned pages | Photos |
| --- | ---: | ---: | ---: | ---: |
| Bytes for the same points of SSIMULACRA2 | -0.9 % | -0.7 % | -0.4 % | -0.2 % |
| Bytes without `quality` | -0.1 % | -0.1 % | -0.4 % | -0.3 % |
| Time without `quality`, on an EPYC 9V74 | +0.04 ms | +0.01 ms | +0.08 ms | +0.05 ms |

- With the same settings, a part of this is fewer bytes, and the rest a slightly better picture.
- Of 777 pictures, 24 are more than 1 % larger for the same points, and 39 more than 3 % smaller. Half stay as they are.
- `effort: "small"` compares all of this everywhere, in pictures of any size. For the same points, small pictures save 1 % more than with the usual effort, and large ones 3 to 4 %.
  It takes 10 % longer for small pictures, 20 % for large ones and 30 % for large photos.
- Larger pictures stay the same with the usual effort, byte for byte.
- `effort: "fast"` and animations stay the same, byte for byte.

**With `effort: "small"`, still AVIF files are 5 to 12 % smaller than with the usual effort of 0.12.0 and the same look.** Until now, that was 2 to 6 %.
Where it isn't clear if one large block or four small ones are better, the encoder codes an area in both ways, and keeps what costs less. In screenshots and
drawings, it also does that for blocks of 4 × 4 pixels, which are new. For public pictures that we didn't tune with, at the same score of SSIMULACRA2:

| Compared with the usual effort of 0.12.0, without `quality` | Before | Now |
| --- | ---: | ---: |
| Photos | -2 to -3 % | -5 to -6 % |
| Screenshots and charts | -5 to -6 % | -8 to -10 % |
| Drawings and logos | -5 to -6 % | -10 to -12 % |

The usual effort got better, too, and 4 to 7 % of that are left. All of this takes longer than before. On an AMD EPYC 9V74:

| | The usual effort now | `"small"` in 0.12.0 | `"small"` now |
| --- | ---: | ---: | ---: |
| A photo in a JPEG file, 360 pixels | 4.2 ms | 9.7 ms | 10.7 ms |
| 1000 pixels | 19 ms | 50 ms | 61 ms |
| A screenshot, 360 pixels | 4.1 ms | 5.4 ms | 9.2 ms |
| 1000 pixels | 12 ms | 16 ms | 30 ms |
| A drawing in an SVG file, 360 pixels | 3.2 ms | 3.6 ms | 6.3 ms |
| 1000 pixels | 7.0 ms | 8.0 ms | 15 ms |

**A Worker gets 1 to 2 % larger for all of this.** With `kotsubu/webp`, it has 359 KB after gzip instead of 354, with `kotsubu/avif` 319 instead of 312, and with everything 1,149
instead of 1,139.

### Longer animations

**Long animations convert now, instead of ending with `LIMIT_EXCEEDED`.** An animation can have 2000 frames instead of 1000, and all of them together
[eight times as many pixels](docs/api.md#limits-for-results) as before. Of the 132 public animations of the benchmark, only one is still refused
at 360 pixels, and three at 1000:

| Refused | 0.12.0 | Now |
| --- | ---: | ---: |
| 132 public animations, 360 pixels | 24 | 1 |
| The same, 1000 pixels | 43 | 3 |

- **These conversions take time:** of 26 public animations that were refused at 360 pixels, half take more than 64 ms as WebP and 153 as AVIF, and the
  slowest 137 and 421, on an AMD EPYC 9V74. The slowest file that we could make takes 5 and 10 s. Above the CPU limit of your plan, Cloudflare stops
  the Worker, and your code can't catch that. [How to refuse such files first](docs/limits.md#long-animations)
- With `effort: "small"`, AVIF animations with more than half of these pixels get the usual effort. Otherwise, the slowest file would take 17 s.
- `format: "auto"` makes WebP files of all animations that were refused until now, because AVIF takes even longer. With `cpuMs: Infinity`, they become AVIF.
- **`metadata()` of an animation takes 0.16 ms instead of 12,** as a mean for 111 public ones, because it only reads the headers of the frames. So it
  doesn't notice damaged pixels in them any more.
- Animations where half transparent pixels are drawn in front of others convert faster. Three APNG files that have nothing else took 26 to 41 % less
  time as WebP, with the same bytes.
- For an AVIF animation as the source, the limits for its pixels are as before, because reading it takes longer. It can have 2000 frames, too.
- All of this is the same in the Go package.
- **A conversion that runs out of memory needs less when it starts again.** It happens in the same instance now. Until now, Workers had the memory of two
  for a while. In workerd, the runtime of Workers, a large WebP animation that ends with `LIMIT_EXCEEDED` after both attempts now takes 91 MiB
  instead of 139, besides the runtime itself. We think that Cloudflare could stop a Worker for the second number, before your code gets the error,
  because its limit is 128 MB. But we couldn't try that.

### Faster

**SVG files take less time as WebP again.** 0.12.0 looked for similar colors in each of them, and half of them have none. Now, that takes half the time, it stops where hardly any
pixel would change, and a file without losses doesn't look for a quality. With 360 pixels, drawings take about 10 % less than with 0.12.0, and all pictures 1 %.
Of 2,654 files of public pictures, 5 have another size, by 3 % less to 7 % more.

## 0.12.0

### Read this before you update

**Without `quality`, each picture now gets the quality that it needs, and not 90 any more.** Files are a third to a half smaller, and small details can be
missing. Nearly all pictures still look good, which is 71 points of SSIMULACRA2 or more. The new default is the same as `quality: "auto"`,
in all formats and in the Go package.

| 1,278 public still pictures, 360 pixels | Bytes, all together | Points, on average | Below 71 points |
| --- | ---: | ---: | ---: |
| WebP, the usual format | -40 % | 90.0 → 81.8 | 3 → 47 |
| `accept` with AVIF and WebP | -33 % | 89.7 → 82.6 | 0 → 27 |
| `format: "jpeg"` | -49 % | 89.7 → 78.6 | 0 → 28 |
| `format: "avif"` | -48 % | 90.3 → 79.6 | 0 → 26 |

With 1000 pixels, it's about the same: 38 % and 33 % fewer bytes for the first two, and 6 points less. Photos lose more, about 9 points as WebP and 12 as AVIF. 57 public
recordings of screens take 37 % fewer bytes as WebP, and 42 % with `accept`.

- **To get the look of before, write `quality: 90`,** or `Quality: 90` in Go. If you set a number already, the look stays the same. PNG files, `lossless: true` and
  `metadata()` are as before, too.
- **`accept` alone is enough now.** `convert(input, { accept: request.headers.get("Accept") })` means `format: "auto"`, and was an error until now. So the short
  call for the web gives the smallest files. Without `accept` and `format`, you still get WebP.
- If you keep results in a cache, new ones are different from old ones. Change the key if you don't want both.
- In Go, a `Quality` of 0 means `kotsubu.AutoQuality`, and `Accept` without a `Format` means `kotsubu.AutoFormat`.

### New options and formats

**`cpuMs` says how long a conversion should take.** Until now, Kotsubu always tried to stay within the 10 ms of a free Cloudflare Worker, and left out what
would probably take longer. On the paid plan or on a server of your own, write `cpuMs: Infinity`, or `CPUTime: kotsubu.Unlimited` in Go. Then, public recordings of
screens take 12 % fewer bytes with `accept`, screenshots and drawings with 1000 pixels 9 %, and photos with 360 pixels 2 %. `optimize` repacks JPEG files of any size,
which saves 8 % without any loss.

- Any other number is a limit of your own. [What it changes](docs/api.md#how-long-a-conversion-should-take)
- 10 is the default and changes nothing. A conversion never fails because of this number, and the same options always give the same file.
- `effort: "small"` had no limit for the time, and still has none, unless you set `cpuMs`, too.

**The Go package can write AVIF files.** That works with `Format: kotsubu.AVIF`, and `kotsubu.AutoFormat` picks AVIF for photos and
opaque animations if `Accept` names it. So these get smaller for most browsers. The files have the same bytes as those of the npm package.

- With `AutoFormat`, public recordings of screens take 55 % fewer bytes at 360 pixels than as WebP files, and 52 % at 1000 pixels. No animation got larger.
  That takes about three times as long as WebP at 360 pixels, and four times at 1000. It's twice the time of the npm package. As with the npm package, an animation stays
  WebP if it is transparent, very small, or if only WebP is probably ready within 10 ms on a free Worker. `CPUTime: kotsubu.Unlimited` leaves out the last rule, and so
  does `Effort: kotsubu.Small`, whose files are the smallest.
- A still AVIF file takes about twice as long as with the npm package in Node.js: 7.7 ms on average for 64 public pictures at 360 pixels, where WebP takes 5.4.
- The code for this is a module of its own, which only compiles when the first AVIF file is needed. That takes 35 ms with four CPUs of an AMD EPYC 9V74, and
  70 ms with one. Programs that never write AVIF start as fast as before. They get 0.24 MB larger.
- The writer has a memory of its own: 4 MiB for a photo at 360 pixels, 4 to 6 at 1000, and 7 at 2000. From Q75 on, it's 21 MiB at 2000 pixels, because the
  file then has the color of each pixel. At most, a conversion can now need 128 MiB instead of 64.
- After photos at Q80, one after the other, a Go program had 30 MB at 360 pixels, 39 at 1000 and 74 at 2000. With WebP files, that's 27, 32 and 41 MB. After
  recordings of screens, it had 41 MB at 360 pixels and 63 at 1000, instead of 36 and 38 with WebP.

### Smaller files and a better look

**`quality: "auto"`, which is the default now, guesses better what a picture needs.** The table compares it with `quality: "auto"` before these changes, for the original files
of public pictures. Below 71 points of SSIMULACRA2, one can see that something is missing:

| | Pictures | Bytes, 360 / 1000 pixels | Below 71 points, 360 pixels | 1000 pixels |
| --- | ---: | ---: | ---: | ---: |
| WebP | 594 | -2 % / +2 % | 20 → 18 | 21 → 11 |
| AVIF | 1,281 | -0.8 % / -2.5 % | 18 → 22 | 24 → 13 |
| JPEG | 1,282 | -3.5 % / -2.9 % | 39 → 26 | 37 → 28 |

- **WebP:** the guess also counts colors that get lost, and a few bad squares on much empty ground, such as thin colored lines, small letters or an object in front of
  a wall. Pictures that need more than quality 80 can get up to 88. For PNG files that have this size already, it's 14 pictures instead of 32 and 13 instead of 32, for 2 to 3 % more
  bytes.
- **AVIF:** screenshots and drawings looked better than they had to, so they can have less than quality 55 now, down to 45, which makes them 3 % and 6 % smaller. With 360 pixels, 7
  screenshots instead of 3 are below 71 points for that, all with 67 or more. Pictures that need more than 69 can get up to 80. That's about one in 10, and they take 2 to 7 %
  more time.
- **JPEG:** each picture gets a quality from 60 to 88, and not 75 for all. If one color for 2 × 2 pixels isn't good enough, for example for thin red lines, a file gets the color of
  each pixel. Drawings get 10 to 12 % smaller, and screenshots 3 to 7 %. Only 4 and 3 photos are below 71 points, and not 16 and 14. It takes about 0.1 ms. If you
  write `colors: "simple"` or `"fine"`, the colors stay as you say, and only the quality follows the picture.

**`accept` chooses better between AVIF and WebP for screenshots, drawings and charts.** Kotsubu guesses from the pixels which file will be smaller. That guess was wrong by
up to nine times for pictures with large areas of one color, and many of them became WebP files that were far too large. Public ones get 1.4 % smaller
now on average, and take about as long. Single files can get larger.

- A lossless WebP file may be up to a quarter larger than the AVIF file, because it looks better.
- With `cpuMs: Infinity` or `effort: "small"`, Kotsubu makes both files and takes the smaller one. With 1000 pixels, drawings get 16 % smaller
  than without this, and take 9 ms longer.

**More screenshots and drawings become lossless WebP files with slightly fewer colors.** Until now, Kotsubu rarely tried this next to a lossless
file with all colors, or if a lossy one seemed to be smaller. Of 764 public pictures that aren't JPEG files, with 360 pixels, 76 change without
`quality`, and take 15 % less. All pictures together have 1.6 % fewer bytes on average, and take 0.1 ms more. Four get larger, by 3.5 % at most. With `quality: 90`,
144 change, by 22 %. Those that had losses before look better. In others, colors at edges move by up to 6 of 255 levels: `lossless: true` keeps all of them.

**Colored letters and thin lines look better in lossy WebP files with `quality` from 80 to 90.** Such a file has one color for 2 × 2 pixels, so edges
between strong colors showed more or less light than the source has. Now these colors move a little to make up for that, and the steps can be coarser for
the same look. At exactly the same points, 925 public pictures with 360 pixels and `quality: 90` have 6 % fewer bytes for screenshots, 8 % for drawings, 1.9 % for photos and 1 % for
scans and prints. At 80, it's 3.4, 3.1, 0.7 and 0.5 %. For photos in JPEG files it starts at 85, with 1 % at 90. It takes up to 0.1 ms with 360 pixels.

**Lossless WebP files that aren't drawings are smaller with `lossless: true`.** Each square of 8 × 8 pixels has its own prediction now, one of
eight instead of six, and the factors between the colors are chosen by about how many bits they save. Of 777 public screenshots, icons, charts and
drawings with 360 pixels, 92 get smaller, by 5.1 % and in 0.35 ms more, and none gets more than 0.2 % larger. Files with more than 160,000 pixels
only change with `effort: "small"`, and so do those that would take more than the 10 ms of Workers Free with it.

- Black transparent pixels can have another color with `lossless: true`, also if the picture keeps its size. They stay transparent. The encoder gives them the color
  that its prediction expects, which takes no space. Transparent pixels of another color keep it, as before.
- With `effort: "small"`, lossless files with up to 360,000 pixels are written in all ways, and the smallest one stays. With all of this, 132 of the 777 files
  take 5.9 % less with 360 pixels, and 1.5 ms more.

**With `effort: "small"`, AVIF animations in which things move are up to 46 % smaller.** Until now, a frame could only move as a whole.
Now each block can tell where it was in the last frame, also in quarters of a pixel, and blocks with an edge can be split for its difference.
Files at the same score of SSIMULACRA2, against `effort: "small"` of 0.11.0:

| Public animations, at most 360 pixels | Files | Mean | Median | Smallest and largest change | CPU time |
| --- | ---: | ---: | ---: | ---: | ---: |
| With a camera or drawn scenes | 19 | -12 % | -8 % | -46 % to 0 % | 246 → 306 ms |
| Recordings of screens | 44 | -5.5 % | -2 % | -31 % to +1.5 % | 49 → 63 ms |
| Recordings of screens, not used for tuning | 19 | -2 % | -0.3 % | -24 % to +2.4 % | 31 → 40 ms |
| 18 newer public recordings, only looked at when all was done | 18 | -9 % | -8 % | -38 % to +3.8 % | not measured |

The worst frame of each file improved about as much. Eight of the 100 files grew by more than 0.5 %. The times are means on an AMD EPYC 9V74,
for all files of these sets that fit. They are about 1.4 times those of the default. Nothing changes with the default `effort: "balanced"`.

**Smaller things:**

- AVIF files of drawings and logos are 0.4 to 1.6 % smaller with the same look, and 1 to 5 % with `quality: 90`. Those of screenshots get 0.3 to 0.5 %
  smaller, and 1 % with `quality: 90`. The encoder looks at the colors, too, when it chooses the size of a block, and can use one palette for
  16 × 16 pixels. That takes up to 0.03 ms more at 360 pixels. Photos stay as they are.
- Results for scans from Canon devices don't have a color profile of 3 KB any more. `sRGB v1.31 (Canon)` says the same as sRGB, like the profiles that Kotsubu already left out. Two
  scans have 24 and 29 % fewer bytes as WebP with 360 pixels, with the same pixels.

**A Worker gets 2 to 4 % larger for all of this.** With `kotsubu/webp`, it has 354 KB after gzip instead of 344, with `kotsubu/avif` 312 instead of 303, and with everything 1,139
instead of 1,116. The free plan of Cloudflare allows 3 MB.

### Faster

- **JPEG files take less time where a result is about 4 or 8 times smaller,** up to 10 %, for example 11.4 → 10.5 ms. Photos of some cameras are faster, too:
  those with a restart marker behind every 16 blocks, such as from an Olympus TG-4 or TG-6 or a Kodak DC290. At 360 pixels, eight of them took 4 to 23 % less, for example
  28 → 21.5 ms. Every pixel is the same as before.

### Fixed

- **JPEG files with `quality` 90 or more no longer have blurred colors where a large JPEG file with few bytes gets about 8 times smaller,** such as a scanned
  page. This began with 0.4.1, and 90 was the default until now. It's not only for scans: of 523 public JPEG files, 6 change with 360 pixels, and 12 with 160.
  For three of them, colors had up to 1.8 times the error that [our limits](docs/correctness.md#a-correct-result) allow. The files take 1 % more bytes on average and up to 1 ms more. Their letters are
  as before, and so are all WebP files with losses.
- The TypeScript declarations of `format: "auto"` take `quality: "auto"`, which already worked.
- [The documentation](docs/api.md#formats) now names the systems that show transparent AVIF animations wrong. iOS 26.5 and macOS 26.7.3 show them right.

## 0.11.0

Most files get smaller: animations with `format: "auto"` by half, AVIF files of screenshots and drawings by 11 to 19 %, other AVIF animations by
8 %, and WebP photos by 2 %, all with the same look. If you compare results with files that you keep, expect other bytes.

**With `format: "auto"`, opaque animations become AVIF now, which makes them half as large.** That happens if `accept` has AVIF. Until now, they
were always WebP or PNG files. The table compares public recordings of screens with `quality: "auto"`:

| Without transparency | Files | Become AVIF | Bytes of all | CPU time before | Now |
| --- | ---: | ---: | ---: | ---: | ---: |
| At most 360 pixels | 58 | 42 | -54 % | 14 ms | 37 ms |
| At most 1000 pixels | 19 | 13 | -56 % | 10 ms | 36 ms |

The times are means on an AMD EPYC 9V74. No file got larger.

- AVIF takes 3 to 4 times as long. An animation stays WebP if only that is probably ready within the 10 ms of a free Worker. With `effort: "small"`, the
  time doesn't count, and the files are 59 to 62 % smaller.
- Transparent animations stay WebP, because [Safari ignores the transparency of an AVIF animation](docs/api.md#formats). Those that you
  get with `format: "avif"` look wrong there, as before.
- An animation that is too large for the AVIF writer becomes WebP.
- **If you use `accepted()` as a part of a cache key, old answers stay as they are,** and new ones are AVIF files.

**`quality: "auto"` also looks at AVIF animations.** They get a quality from Q56 to Q66 that fits their first frame. If that frame needs more,
it stays Q69. For 129 public animations, files are 13 to 18 % smaller than with Q69 for all, and one more
has a frame with less than 71 points.

**AVIF files of screenshots and drawings are 11 to 19 % smaller with the same look.** The encoder now tries several ways for blocks with
letters, lines and edges, and takes the one with the fewest bits for its losses. And it knows pictures with many equal pixels next to each
other: these need other settings than photos. Compared with files of 0.10.0 for Q80, with the same score of SSIMULACRA2:

| Public pictures that we didn't tune with | Bytes, 360 pixels | Bytes, 1000 pixels | CPU time, 360 pixels |
| --- | ---: | ---: | ---: |
| 244 screenshots and charts | -11 % | -12 % | 3.2 → 3.5 ms |
| 199 drawings and logos | -14 % | -19 % | 3.1 → 3.2 ms |
| 180 photos | -1.4 % | -0.5 % | 5.6 → 5.9 ms |
| 49 scans and comics | -2 % | -3 % | 7.4 → 7.7 ms |

By butteraugli, another measure, it's 9 to 14 % for the first two. The times are means on an AMD EPYC 9V74, for some of the pictures.

The same `quality` looks as before on average, and files are smaller: all of these together by 3 to 5 % at Q50, and by 8 to 11 % at Q90.
Single pictures differ. This is about still pictures.

- **Fewer AVIF files with `quality: "auto"` look bad.** The guess knows the new settings. Of 512 public pictures at 360 pixels that no formula was
  fitted to, 8 have less than 71 points of SSIMULACRA2 instead of 15. At 1000 pixels, it's 12 of 400 instead of 9. Files of photos are 1 % smaller than
  in 0.10.0, and all others are as large as before.
- With `effort: "small"`, still AVIF files are now 2 to 5 % smaller than usual instead of 1 %, and take about twice as long.

**AVIF animations are 8 % smaller, and animated PNG and WebP files take half the time to become AVIF.** They look the same by
SSIMULACRA2, also in their worst frame. The table compares this version with 0.9.0, for results at Q80:

| Public recordings | Files | Bytes, all together | In the mean | The best one | CPU time |
| --- | ---: | ---: | ---: | ---: | ---: |
| GIF, 360 pixels | 64 | -8 % | -8 % | -36 % | 48 ms instead of 47 |
| GIF, 1000 pixels | 49 | -8 % | -6 % | -32 % | 57 ms instead of 55 |
| GIF, 360 pixels, not used for tuning | 23 | -11 % | -6 % | -30 % | 30 ms, as before |
| Animated PNG, 360 pixels | 39 | -9 % | -6 % | -36 % | 21 ms instead of 49 |
| Animated PNG, 1000 pixels | 31 | -9 % | -4 % | -32 % | 33 ms instead of 45 |
| Animated WebP, 360 pixels | 39 | -9 % | -6 % | -36 % | 21 ms instead of 40 |
| Animated WebP, 1000 pixels | 31 | -9 % | -4 % | -32 % | 33 ms instead of 40 |

The times are means from an AMD EPYC 9V74. No file grew by more than 1 %. Large animations need up to 10 MB more memory.

- When a menu closes or a page is shown again, that part of the picture is now predicted
  from one of seven earlier frames, and not only from the last one. It doesn't need to be exactly the same.
- If a page scrolls, its parts often move by a fraction of a pixel, because the picture got smaller. AVIF files can now say that, in quarters
  of a pixel. That alone saves up to 29 %.
- Animated PNG and WebP files are only drawn and reduced where a frame changes something. Each frame also counts only with that part, as for
  WebP results, so longer ones can become AVIF: 13 of the 44 PNG files were refused at 1000 pixels before.
- If nothing changes in a frame, it has 3 bytes instead of about 20. That is so for almost a quarter of the frames of 64 public recordings
  with 360 pixels.

**Still WebP files are smaller at the same look.** Errors are easy to see next to a weak pattern and in the dark, and hide in a strong one.
So each square of 16 × 16 pixels can now have slightly finer or coarser steps than the rest of the picture. The points of SSIMULACRA2 and
the errors that butteraugli finds stay about the same for each quality, and files get smaller:

| Public pictures, at most 360 pixels | Q80 | Q90 | `quality: "auto"` |
| --- | ---: | ---: | ---: |
| 119 photos | -1.7 % | -0.8 % | -1.6 % |
| 106 screenshots, charts and banners | -1.4 % | -1.2 % | -2.0 % |
| 22 scans and comics | -1.1 % | -0.5 % | -1.0 % |
| 82 drawings and stickers | +0.1 % | 0.0 % | 0.0 % |

On an AMD EPYC 9V74, this takes 0.1 ms, and 0.2 to 0.3 ms for photos with 1000 pixels. Animations stay as they were.

- **Large lossless WebP files are smaller where there is time for it.** The encoder now knows about how long reading or drawing took, and
  looks longer for copies if a conversion probably stays below the 10 ms of Workers Free. Public SVG drawings with 1000 pixels: 49 of 259 take
  9 % less space and 0.3 ms more. Screenshots, icons and charts with 1000 pixels and `lossless: true`: 77 of 485 take 5 % less and 0.8 ms more.
  One of the 485 with 700 pixels gets 8 % larger.
- With `effort: "small"`, all large lossless WebP files with more than 256 colors get this search. Half of the files with 1000 pixels take 5 % less
  space and 2 ms more than before, and one took 13 ms more.

`kotsubu/write/avif` has 101 KB after gzip instead of 81.

## 0.10.0

**Two new options make pictures 46 % smaller together:** `format: "auto"` and `quality: "auto"`. Without them, nothing changes.

| Public pictures that we didn't tune with | Bytes, against the default (WebP, Q90) | Against WebP at Q80 |
| --- | ---: | ---: |
| 195 photos, 360 pixels | -46 % | -22 % |
| 135 screenshots | -46 % | -30 % |
| 40 charts | -14 % | -10 % |
| 55 icons | -50 % | -39 % |
| 24 scans | -47 % | -28 % |
| All 449 | -46 % | -25 % |

This isn't the same look: the mean of SSIMULACRA2 is 80 points, where Q80 has 84 and Q90 has 88. Its authors
[say of 80 points](https://github.com/cloudinary/ssimulacra2#usage) that an average observer doesn't notice a difference side by side.
Some pictures have less: 12 of the 449 are below 71 points, and 6 at Q80. If you want more, keep a number as `quality`: `format: "auto"`
works with that, too. The mean CPU time on an AMD EPYC 9V74 was 6.9 ms instead of 6.4.

**`quality: "auto"` finds the quality that a picture needs.** One number for all pictures is too much for some and too little for others.
Now Kotsubu can look at a picture first. Still WebP files get between Q50 and Q80, and still AVIF files between Q55 and Q69. Compared
with Q80 or Q69 for all, photos took 11 to 13 % fewer bytes, other pictures 15 to 19 %, and few looked worse than they should:

| Public pictures | Used to find the formulas | WebP | AVIF |
| --- | --- | ---: | ---: |
| 51 photos, 360 pixels | no | -13 % | -12 % |
| 125 others, 360 pixels | no | -19 % | -18 % |
| 34 or 35 photos, 1000 pixels | yes | -11 % | -11 % |
| 35 to 52 others, 1000 pixels | yes | -15 % | -17 % |

[How it works](docs/api.md#one-look-for-all-pictures). JPEG files and animations get a fixed quality with it for now.

**Flat backgrounds keep their color in WebP files below Q80.** The format has few steps for colors there, so the gray or white background
of a screenshot could get a faint tint. Now such areas have finer steps. For 106 public screenshots and charts, files have 0.8 % more bytes
for that, and look clearly better: at the same score of SSIMULACRA2, they are 0.4 to 0.6 % smaller. Files from Q80 on stay the same.

**`format: "auto"` picks the smallest format that a browser can show.** Pass the `Accept` header of the request as `accept`, and photos
become AVIF, drawings lossless WebP, and old browsers get JPEG or PNG. Kotsubu decides that from the picture, and rarely writes
two files. [How it works, and what a cache needs](docs/api.md#the-smallest-format)

- `accepted()` turns such a header into a short list, for the key of a cache.
- `warmUp({ format: "auto" })` also prepares the code for AVIF. The start takes about 6 ms more, and the first photo at 360 pixels 10 ms instead of 13.
- `kotsubu/write/avif` has 81 KB after gzip instead of 77, and `kotsubu/write/webp` 120 instead of 115.

**`optimize()` can make a JPEG file smaller without changing a single pixel.** It writes the same numbers with better codes. For public
JPEG files, that saves about 20 % up to 110 KB, and 9 % above. [When it does that](docs/api.md#repacked-jpeg-files)

- By default, it happens for sources of up to 70,000 bytes that would otherwise come back as they are, and takes about 2 ms. With
  `lossless: true` and no size, up to 90,000 bytes and 5 ms.
- With `effort: "small"`, it happens for all sources, also when a new encoding saves less than half of the bytes. Photos of a phone take more than 100 ms.
- **Such results have the new `action: "repacked"`**, with `width`, `height` and `frames`. If your code handles each `action`, add this one.
- `kotsubu/write/jpeg` has 35 KB after gzip instead of 29, and `kotsubu/read/jpeg` 53 instead of 50.

**The Go package can do all of this, too,** with WebP, JPEG and PNG: `kotsubu.AutoFormat`, `kotsubu.AutoQuality`, `Options.Accept`, and the new
`Action` `kotsubu.Repacked`. It still can't write AVIF.

**Lossless WebP files of icons are 3 to 5 % smaller.** Next to transparent areas, the encoder now looks for copies in what is left of a
prediction. For public icons with 360 pixels, that takes 0.1 ms more. Photos and SVG drawings stay as they were, and a few files get larger:
5 of 371 grew by more than 2 %, the most by 10 %.

Without `quality: "auto"` and `format: "auto"`, all other files that `convert()` makes stay as they were.

## 0.9.0

**GIF animations become AVIF in about half the time.** Only the part of a frame that changed is made smaller, copied and compared now.
A few samples differ by one level.

| GIF to AVIF, quality 80 | 0.8.0 | Now |
| --- | ---: | ---: |
| 45 public recordings, at most 360 pixels | 86 ms | 46 ms |
| 32 public recordings, at most 1000 pixels | 53 ms | 36 ms |

These are means on an AMD EPYC 9V74. A Worker needs about twice as long.

**Photos from phones keep their colors.** Those of iPhones have the colors of Display P3. They looked pale if they became AVIF, or
if they came from a HEIC or AVIF file, because the result didn't say so. Now all results do, except for APNG. AVIF files need no
extra bytes for this, except at quality 100.

**Screenshots from a Mac are up to 4 KB smaller.** They have a color profile of the screen, which was a quarter of a WebP file
with 360 pixels. A short one with 388 bytes says the same. Together, 268 public screenshots are 3.6 % smaller with 360 pixels, although
only one in ten has such a profile. Most other profiles get shorter, too.

**AVIF files of drawings and screenshots are smaller.** The encoder finds slanted lines in more places, and their exact angles.
For the same score of SSIMULACRA2, large drawings and logos take up to 9 % fewer bytes, screenshots 2 % and photos 1 %. Photos take
2 % more time for that.

- With `effort: "small"`, AVIF files are now smaller than usual: the encoder looks for these lines in more blocks.
- Longer GIF recordings can become AVIF. Each frame now counts with the part that it changes, as for WebP, and not as a whole picture. In
  their own size, 44 of 80 public recordings convert instead of 31. The others are too long for WebP, too, unless they get smaller.
- `kotsubu/write/avif` has 77 KB after gzip instead of 73, and the common module for all formats 81 instead of 78.

## 0.8.0

**AVIF animations in which something scrolls or slides are up to 37 % smaller.** A frame can now take its parts from another place of
the frame before it. On average, animations take 5 % fewer bytes for the same score of SSIMULACRA2, and as much time as before.

- `kotsubu/write/avif` has 73 KB after gzip instead of 69.

## 0.7.0

**AVIF animations are several times as fast, and a Worker with everything has 1.1 MB instead of 1.7.** Kotsubu now reads and
writes all AVIF files with code of its own. The two libraries for them are gone. Your code can stay as it is.

| Conversion | 0.6.0 | Now |
| --- | ---: | ---: |
| GIF animation to AVIF, 360 pixels | 866 ms | 89 ms |
| AVIF animation to WebP, 360 pixels | 620 ms | 118 ms |

These are means for public recordings, on an AMD EPYC 9V74. A Worker needs about twice as long.

- **Smaller AVIF files:** For the same score of SSIMULACRA2, photos take 3 % fewer bytes, pictures with transparency
  13 %, and animations 38 %. Photos take 3 % more time for that. With `effort: "fast"`, they take less than before.
- **Larger results:** A still AVIF result can have 6,000,000 pixels instead of 1,200,000, or 2,400,000 at Q100. An animated one can
  have 2,400,000 instead of about 580,000.
- **AVIF animations in small Workers:** `kotsubu/write/avif` and `kotsubu/avif` write them now, and `kotsubu/read/avif` reads them. These parts
  have 69 and 155 KB after gzip instead of 55 and 127. `kotsubu` no longer has `avif-library.wasm`.
- `colors` and `quality` now mean the same for animations as for still AVIF files. Their transparency has no losses, as before.
- **Old colors no longer stay in AVIF animations.** When a large area changed at once, such as squares of 32 pixels that turn from black
  to white, parts of it could stay as they were in some frames.
- **A number in the documentation was too high:** any animated AVIF source works up to 750,000 pixels, not 1,000,000. That was already
  so in 0.6.0, for animations with 12 bits and transparency. Now more of the larger ones work than before.
- Nothing about this code is proven. [This is how we test it](docs/correctness.md#avif-files).

## 0.6.0

**Choose the formats, and your Worker gets much smaller.** Kotsubu is now one small module and one for each format that it
reads or writes, and a Worker only contains those that you import. These are the sizes of a small Worker after gzip:

| Import | Formats | 0.5.0 | Now |
| --- | --- | ---: | ---: |
| `kotsubu/custom` | Your choice, here JPEG and PNG to WebP | | 270 KB |
| `kotsubu/webp` | JPEG, PNG, GIF and WebP to WebP | | 331 KB |
| `kotsubu/avif` | JPEG, PNG and WebP to AVIF | | 248 KB |
| `kotsubu/lite` | All but AVIF and HEIC | 571 KB | 543 KB |

```js
import { createKotsubu } from "kotsubu/custom";
import jpeg from "kotsubu/read/jpeg";
import webp from "kotsubu/write/webp";

const { convert } = createKotsubu([jpeg, webp]);
```

[All parts and their sizes](docs/api.md#choose-the-formats). `kotsubu` and `kotsubu/lite` work as before, and make the same files.
They have one Wasm module for each format, too. If your bundler has a list of files, look at it again. In a Worker,
the formats that 0.5.0 already had take about 1 % more time now.

**Reading AVIF is about seven times as fast.** Kotsubu now reads still AVIF files with a decoder of its own, and not with a
library. Your code can stay as it is.

| Conversion | 0.5.0 | Now |
| --- | ---: | ---: |
| AVIF photo with 0.8 megapixels to WebP, 360 pixels | 93 ms | 14 ms |
| The same, 1000 pixels | 101 ms | 20 ms |

These are means for public pictures, on an AMD EPYC 9V74. A Worker needs about twice as long.

- **Smaller AVIF files with transparency:** For the same score of SSIMULACRA2, they take 36 % fewer bytes than with 0.5.0. Colors
  that nobody sees become similar to those around them. This is for 20 pictures at 360 pixels.
- **Larger sources:** A still AVIF file can have 12,000,000 pixels instead of 4,194,304.
- **Less memory:** Reading a photo with 0.8 megapixels takes 11 MiB of WebAssembly memory instead of 25.
- When a picture gets at most half as wide and high, the last filters of the AV1 format are left out. Nobody sees that, but
  strongly compressed files take half as long.
- Animations, and the rare pictures with layers or with transparency in another size, still need a library. They are as slow as
  before.
- The code for AVIF is in three modules now: one writes still pictures, one reads them, and the libraries are only loaded for
  the rest. A Worker with `kotsubu` has 1.7 MB after gzip, and had 1.6 MB before.
- Nothing about this decoder is proven. [This is how we test it](docs/correctness.md#avif-files).

## 0.5.0

**Writing AVIF is about ten times as fast.** Kotsubu now writes still AVIF files with an encoder of its own, and not with a
library. Your code can stay as it is.

| Conversion | 0.4.1 | Now |
| --- | ---: | ---: |
| JPEG photo to AVIF, 360 pixels | 78 ms | 5.8 ms |
| JPEG photo to AVIF, 1000 pixels | 343 ms | 16 ms |
| Screenshot to AVIF, 360 pixels | 46 ms | 4.7 ms |
| Drawing to AVIF, 360 pixels | 38 ms | 2.3 ms |

These are means for public pictures, on an AMD EPYC 9V74. A Worker needs about twice as long.

- **Smaller files:** With the same `quality`, they look about the same as before. For the same score of SSIMULACRA2, photos take
  20 % fewer bytes, screenshots 30 %, and pictures with transparency 54 %. This is for 80 pictures at 360 pixels.
- **Less memory:** A photo with 1000 pixels needs 12 MiB of WebAssembly memory instead of 40.
- **Transparency** is now lossy as well below Q100, with the same quality as the colors.
- **`colors`** now has an effect on still AVIF files. `"auto"` stores one color for 2 × 2 pixels if a JPEG photo becomes a file
  below Q75, and the color of each pixel for everything else.
- Nothing about this encoder is proven. [This is how we test it](docs/correctness.md#avif-files).
- Reading AVIF files and writing AVIF animations are as slow as before.

The Go package 0.5.0 makes the same files as 0.4.1. It can't write AVIF.

## 0.4.1

Small text stays readable when screen recordings and scanned pages get smaller. Your code can stay as it is, and
most photos keep the same bytes.

- **Screen recordings:** GIF files that become less than half as wide lost thin strokes of letters, because only four
  pixels counted for each new one. Now all of them count. At 360 pixels, WebP files of our 64 test recordings
  are 6 % smaller in all at quality 80, but lossless WebP files 10 % and PNG files 8 % larger. The conversions
  take 6 % more time.
- **Scanned pages** in JPEG files that become at most a quarter as wide take about 30 % more time, and their results get
  up to 7 % larger. A JPEG photo with as few bytes for its size changes in the same way, because nothing in the
  file tells it apart from a page.
- Animations that become less than 1/64 as high look better, and drawings in such tiny thumbnails change a little.

The Go package 0.4.1 has the same changes.

## Go 0.4.0

There is a package for Go now: `go get github.com/cp-20/kotsubu/go`. It came out after the npm package 0.4.0 and makes
the same files, without cgo. It can't read or write AVIF and HEIC. [How to use it](https://github.com/cp-20/kotsubu/blob/main/go/README.md)

## 0.4.0

Files are smaller, more animations convert, and three new options choose between time,
bytes and exact pixels. Your code can stay as it is.

**Better than 0.3.0:** WebP files take 18 % fewer bytes in all at the default quality and at
most 360 × 360 pixels. JPEG files take 14 % less time at quality 80. Of 80 public
recordings of screens, 64 convert to a width of 360 pixels, instead of 44.

**Different, although you change nothing:**

- Every lossy file has other bytes and pixels. Stored results differ from new ones.
- Photos as WebP are smaller at the same `quality`. Most of them score higher than before, and
  some lower. If you need every detail, choose a higher number.
- Screenshots and drawings become lossless WebP files more often, also below quality 100. Some of
  these keep every pixel, and others have slightly fewer colors.
- Results no longer have a color profile that says the same as sRGB.
- Drawings as WebP take longer, and a Worker gets 0.2 MiB larger.

**New options:** `effort` for time against bytes, `colors` for thin colored lines, and `lossless`
for exact pixels in WebP files. [What each one does](#new-options)

This is the difference to 0.3.0 for all public pictures of a kind together, at quality 80
and at most 360 × 360 pixels (AMD EPYC):

| Source | WebP: bytes | WebP: time | JPEG: bytes | JPEG: time |
| --- | --- | --- | --- | --- |
| Photos as JPEG | −18 % | +2 % | −9 % | 0 % |
| Large photos as JPEG | −22 % | −1 % | −14 % | −2 % |
| Screenshots as PNG | −12 % | +8 % | 0 % | −6 % |
| Drawings as SVG | −33 % | +27 % | +4 % | −20 % |
| Recordings of screens as GIF | −33 % | −11 % | – | – |

**A Worker gets larger,** because the package has more code: by 0.2 MiB, to about 1.5 MiB with
`kotsubu/lite` and 3.7 MiB with `kotsubu` (uncompressed, minified).

### New options

- **`effort`** trades time against bytes. `"small"` makes WebP files 1 to 3 % smaller, and
  drawings as PNG 2 to 4 %. That takes longer, and for some small animations as PNG 6 times
  as long. `"fast"` takes 7 to 17 % less time for PNG files, but only 2 to 3 % for WebP and JPEG.
- **`colors`** decides how well thin colored lines are kept. `"fine"` keeps them in JPEG files
  below quality 90, too, and in recordings. `"simple"` makes JPEG files from quality 90 on about
  10 % smaller, and photos take 15 to 30 % less time.
- **`lossless`**: `true` gives WebP files with exact pixels at every quality. With `false`, still
  pictures become lossy files, also at quality 100.
- Without them, the package chooses, and `quality: 100` still means lossless WebP. [Which
  option to change](docs/api.md#which-option-to-change)

### Results look different at the same `quality`

- **Every lossy file has other bytes and pixels than before.** If you compare results with
  stored ones, store them again.
- **JPEG** has new steps for each quality. With a width of 360 pixels, photos are about
  20 % smaller at quality 50, and 9 % at 90. Color profiles that are left out are a part of
  that. Drawings are 4 % larger at 80, and look better.
- **Lossy WebP** files of photos are smaller, and most look better at the same number. They take
  8 to 18 % fewer bytes, partly because color profiles are left out. They score 1.0 to 2.6 points
  higher in SSIMULACRA2 at quality 80, and 0.3 to 1.1 at 90 (medians). But some lose: of 180 public
  photos with a width of 360 pixels, 19 score lower than with 0.3.0 at quality 80, and 57 at 90.
  Other pictures can have much larger files, by 74 % in the worst case that we found, which scored
  higher, too.
- **Recordings of screens** keep [our limits for losses](docs/correctness.md#a-correct-result) better. We
  checked up to 12 screens of each of the 30 public GIF recordings that both versions convert to a width of 360
  pixels and that aren't transparent. With 0.3.0, 7 of them had a screen beyond these limits at quality
  90, and 10 at 95. Now none has.

### Smaller files

- **Color profiles** that say the same as sRGB are left out of results. That saves about 3 KB per file.
  All other profiles, such as Display P3 and Adobe RGB, stay as they are.
- **Screenshots, drawings and stickers as WebP** are lossless if that takes about as few bytes,
  at every quality. If not, they can become lossless with fewer colors, which gives sharper edges
  than a lossy file: 6 % fewer bytes in all at quality 90, and 1 % at 80.
- **Gradients along rows and columns** become lossless WebP files, also with lines or a grid on them.
  Our examples take 6 to 68 % of the bytes. Those slanted by 45 degrees do, too: they take 40 to 95 % at
  quality 90, but at 80, a few are up to a half larger.
- **Gradients at other angles** become lossless WebP files if there is text or a card on them and
  that saves enough. This takes 0.5 to 1.5 ms longer on average. Plain ones still have losses, and most are
  larger than before, by 28 to 84 %.
- **Patterns that repeat,** such as tiles or fabric, stay lossless next to a photo.
- **Thin colored lines and letters** keep their brightness in lossy WebP and JPEG files. A few
  files get much smaller by this at the same quality by SSIMULACRA2, and most hardly change:
  screenshots as WebP need about 2 % fewer bytes on average, and half of them less than about 1 %.
- **JPEG files made from JPEG files** of the same size keep one color for 2 × 2 pixels if the
  source has no more, also from quality 90 on. At quality 90, 74 public photos take 10 % fewer
  bytes in all, and 69 of them look closer to the source by SSIMULACRA2. `colors: "fine"` still
  writes the color of each pixel.
- **Small JPEG files** have a single scan. At quality 80, this makes public pictures 14 to 22 % smaller
  with at most 32 × 32 pixels, and 6 to 13 % with 64 × 64. Photos that had a color
  profile take only 13 to 33 % of the bytes: most of these profiles say sRGB, and are left out now.
- **JPEG files without any color** become grayscale files if that is shorter. Some programs treat
  these in another way: Pillow opens them in mode `L`, for example. Files of `"baseline-jpeg"`
  always have three components.
- **Animations** only store what changes from frame to frame. At quality 80 and a width of 360
  pixels, recordings of screens in GIF files take 33 % fewer bytes in all, and 7 % fewer in the
  median. From animated WebP and PNG files, it's 11 % in all and 3 % in the median.
- **Lossless WebP:** drawings are 16 % smaller in all. Photos and screenshots are 2 to 4 % smaller
  with a width of 360 pixels, and up to 2 % with 1000.
- **PNG:** drawings are 10 to 11 % smaller in all, and screenshots 2 to 6 %. Photos hardly change. A
  few files are larger, by 15 % at most.

### Time

- **Faster:** photos in WebP files become JPEG files in about a third less time. Screenshots in WebP
  files become WebP in 6 to 11 % less, and animated WebP and PNG files are converted in 12 to 14 %
  less. All of this is for a width of 360 pixels. Drawings with a width of 1000 pixels become JPEG
  files in a third less time (median).
- **Faster in a Worker:** `convert(request.body)` needs 1.4 to 2.3 ms less CPU time for each MB of
  a large file. The first pictures after `warmUp()` take less time, too.
- **Slower:** screenshots and drawings as WebP and PNG take 0.2 to 0.4 ms longer on average, because
  more ways to write a file are compared. For single drawings, it can be 2.5 ms. A few smooth pictures,
  such as scanned pages, take up to 2.4 times as long as WebP: a lossless file is tried, and turns out larger. GIF recordings that keep their size take 28 % longer
  at quality 90, for 24 % fewer bytes.
- **Pictures of regular colors, scattered like noise,** no longer take up to three times as long
  as others. Their colors got neighboring places in the tables that find them.
- `optimize` waits until the whole file is there. That saves up to 16 ms of CPU time for slow
  uploads, and the result can come up to 12 ms later.
- **Less memory:** conversions that start together share one instance of each module. With 12
  small pictures, 3 MB are reserved instead of 38.

### More files convert

- **Animations:** only the part of a frame that changes counts for the
  [limits](docs/api.md#resource-bounds). Of 80 public recordings of screens, 64 convert to a width
  of 360 pixels, instead of 44. A few large animations with strong noise and transparent pixels can
  now be above the 12 MiB of a result, and are refused.
- **JPEG** files with unusual sizes of their color planes, and lossless ones with arithmetic coding.
- **TIFF** files with CMYK in 16 bits, with floating-point numbers of 16 bits, or with more kinds of
  JPEG data.

### Fixed

- **Colors of transparent pixels** no longer change what is next to them in lossy WebP files.
- **JPEG** files below quality 90 could have wrong colors at the right edge, if the last two columns
  are very different.
- **TIFF:** wrong colors in files whose colors are multiplied by their opacity, with inks or
  L\*a\*b\* colors, with declared ranges of samples, or with color maps of 16 bits. Tiles of the old
  JPEG kind that are wider than the picture could be distorted.
- **Damaged TIFF files with fax data** could show other rows, depending on the picture that the same
  instance had converted before.
- **SVG:** `mix-blend-mode` inside of a nested `<svg>` or a `<symbol>` whose edge is inside of a pixel
  had no effect. Other repairs are for text with a `textLength` next to `dx` or `dy`, text spans with opacity, units in
  transforms, and gradients whose stops are extremely close.
- **Color profiles:** if a JPEG file has one between its scans and another one behind the last,
  the first one counts.
- **Animated WebP:** the background of a result is always transparent. A viewer could show the
  background color of the source before.
- **`optimize`** kept some GIF animations although their WebP file is smaller.

## 0.3.0

Kotsubu now reads and writes everything but AVIF and HEIC with its own code,
which was made for Workers. This is the median CPU time for a WebP picture with
a width of 360 pixels, measured with 643 public pictures on one core of a server
(AMD EPYC 7763):

| Source | 0.2.0 | 0.3.0 |
| --- | --- | --- |
| Photos as JPEG, about 0.8 megapixels | 4.9 ms | 3.6 ms |
| Large photos as JPEG, up to 14 megapixels | 12 ms | 7.4 ms |
| Photos as WebP | 15 ms | 7.4 ms |
| Screenshots as PNG | 2.3 ms | 1.7 ms |
| Screenshots as WebP | 5.0 ms | 3.0 ms |
| Drawings as SVG | 3.1 ms | 1.4 ms |
| Animations as GIF | 13 ms | 5.8 ms |

[A new page](docs/limits.md) tells which pictures fit into the 10 ms of Workers
Free, and what to do with the others.

### Faster

- Large JPEG files are read at up to four places at once. A large reduction leaves
  out what it doesn't need.
- WebP files, both lossy and lossless, have new readers and writers. A smaller
  lossy file is made from the decoded brightness and colors, without a detour to
  RGB.
- Animations only draw, resize and encode what changes from frame to frame. Their
  files are smaller, too.
- PNG and TIFF files, large drawings, and results as JPEG and PNG.
- `warmUp()` also prepares the readers for WebP, for large files, and for small
  icons with few colors.
- A Worker needs 3.3 MiB for the package instead of 6.9, and 1.1 MiB instead of
  1.9 for `kotsubu/lite`.

### Added

- JPEG files with arithmetic coding, 12 bits for each sample or lossless Huffman
  codes convert up to 52,428,800 pixels, like all others. This was only certain
  up to two megapixels.
- These valid files were refused, or shown in another way than by browsers:
  - JPEG with extra bytes in front of a marker, with unusual versions or tables,
    or with a new quantization table between two scans.
  - PNG with an unusual color profile, `gAMA` next to `sRGB`, or EXIF data
    behind the end, and animated PNG with a single frame of more than two
    megapixels.
  - GIF with empty images, with a transparent hole where an image is removed, or
    with unknown bytes behind the last image.
  - WebP with metadata in front of the header.
  - BMP with a short color table, or with high bits in its masks.
  - TIFF with floating-point numbers of 16 bits.
  - TIFF whose colors belong to two rows, with differences of samples of 1, 2 or
    4 bits, with more than 4,096 fields, with unused samples in front of the
    opacity, or with unusual YCbCr coefficients in JPEG data.
  - AVIF whose transparency has another size than its colors.

### Fixed

- Animations whose first picture has very many details could end with
  `CODEC_ERROR`.
- A conversion that needs the way with less memory could fail if another one
  ended at the same time.
- `metadata()` gives the size of SVG files that are too large to draw.
- An optimized SVG has no animations any more, as documented.
- SVG files looked wrong in rare cases: with a `viewBox` without a size, very
  small arcs, `:root`, a link to a gradient without colors, sizes such as
  `medium`, CSS words and units in capital letters, or escaped brackets in a
  selector. Files with hidden text in other alphabets were refused.
- Colors were wrong in these results: small ones of JPEG and WebP files with odd
  sizes, where one color sample could be missing; PNG files with 16 bits and
  `gAMA`, or with `gAMA` and a color profile over 256 KiB; and next to
  transparent pixels, where the colors of invisible pixels came through as thin
  lines.
- Some HEIC files had wrong colors: those with 4:4:4 and very low quality, 4:2:2
  that are turned, gray or RGB samples in video range, and colors that are
  multiplied by their transparency.
- AVIF animations that say how they have to be turned or mirrored were shown as
  they are stored.
- SVG and TIFF files that were made for this could keep a CPU busy for minutes.
  They are refused now, some of them after a few seconds.
- AVIF animations contained the time of the conversion. Now the same input
  always gives the same file.
- The package has all files that are needed to build the HEIC module
  again. Some were missing.

### Changed

- Damaged files can give a picture that looks wrong where they gave an error
  before. For example, the checksums in PNG files aren't checked. Nothing of
  another picture is ever in a result.
- Lossless WebP files with thousands of groups of prefix codes can be refused.
  No encoder that we know writes them. See [the
  limits](docs/api.md#resource-bounds).
- Pixels differ slightly from 0.2.0. Every kind of result now follows [a
  definition of what is right](docs/correctness.md#a-correct-result).
- [More is proven](docs/correctness.md), above all that no file can make the
  common module read or write outside of its data, or run forever.
- resvg, libwebp, libjpeg-turbo, libpng, libtiff and zlib-ng are no longer part
  of the package. The tests still compare with them.

## 0.2.0

Conversions take less CPU time, so more of them fit into the 10 ms of Workers
Free. In the [benchmark](bench/README.md) at Q90, a conversion takes 2.8 ms on
average instead of 6.4 ms. All 384 requests finish within 10 ms instead of
317. The files are 2% larger in total, with a slightly higher SSIM.

### Added

- `warmUp()` compiles the codecs while a Worker starts. Without it, the first
  requests of each isolate have to. See [the API guide](docs/api.md#warmup).
- JPEG files can have 52,428,800 pixels instead of 12,582,912. This includes
  photos from phones with 50 megapixels.
- Every valid file of a supported kind converts, up to the [documented
  sizes](docs/api.md#resource-bounds). Computer-checked proofs show that the
  memory is enough and that the SIMD code computes what the formats
  prescribe. [Read what is proven and what is tested](docs/correctness.md).
- A conversion that runs out of memory starts again in a way that needs less.
  Many files failed near the limits before, such as detailed pictures at Q100.

### Faster

- JPEG has its own decoder. It only keeps what the requested size needs, and
  skips the scans of a progressive file that add nothing to it. Lossy WebP is
  made from the decoded brightness and colors without a detour to RGB.
- Animations: only the changed part of a frame is resized and encoded. This
  now includes APNG, animated WebP and AVIF sequences.
- PNG, GIF, resizing and both kinds of WebP have new code for Wasm SIMD.
- SVG icons with rotated or translucent shapes use the fast path. The general
  reader draws about twice as fast.

### Fixed

- Cloudflare can stop a request at its CPU limit in the middle of a
  conversion. Later requests in the same isolate could then fail with
  `DECODE_FAILED` or `CODEC_ERROR`, or never finish. They get a new instance
  of the codec now.
- A stream whose client had disconnected kept the memory of the codec, and no
  other stream could be decoded while it arrived.
- GIFs with a screen of 640 × 480, 800 × 600 or more than 2048 pixels are
  accepted if their first frame is smaller.
- These files were refused:
  - GIF with 65,535 repetitions.
  - APNG with more than 65,535 plays, without delays or with very long ones.
  - Animated WebP without delays or with the longest ones, to PNG or AVIF.
  - Animated WebP with a single frame, to JPEG.
  - WebP with 8 or more bytes behind the picture.
  - PNG with more picture data than its size needs.
  - PNG pixels with an index behind the end of the palette, in most cases.
    They are black, as in libpng.
  - JPEG with a damaged color profile, or one with an odd number of bytes.
    A damaged one is ignored.
  - SVG that declares entities or has a prefix for its namespace.
- TIFF files whose fourth number is not the transparency had wrong pixels.
- Unsupported TIFF files raise `UNSUPPORTED_FORMAT` instead of
  `DECODE_FAILED`.

### Changed

- `optimize` returns the original if a picture is too large to convert.
  This was an error.
- `metadata` also works if a result with the same bounds would be too large.
- Pixels differ slightly from 0.1.0. Resized values are rounded correctly
  now. JPEG files are reduced by leaving out high frequencies, which is
  sharper.
- Damage in the parts of a JPEG that a smaller size does not need goes
  unnoticed. So does a wrong Adler-32 checksum in a PNG.
- libnsgif and libdeflate are no longer part of the package.

## 0.1.0

First public release for Cloudflare Workers and Node.js.

- Fit an image inside a bounding box, preserve animation and encode WebP at Q90 by default.
- Choose a fixed output with `convert` or compare actual byte lengths with `optimize`.
- Read source dimensions and frame counts with `metadata`.
- Import `kotsubu/lite` for common raster formats or `kotsubu` for the additional readers and AVIF encoder.
- Use typed ES modules with byte arrays, ArrayBuffers or readable byte streams.
- Reproduce the Q90, Q95 and Q100 comparisons on public photographs and generated inputs.

See the [API limits](docs/api.md#resource-bounds) and [benchmark methodology](bench/README.md).
