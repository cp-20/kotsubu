# Serve pictures

[Quick start](../README.md) · [API](api.md) · [What fits into 10 ms](limits.md) · [Astro](astro.md) · [Next.js](next.md) · [Whole websites](website.md)

`serve()` makes a function from a `Request` to a `Response`. It gets the source, makes it as small as this browser allows, and
keeps the result in a cache. [When nobody waits, it looks for an even smaller file.](#smaller-files-when-nobody-waits) It only uses web standards, imports no codec, and has 10 KB after gzip. So it runs wherever these
standards do: we test it in Cloudflare Workers, Node.js, Bun and Deno.

```js
const images = serve({ convert, heavy, cache, store, maxBytes, after, onError });
const response = await images(request, { source, width: 800 });
```

| For `serve()` | What it is |
| --- | --- |
| `heavy` | A function that makes a picture [somewhere else](#somewhere-else), where it has more time or stops nobody |
| `convert` | `convert` of `kotsubu` or of a smaller entry. Without `heavy`, it makes all pictures right here, from files of up to 8 MiB. With both, it makes those that are probably light |
| `cache` | [Where results stay](#the-cache). Without it, each request makes its picture again |
| `store` | [Where results stay when their time is over](#keep-what-is-made), behind the cache. Without it, they are made again |
| `maxBytes` | [Larger sources stay as they are](#no-large-files). Without it, that's so above 8 MiB, or above 32 MiB with `heavy`, and above 256 MiB for [most JPEG files](api.md#resource-bounds) |
| `after` | Gets a promise for what goes on after the answer. A Worker of Cloudflare has to know that, and nobody else needs it |
| `onError` | Gets the error and the request when a visitor gets a picture as it was. By default, that's `console.error` |

You need `heavy`, `convert` or both. Two entries have the rest for a platform:
[`kotsubu/cloudflare`](#cloudflare-workers) and [`kotsubu/nodejs`](#nodejs-bun-and-deno).

| For a picture | What it is |
| --- | --- |
| `source` | An address, or a function that gives a `Response`, or `null` for 404. It can run again after an error |
| `width`, `height` | As for [`convert`](api.md#options), and so are all other options, such as `quality`, `fit` and `position`, or `frame: 0` for a still picture of an animation |
| `widths` | The widths that visitors can choose with `?w=`. They get the next larger one, or else the largest |
| `dpr` | How many pixels the screen has for each one of the page: a number, or `"auto"` |
| `key` | The name of the source in the cache. Without it, that is its address, or the one of the request if `source` is a function |
| `patience` | [How many milliseconds a visitor waits](#if-nobody-should-wait-long) before the original comes instead, or `"auto"`. Without it, visitors always wait |
| `cacheControl` | The header `Cache-Control` of the answer. Without it, that is the one of the source, or a day |

- **The format follows from the header `Accept`:** AVIF or WebP if the browser shows it, or else JPEG or PNG, as with
  [`accept`](api.md#the-smallest-format). Set `format` if you always want the same one.
- **`cpuMs` is `Infinity` for `heavy`,** because there is time for the smallest file. Set a number if you want it sooner.
- **For sharp screens,** `dpr: "auto"` takes `?dpr=2`, or the header `Sec-CH-DPR` of browsers that send it, and makes it 1, 2 or 3. It
  is the [option of `convert`](api.md#dense-screens): the sides get so many times as long, and photos only about half the bytes of other files with so many pixels. Most pages don't need this: `<img srcset="…">` with `?w=` works in every browser.
- **For banners and tiles,** `fit: "cover"` and `position` work [as in `convert`](api.md#cut-to-a-shape). With `widths`, the `height` belongs to `width`, or to the largest one of `widths`
  if there is none. For a smaller `?w=`, it gets smaller, too, so that the shape stays.
- **The answer has** `ETag`, `Vary`, `Cache-Control` and `X-Content-Type-Options`. A browser that has the file already gets
  the status 304.

This banner is three times as wide as high for everybody, and has the pixels that the screen needs:

```js
const banner = { widths: [400, 800, 1200], height: 400, fit: "cover", position: { y: 0.3 }, dpr: "auto" };
const response = await images(request, { source, ...banner });
```

`?w=800` gives up to 800 × 267 pixels, and `?w=800&dpr=2` up to 1600 × 534.

## Smaller files when nobody waits

A small AVIF file of a still picture takes about ten times as long as a usual one. So the first visitor gets the usual one. After that, `kotsubu/cloudflare` and
`kotsubu/nodejs` search longer for the same picture, with `effort: "small"`. If that file is smaller, it takes the place of the first one in the cache, and everybody who comes later gets it.

| Pages with 30 public pictures, 1,000 pixels | One new picture, median | All 30 at once | Bytes of the 30 |
| --- | ---: | ---: | ---: |
| The first visitor | 32 ms | 0.81 s | 1,528 KB |
| The same with `effort: "small"` | 344 ms | 10.9 s | 1,378 KB |
| Later visitors, 14 s after the first one or sooner | from the cache | from the cache | 1,380 KB |

These are medians of 90 pictures, and of three pages, with version 0.19.0 of `kotsubu/cloudflare` in `workerd` on two servers with an EPYC 9V74. All objects share one thread there. 87 of the 90 pictures got a smaller file. With 360 pixels, the
30 files have 297 KB instead of 332. On Cloudflare, each of the four objects had a thread of its own on 2027-01-02. There, we asked for the same three pages, and all smaller files were there 12 s after the first visitor, or sooner.
With `threads(3)` in Node.js, the 30 take 0.24 s, and the smaller files were there after 10 s, medians of the same three pages. Of 1,498 public still pictures, files with `"small"` are 10 % smaller on average with 360 pixels, and 11 % with 1000.

- **Visitors come first.** With `kotsubu/cloudflare`, the second search of a picture only starts when nobody has needed a new picture from the same thread for half a second, and with `threads()` when a thread has
  nothing else to do. Once it runs, it can't stop, so somebody may have to wait for it, for up to about 1.2 s on an EPYC 9V74. An object never makes two of them without looking for visitors in between.
- **Somebody who looks at one new page after another hardly notices it.** On 2027-01-02, we asked Cloudflare for pages with 10 new photos each, about 2 or 5 s after each other. Of 320 pictures after the first page,
  half came within 0.16 s, 31 took more than 0.5 s, and the slowest one 1.3 s. Each object had a thread of its own. Where all objects share one, as with `wrangler dev`, half of them came within 0.6 s with 2 s in between.
- **All other files are small at once,** because that takes about 2 ms more at most on average: WebP, JPEG and PNG files, and all animations from GIF files. One `frame` of them is a still picture, so it can get a smaller AVIF file later.
- **Set `effort` if you want only one file.** Then nothing comes later, and the visitor waits as long as it takes: with `"balanced"` for the usual one, and with `"small"` for the smaller one.
- **The source isn't read again for this.** It stays in memory until then, up to 24 MiB for all objects that share one thread, and 64 MiB for `threads()`. If there is no room, the first file stays
  [for ten minutes](#ten-minutes-later). If the source has more than 8 MiB, it stays for good. Of a page with 30 photos of phones, 3.9 MB each, 7 got a smaller file with one thread for all objects. With 24 MiB for each of the four objects, it was 24. We expect that on
  Cloudflare where each object has a thread of its own, but haven't checked it.
- **Each of the two files has its own `ETag`.** A browser with the first one gets the second one when it asks again, and not the status 304.
- Pictures with more than about 1.5 megapixels get a shorter search, which saves less.
- Nothing comes later if the result may not stay in a cache: with `private`, `no-cache` or `no-store` in `Cache-Control`, without `cache`, and on `workers.dev`.

### Ten minutes later

**If there was no time or no room for a smaller file, somebody tries it again ten minutes later.** The next visitor after that still gets the first file at once. When nobody else needs the thread, the source is read again, and a smaller
file takes its place. We tried this with a page of 30 large photos, 3.6 MB each, and one thread for all objects. 6 of them got a smaller file at once, and the other 24 within 15 s of the first visit after that time. Then the page had 3.4 % fewer bytes with
1000 pixels, and 5.4 % with 360. If there is no time again, it takes ten more minutes.
On Cloudflare, where the four objects had more room, 19 of the 30 got a smaller file at once with 1000 pixels, and the other 11 later, which was 1.6 % of the bytes. With 360, it was 21 and 9, and 2.5 %. For both, we made the ten minutes shorter.

## If nobody should wait long

Most new pictures take less than half a second on Cloudflare. But an object that has to start can take [several seconds](limits.md#large-pictures-on-the-free-plan). If you set `patience`, a visitor gets the original after so many milliseconds,
with `X-Kotsubu-Error: TOO_SLOW`. The conversion goes on, and its result goes to the cache for everybody who comes later. Until then, others get the original at once. Browsers keep it for a minute at most.

**Only set it if everybody may see the originals.** They have all pixels, so somebody can see more than in a small file. What the camera has written [isn't in them](#what-originals-dont-tell). By default, visitors always wait.

`patience: "auto"` waits about as long as the original takes at 10 Mbit/s, but at least 1 s and at most 8 s: 1 s for 1 MB, and 3.2 s for 4 MB. Of 54 requests that we had timed on Cloudflare before, one took longer, with 11 s. So it doesn't make a usual day faster.
It's for objects that don't answer.

- **Everybody waits as before** if the browser doesn't show the original, such as TIFF files, and if the result may not stay in `cache`. With `"auto"`, that's also so for `fit: "cover"` and `frame`, because the original would be another picture.
- `serve()` asks for the source a second time then. If that takes longer than the conversion, the visitor gets the smaller file after all.
- This is only about `heavy`. With `convert` alone, nothing else can happen in the same thread meanwhile.
- `onError` hears about it. In a Worker, `after` has to keep the conversion alive, as with `cloudflare()`. Cloudflare gives it 30 s after the answer.

## What originals don't tell

Some visitors get a picture without a conversion: if that fails, if the file is too large, and with `patience`. Since version 0.19.0, such a file has the same pixels as the source, but not what the camera or a program has written. **The
place, the time, the device, names and comments are gone, and so are a film or a second photo behind the first one.** Phones add those to many photos, and they can have a place of their own. How to turn the picture and its colors (ICC) stay.

| | What happens |
| --- | --- |
| JPEG, PNG, WebP | Only known parts stay. Whatever else is in the file is gone. |
| AVIF, HEIC | The data of the camera becomes zeros, so the file has as many bytes as before. If the list of what is where comes after the picture, as in HEIC files of Samsung phones, the answer is 415. [Nothing converts HEIC files](api.md#heic-photos), and most browsers can't show them. |
| TIFF | The answer is 415. Its data can be anywhere, and only Safari shows such files. |
| GIF, SVG, BMP, ICO | They stay as they are, also with comments. Cameras don't write them. |

- **The file comes while it is read,** so nobody waits for the end, and no large file has to be in memory.
- **On Cloudflare, an object does it,** so the Worker takes 1 to 2 ms more than with `strip: false`, also for a large photo. Without an object, it takes about 3 ms for each megabyte: 14 to 23 ms for 5 MB. Up to 256 KB, the Worker always does it.
- A gain map for bright screens (HDR) is a second photo, too, so it's gone. Converted files don't have one, either.
- **`strip: false` leaves everything in,** and also sends TIFF and all HEIC files again: `serve({ ...cloudflare(), strip: false })`. It has to come after `cloudflare()`.

## When a picture can't be converted

The visitor gets it as it is, which is better than none, and the header `X-Kotsubu-Error` has [the code of the
error](api.md#errors). That is so for damaged files, for files above 32 MiB (with `cloudflare()` and `threads()`, [256 MiB for most JPEG files](api.md#resource-bounds)), for all files above 8 MiB without `heavy`, and if `heavy` fails twice. Of the 1,649 public pictures
of our benchmark, 10 come back like this with 360 or 1000 pixels, and all others are converted.

- **It doesn't tell where a photo was taken,** as in a converted file. [What else is gone](#what-originals-dont-tell)
- Such a file could have scripts, above all as SVG. So it gets a `Content-Security-Policy` that runs none.
- If the source isn't called a picture in its `Content-Type`, the answer is 415 without any content. If the source has another
  status than 200, the answer has the same one.
- Nobody tries a damaged or too large file again while the cache knows it. After all other errors, the next try is a minute later.
- Wrong options are your mistake and not the visitor's, so they are an error of the function.

**Never take the address of a source from a visitor without a check.** Otherwise, everybody can use your server to
read from others. Nor should they choose each `width`: give them a list with `widths`.

### No large files

`serve({ convert, maxBytes: 1_000_000 })` converts nothing with more than 1,000,000 bytes. Visitors get these files as they are, with `X-Kotsubu-Error: LIMIT_EXCEEDED`. `onError` doesn't hear about it, because you want this.
That helps if there is little time, such as [in a Worker on the free plan](limits.md).

- **If a source doesn't say its `Content-Length`,** or if it was sent compressed, `serve()` counts while it reads. If there is too much, it asks for the file a second time.
- **The pixels of the source hardly matter for a photo, but those of the result do.** On an EPYC 9V74, we expect about 4 ms for each million bytes of a JPEG file that becomes a WebP file, 0.1 ms for each million pixels of it,
  and 15 ms for each million pixels of the result. Cloudflare takes about twice as long. So also keep `width` or `widths` small.

## Cloudflare Workers

`kotsubu/cloudflare` makes every picture in a [Durable Object](https://developers.cloudflare.com/durable-objects/). It has 30 s
of CPU time for each, also on the free plan, where a Worker has 10 ms. [What we measured there](limits.md#large-pictures-on-the-free-plan)

```js
import { cloudflare, fromR2, Images } from "kotsubu/cloudflare";
import { serve } from "kotsubu/serve";

export { Images };
const images = serve(cloudflare());

export default {
    fetch(request, env) {
        const name = new URL(request.url).pathname.slice(1);
        return images(request, { source: async () => fromR2(await env.BUCKET.get(name)), widths: [400, 800, 1600] });
    },
};
```

The configuration only needs the name of the class, and no binding for it:

```json
{
    "main": "index.js",
    "compatibility_date": "2026-09-01",
    "migrations": [{ "tag": "v1", "new_sqlite_classes": ["Images"] }]
}
```

- **Each data center has four objects,** and the same picture always goes to the same one. So it's only converted once if many
  visitors want it at the same time. `cloudflare({ each: 8 })` makes it eight. Each of them has to start once, which takes about 0.25 s. Of 24 visitors who came one after another to objects that hadn't started yet, 4 waited for more than 0.2 s with
  four objects, and 8 with eight. So more objects only make sense if many new pictures come at once. We haven't measured that.
- **An object starts while the source is on its way.** The Worker calls it before it asks for the source, unless it has answered this Worker in the last 30 s. On 2027-01-02, we asked for new photos in ten data centers, twice
  after 12 minutes without any visitor. With a source that answered after 0.15 s, the picture was there 78 ms after that in the median, and not 127. With one that answered after 0.02 s, it was 115 ms instead of 130. Of ten visitors, the slowest
  waited as long as before after such a rest. This is one more request to an object for such a picture, also if there is no source at this address, and [the free plan has 100,000 a day](limits.md#large-pictures-on-the-free-plan). If `convert`
  makes light pictures in the Worker, nothing starts early. Large animations get another object than the one that has started, because nobody knows before the answer of the source that it's one.
- **Large animations have 16 objects of their own,** so that photos on the same page don't wait for them: a GIF file can need several seconds, and no still picture of ours took more than 0.2 s. These are GIF files, and animated WebP,
  AVIF and PNG files, with 256 KiB or more. For a GIF file, the `Content-Type` of the source says that, and for most others its first bytes do. They use the same class, so nothing changes in your configuration.
  `cloudflare({ animations: 8 })` makes it eight, and with 0, they take the same objects as all others. That is also so if you set `each`, unless you set `animations`, too.
- **If an object can't start, or hasn't after 0.7 s, the next one gets the same picture,** and the first one that starts makes it. The source is opened again for that. This helps
  [in the first half minute of a new Worker](limits.md#the-first-half-minute-of-a-new-worker). Files above 8 MiB wait for their object, because they would come twice, and so does everybody whose object has started.
- **An object has time, so files with `effort: "small"` [come later](#smaller-files-when-nobody-waits).** Each picture needs two calls of its object for that. The cache only gets one file, the
  better one, because that takes about half of the time of the Worker. Until then, the object gives the first file to everybody. If the second one hasn't started after 20 s, the cache gets the first one [for ten minutes](#ten-minutes-later). On a slower
  computer, that happened to up to 6 of the 30 pictures above.
- **With more time, some pictures become another kind of file.** Within 10 ms, 63 of these pictures with 360 pixels, and 202 with 1000, become WebP files, and most of them keep all or nearly all
  colors. They are drawings and parts of screens. An object makes AVIF files with losses from them, because these are at least a sixth smaller. If no pixel may change, set `lossless: true`.
- **Large JPEG files become small ones while they come.** So they are never in memory as a whole, and can have 256 MiB. Objects that share a thread read four of them at the same time, and the next ones wait. Progressive files, and those with
  `colors: "fine"` or results above 4 megapixels, need all of their bytes first. They can have 32 MiB, as all other formats.
- **GIF files only become pictures when all of their bytes are there.** A large one can need several seconds of CPU time. In trials where they began early, pieces of other files waited so long
  that Cloudflare ended the object, also with 16 objects only for them.
- **Many large GIF files at once still take a while.** With 30 of them, of 2.8 to 7.3 MiB, half of the files took more than 4.4 s on 2027-01-02, in Japan, the USA and Germany, and the slowest one 17 s. On top of that comes the way to the visitor.
  All 480 files of this trial became pictures. With version 0.19.0, where all pictures took the same four objects, a few stayed as they were, because requests had waited too long for an object. That can still happen.
- **Other files above 8 MiB come one after another** in all objects that share a thread. Such a file can need most of the 128 MB that Cloudflare gives. The
  others wait, and nobody reads them before. If a source doesn't say its `Content-Length`, it waits after the first 8 MiB, and if it has more than it says, after that.
- **An object reads at most 16 MiB of other sources at once,** because they all stay in memory until their picture is ready. The next ones wait, one after another, and nobody reads them before. Objects that share a thread have at most
  32 MiB together, with the sources that wait for a second file. 60 recordings and 60 photos of 7 MB each, all at once for 20 objects in one thread, needed up to 112 MB in three tries, of the 128 that Cloudflare gives. A source
  without a `Content-Length` counts as 8 MiB. So send this header, above all for a page with many pictures. If nothing moves for 10 s, for example because a connection hangs, the next one comes anyway.
- **The cache needs a domain of your own.** Cloudflare doesn't promise it for `workers.dev`. The first files stayed there when we tried it on 2027-01-02, but second files don't come there. [Shared results](#visitors-from-many-cities) work on both.
- **The Worker stays small in time, not in bytes.** It starts in 2 to 3 ms, because it compiles no codec before a picture needs it. It only
  runs its own code once, so that the first visitor doesn't pay for that. It has all codecs, so it's about as
  large as one with `kotsubu`.
- **Light pictures can stay in the Worker** with `serve({ ...cloudflare(), convert })`. This saves the way to the object. But it needs
  `await warmUp()`, with which the start took about 100 ms, and only 12 % of our public pictures are light enough with 360 pixels and `accept`, and 8 % with 1000. This is an
  estimate. **We haven't measured this way on Cloudflare.** The source also has to say its `Content-Length`.
- `cloudflare({ objects })` takes a binding, for a class with another name or in another Worker.

### Visitors from many cities

The cache of Cloudflare belongs to one data center, and there are hundreds of them. Each makes the same picture again for its first visitor. With `Pictures`, data centers near each other share their results. Export this class, too:

```js
export { Images, Pictures } from "kotsubu/cloudflare";
```

Then turn [Workers Cache](https://developers.cloudflare.com/workers/cache/) on for it, and only for it. This needs Wrangler 4.107.0 or newer:

```json
"exports": { "Pictures": { "type": "worker", "cache": { "enabled": true } } }
```

`serve(cloudflare())` finds it by itself. `kotsubu/vinext` and `kotsubu/opennext` have this class, too, and if a module of ours is your main module, as with Astro, it's exported already. In `cloudflare.config.ts`, the line is `Pictures: exports.worker({ cache: { enabled: true } })`.

**This is for websites with visitors from many cities. If nearly all of yours are near the same data center, hardly anything changes.** We tried it on Cloudflare on 2027-01-02, from 25 data centers in five regions, just after an upload or some minutes later:

| The first visitor in a data center waits | Without `Pictures` | With it |
| --- | ---: | ---: |
| Somebody nearby has the picture, 36 times | 117 ms, and 1 of 10 more than 295 ms | 54 ms, 112 ms |
| The same with a photo of 5 MB, 17 times | 347 ms, 598 ms | 103 ms, 141 ms |
| Nobody nearby has it, 21 times | 133 ms, 238 ms | 169 ms, 411 ms |

- **Your own code runs first, for every request.** So if it decides who may see a picture, it still does. Nothing with `private`, `no-cache` or `no-store` in `Cache-Control` is shared.
- **The first visitor of a region waits for about 0.04 s more.** That's how long this looks for somebody nearby before it also begins to make the picture. North America, Europe and Asia each made their own file.
- **Others get [the smaller file](#smaller-files-when-nobody-waits) at once.** It's shared when it's ready, which takes at least half a second, and up to about 20 s while new pictures are made all the time. Who comes sooner makes the picture again.
- **If there was no time or no room for a smaller file, the first one is shared, but only for ten minutes.** After that, each data center that has it [makes a smaller one](#ten-minutes-later), and shares that.
- **Nobody gets half a picture.** Only whole files are shared. If one doesn't arrive as a whole, the picture is made again.
- **It can cost more.** Every new picture of a data center needs one or two requests more, and one more of an object. And Cloudflare says that [with Workers Cache, requests for static files count, too](https://developers.cloudflare.com/workers/cache/#pricing), which are free
  otherwise. We couldn't find out if that is also so if it's only on for `Pictures`. A page has many such files, and the free plan has 100,000 requests a day. So this is off unless you turn it on.
- Each upload of your Worker begins with nothing to share. [`"cross_version_cache": true`](https://developers.cloudflare.com/workers/cache/configuration/#cross-version-caching) changes that.
- On your own computer, there is no Workers Cache, and everything works as without it.

### Workers Cache

Workers Cache can also answer before your Worker runs. That saves its CPU time for each visitor, but not its requests, and nobody is asked who may see a picture. Without `cloudflare()`, or for a Worker that only makes public pictures, `serve()` already sends all that it looks at: `Cache-Control`, `Vary` and `ETag`. So it only needs one line in the configuration:

```json
"cache": { "enabled": true }
```

Then leave out the option `cache`:

```js
const images = serve({ convert });
```

With a Durable Object, take only `heavy` of `cloudflare()`:

```js
const { heavy } = cloudflare();
const images = serve({ heavy });
```

It also works on `workers.dev`. As Cloudflare describes it, all data centers share the results, but we only saw that within a region. Your Worker runs once in a data center if many visitors want the same new picture there. A picture from this
cache takes no CPU time, but still counts as a request. It needs Wrangler 4.69.0 or newer.

- **Don't use both caches.** With `serve(cloudflare())` as it is, Workers Cache would keep the first file, and nobody would get [the smaller one](#smaller-files-when-nobody-waits). With only `heavy`, no second file is made.
  If the first visitor may wait for the smaller file, set `effort: "small"`.
- **Only use it for a Worker that does nothing but pictures,** or [turn it off for the other parts](https://developers.cloudflare.com/workers/cache/configuration/#per-entrypoint-caching). It keeps every answer, also pages, and those without `Cache-Control` for two hours.
- **None of your code runs for a picture that it has.** If you check who may see a picture, for example with a cookie, send `cacheControl: "private"`. Then it isn't kept.
- **The name of the host doesn't count,** only the path and everything after it. If two hosts have different pictures at the same path, don't use it.
- **More requests make the same picture again.** Each text in the header `Accept` counts as another one, and so does each `?w=`, even if `widths` makes the same width of them. Our `cache` knows that they are the same.
- **Each deployment starts with an empty cache,** unless you set `"cross_version_cache": true`.

### In place of the binding for Cloudflare Images

If your code calls `env.IMAGES`, it can stay. `imagesBinding()` has the same methods:

```js
import { Images, imagesBinding } from "kotsubu/cloudflare";

export { Images };
export default {
    fetch: (request, env, context) => app.fetch(request, { ...env, IMAGES: imagesBinding({ request }) }, context),
};
```

`input()`, `transform()`, `output()` and `info()` work, and so do `image()`, `contentType()` and `response()` of the result.

- **`transform()` takes** `width`, `height`, `fit` with `scale-down`, `contain`, `cover` and `crop`, and `gravity` with a side, `center` or `{ x, y }`.
- **Pictures never grow.** With Cloudflare, a small picture does for `contain` and `cover`. With `crop`, Cloudflare leaves a small one as it is, and Kotsubu cuts it to the shape.
- **Without `quality`, each picture gets what it needs.** Cloudflare uses 85.
- **Everything else is an error, and never left out in silence:** `blur`, `rotate`, `background`, `draw()`, `text()`, `hosted`, GIF files as results, and so on. Errors have a `code` as those of Cloudflare: 9412 isn't a
  picture, 9402 is too large, 9520 is a format that Kotsubu can't write, and 9432 is something that it can't do.
- **Nothing stays in a cache,** and the smaller file for later visitors doesn't come. So take `serve()` for new code.
- With `request`, all visitors of a data center share the same objects. Without it, each copy of your Worker has its own ones.
- Without the class `Images`, your Worker converts the pictures in its own time, and the log says so once.

## Node.js, Bun and Deno

`kotsubu/nodejs` has threads, because a conversion would stop all other requests, and `listener` for `node:http`:

```js
import { createServer } from "node:http";
import { listener, threads } from "kotsubu/nodejs";
import { memory, serve } from "kotsubu/serve";

const images = serve({ heavy: threads(), cache: memory() });
const site = request => images(request, { source: "https://example.com" + new URL(request.url).pathname, width: 800 });
createServer(listener(site)).listen(3000);
```

Bun and Deno take the function itself: `Bun.serve({ fetch: site })` and `Deno.serve(site)`. `threads(4)` starts up to four threads. By default, it's one
less than the computer has CPUs. Large JPEG files and animated GIF files go to a thread while they come, and it works on other pictures until the next bytes are there. Other files above 8 MiB wait for each other here, too, and the rest if they have more than 16 MiB for each thread together. Bun 1.3.14 can't run our WebAssembly modules, because it doesn't know
relaxed SIMD. 1.5.0 can.

## Somewhere else

`heavy` is one function. It gets a job, and gives `{ data, contentType }`. So another Worker, a queue or another server can do the work:

```js
const heavy = async ({ key, body, size, options, request }) => {
    const response = await fetch("https://other.example/convert", { method: "POST", body, duplex: "half", headers: { "x-options": JSON.stringify(options) } });
    if (!response.ok) throw new Error("The other server says " + response.status);
    return { data: new Uint8Array(await response.arrayBuffer()), contentType: response.headers.get("Content-Type") };
};
```

- `body` is the source: a stream that nobody has read, or a `Uint8Array`. `options` are those for `convert`. In JSON, `cpuMs: Infinity` becomes
  `null`, so leave it out there and set it at the other end.
- `size` says how many bytes the source has, or 0 if nobody knows it. A file above 8 MiB can need most of 128 MB, so don't make several at once in one Worker.
- `key` is the same for the same work. `request` is that of the visitor.
- `improve` is true if the result goes to a cache. Then the answer can have a function `improve()`, too, which gives a smaller file later, or nothing. With `held: true`, you promise to
  give the same answer to all others until then, and the cache only gets the better file.
- If the function fails, it gets a second chance with a new `body`. An error with the `code` of a
  [`KotsubuError`](api.md#errors) that no second try can change, such as `DECODE_FAILED`, has none.

## Keep what is made

A cache forgets: after the time in `Cache-Control`, which is a day if nobody has said anything, and four hours in Next.js, and sooner if it has no room. Then somebody waits for the same conversion again. A `store` keeps the results. It's off unless you turn it on:

| Where | What to write |
| --- | --- |
| Cloudflare | `serve(cloudflare({ store: true }))` |
| Next.js on Cloudflare | `withImages(site, { store: true })` |
| Node.js, Bun and Deno | `serve({ heavy: threads(), cache: memory(), store: folder("./pictures") })`, with `folder` from `kotsubu/nodejs` |
| Astro | `kotsubu({ store: true })` on Cloudflare, and the path of a folder with Node.js |

We tried it on Cloudflare on 2027-01-02, from five regions, with photos of 1.2 and 5.4 MB that became 640 pixels wide. This is how long the first visitor waited after the time of the files was over:

| 30 visits each, 60 in the first line | Without a store | With it |
| --- | ---: | ---: |
| Two minutes after the last visitor, both photos | 148 ms, and 1 of 10 more than 331 ms | 35 ms, 71 ms |
| After 12 minutes without anybody, the first picture of a page | 169 ms, 326 ms | 57 ms, 115 ms |
| The next picture of this page | 188 ms, 405 ms | 31 ms, 49 ms |

The object sleeps after a while, and the first picture waits until it's awake again. The Worker needs about 0.5 ms more of CPU time for such a visit: 2.0 and not 1.5 ms on average, and at most 6 and not 5. The free plan allows 10.

- **When its time is over, the next visitor gets the old file at once.** After that, `serve()` asks the source if it's still the same, and keeps the file if so. Next.js does the same on a server.
- **That needs `ETag` or `Last-Modified` in the answer of the source.** Without both, each picture is made again after the old file has gone out. On a page with many pictures, the next ones wait for that: with 42 on Cloudflare, each took 98 ms in the median, as long as a
  new one. So a store is no gain then, and writes two rows each time.
- **So after you have changed a picture, one visitor can still see the old one,** and others for a minute after that. This is for each data center. Give a changed picture a new address if that matters.
- **Nobody gets a file whose time has been over for more than a week** before the source has answered. `stale-while-revalidate=3600` in `Cache-Control` makes it an hour, and `must-revalidate` means never. Then a visitor waits for the source, but not for a conversion if it's the same.
- **If the source says 401, 403, 404 or 410, the file goes,** and the next visitor doesn't get it. One may still have seen it. If the source doesn't answer, or says 500, everybody gets the old file, and somebody asks again a minute later.
- **Only what everybody may see stays:** nothing with `private`, `no-store` or `no-cache` in `Cache-Control`, or if the source sends `Set-Cookie` or `Vary: Cookie`. If a visitor sends `Authorization`, `Cache-Control` has to say `public`. Your own code still runs first.
- **Other settings or another version of Kotsubu never get an old file.** Each has its own name.

### On Cloudflare

The files are in the storage of a Durable Object, one for each data center. You don't need to set up anything else.

- **It has limits, because the free plan does.** [All objects of an account may write 100,000 rows a day there, and have 5 GB](https://developers.cloudflare.com/durable-objects/platform/pricing/). After that many rows, no object of the account starts until the next day. So each of ours writes at most 2,000 rows a day,
  and keeps at most 256 MiB. A new file needs two rows, and one that somebody still wants two more each day. With more than that, new files just don't stay, and everything else goes on. `store: { rows: 10_000, bytes: 2 ** 30 }` changes both.
- With more than about 50 busy data centers, these limits together can still be more than the free plan has. Then set lower ones.
- If there is no more room, the oldest files go, and after a month those that nobody has wanted. Files with more than 1.9 MB don't stay.

### In a folder

`folder(path, { bytes })` has at most 1 GiB, if you don't say anything else. Then those go that nobody has asked for the longest. Several processes can share a folder. It never touches other files in there. So after a restart, nothing has to be made again.

### Somewhere else

A store has `match(key, request)`, `put(key, response, request)` and `delete(key, request)`, and all of them give promises. It gives back what it has, and doesn't look at the time. It may forget anything. If it fails, or takes longer than 0.04 s, the picture is made as without it.

## The cache

A cache has `match(key)`, which gives a `Response` or nothing, and `put(key, response)`. Keys are addresses. So a
[Cache](https://developer.mozilla.org/en-US/docs/Web/API/Cache) of the standard fits as it is, such as `await caches.open("images")` in Deno. `memory(bytes)`
of `kotsubu/serve` keeps the newest results in this process, by default 64 MiB. `Cache-Control` says how long a result may stay. A key can get a second file later, which is smaller.

The key has the source, all options and the formats that the browser shows. All browsers together have only three of these: with AVIF, with WebP, and without
both. It doesn't know when the source changes. So give a changed source a new address, or a short `Cache-Control`.
