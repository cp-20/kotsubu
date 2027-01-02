# Serve pictures

[Quick start](../README.md) · [Cloudflare](cloudflare.md) · [Whole websites](website.md) · [Astro](astro.md) · [Next.js](next.md) · [API](api.md) · [From 0.20](moving.md)

`images.fetch()` takes a `Request` and gives a `Response` with a picture. It gets the original, makes it as small as this browser allows, and keeps the result in a cache.
[When nobody waits, it looks for an even smaller file.](#smaller-files-when-nobody-waits)

```js
const images = new Kotsubu(cloudflare());
const response = await images.fetch(request, { origin: "https://example.com", width: 800 });
```

**A provider says where the work happens, and where results stay.** There are two, and [you can write one of your own](provider.md):

| | Who makes the pictures | Where results stay |
| --- | --- | --- |
| `cloudflare()` of `kotsubu/cloudflare` | [Durable Objects](cloudflare.md), with 30 s of CPU time for each request | The cache of the data center |
| `node()` of `kotsubu/node` | [Threads](#nodejs-bun-and-deno), so other requests go on | The memory of the process, up to 64 MiB |

Without a provider, `new Kotsubu()` does everything right where it's called, which stops all other requests of a server. Only then, it also has [`warmUp()`](api.md#warmup). Both providers have the option `keep`, with which [results stay longer](#keep-what-is-made).

## Options

| Where the original is | |
| --- | --- |
| `origin` | The website with the originals, such as `"https://example.com"`. The path of the request goes behind it, without `?…` |
| `source` | One original: its address, or [a function that gives it](#a-function-for-the-original) |
| None of them | It's [your own website](website.md), and its pictures get smaller at their addresses |

| What the picture is like | |
| --- | --- |
| `widths` | The widths that visitors can choose with `?w=`. They get the next larger one, or else the largest |
| `width`, `height`, `fit`, `position` | As for [`convert`](api.md#options) |
| `format` | One format for everybody. Without it, [each browser gets the smallest one that it shows](api.md#the-smallest-format): AVIF or WebP, or else JPEG or PNG |
| `quality`, `lossless`, `frame` | As for `convert`. Without a `quality`, each picture gets what it needs |
| `effort` | Without it, each picture gets [a second, smaller file](#smaller-files-when-nobody-waits) after the answer |
| `dpr` | How many pixels the screen has for each one of the page: a number, or `"auto"` |

Every other name is an error that says what to write.

- **For sharp screens,** `dpr: "auto"` takes `?dpr=2`, or the header `Sec-CH-DPR` of browsers that send it, and makes it 1, 2 or 3. It
  is the [option of `convert`](api.md#dense-screens): the sides get so many times as long, and photos only about half the bytes of other files with so many pixels. Most pages don't need this: `<img srcset="…">` with `?w=` works in every browser.
- **For banners and tiles,** `fit: "cover"` and `position` work [as in `convert`](api.md#cut-to-a-shape). With `widths`, the `height` belongs to `width`, or to the largest one of `widths`
  if there is none. For a smaller `?w=`, it gets smaller, too, so that the shape stays.
- **The answer has** `ETag`, `Vary`, `Cache-Control` and `X-Content-Type-Options`. A browser that has the file already gets
  the status 304.

This banner is three times as wide as high for everybody, and has the pixels that the screen needs:

```js
const banner = { widths: [400, 800, 1200], height: 400, fit: "cover", position: { y: 0.3 }, dpr: "auto" };
const response = await images.fetch(request, { origin: "https://example.com", ...banner });
```

`?w=800` gives up to 800 × 267 pixels, and `?w=800&dpr=2` up to 1600 × 534.

## A function for the original

`source` can be a function. It gives a `Response`, a file of R2, a `Blob`, bytes, or `null` if there is none, which is a 404:

```js
app.get("/avatars/:id", c => images.fetch(c.req.raw, {
    source: () => c.env.BUCKET.get(c.req.param("id")),
    width: 96, height: 96, fit: "cover",
}));
```

- **It only runs if the cache has no result,** so a picture that was there before costs nothing. It can run a second time for the same picture, for example after an error.
- **If somebody sends `Cookie` or `Authorization`, it runs for each request.** Then it can give each visitor another picture at the same address, or none. The result only comes from the cache if the original says with `ETag` or `Last-Modified` that it's the same one.
- **Don't pass on what the visitor has sent,** as `fetch(address, c.req.raw)` does. With a header `Range`, that gives a part of the file, which is an error for this visitor. Kotsubu never keeps such a picture.
- **The address of the request names the result in the cache,** also what comes after `?`. So one address is one picture.
- `Cache-Control` of the original says how long a result may stay. With R2, that's `httpMetadata.cacheControl` of the file. Without one, it's a day. To say something else, give a `Response` with this header.

### Pictures for some only

**Check who may see a picture before you call `fetch`.** The function `source` is no place for it, because it doesn't run for a picture that is in the cache:

```js
app.get("/albums/:id/:name", async c => {
    if (!await mayOpen(c, c.req.param("id"))) return c.body(null, 401);
    return images.fetch(c.req.raw, {
        source: async () => {
            const file = await c.env.BUCKET.get(`${c.req.param("id")}/${c.req.param("name")}`);
            return file && new Response(file.body, { headers: { "Content-Type": "image/jpeg", "Content-Length": file.size, "Cache-Control": "private, max-age=3600" } });
        },
        widths: [400, 1600],
    });
});
```

With `private`, only the browser of this visitor keeps the result. Each visit makes it again. Without it, the result stays in the cache behind your check, and caches between you and the visitor may keep it, too.

## Smaller files when nobody waits

A small AVIF file of a still picture takes about ten times as long as a usual one. So the first visitor gets the usual one. After that, `cloudflare()` and
`node()` search longer for the same picture, with `effort: "small"`. If that file is smaller, it takes the place of the first one in the cache, and everybody who comes later gets it.

| Pages with 30 public pictures, 1,000 pixels | One new picture, median | All 30 at once | Bytes of the 30 |
| --- | ---: | ---: | ---: |
| The first visitor | 32 ms | 0.81 s | 1,528 KB |
| The same with `effort: "small"` | 344 ms | 10.9 s | 1,378 KB |
| Later visitors, 14 s after the first one or sooner | from the cache | from the cache | 1,380 KB |

These are medians of 90 pictures, and of three pages, with `cloudflare()` of version 0.19.0 in `workerd` on two servers with an EPYC 9V74. All objects share one thread there. 87 of the 90 pictures got a smaller file. With 360 pixels, the
30 files have 297 KB instead of 332. On Cloudflare, each of the four objects had a thread of its own on 2027-01-02. There, we asked for the same three pages, and all smaller files were there 12 s after the first visitor, or sooner.
With three threads in Node.js, the 30 take 0.24 s, and the smaller files were there after 10 s, medians of the same three pages. Of 1,498 public still pictures, files with `"small"` are 10 % smaller on average with 360 pixels, and 11 % with 1000.

- **Visitors don't wait for it.** Once such a search runs, it can't stop, and it can take more than a second. With `cloudflare()`, objects that no visitor needs do it, and with `node()` at most half of the threads, where no new picture comes then.
- **Somebody who scrolls or looks at one new page after another doesn't notice it.** On 2027-01-02, we asked Cloudflare for 42 new pictures, eight times: always six, and then a second without any. 13 of the 336 took more than 0.5 s. With one object for both files, it was 53. With
  ten at a time and 2 s in between, it was 3 and not 42. The smaller files came as often as before.
- **If all of it has to happen in one thread,** somebody may have to wait, for up to about 1.2 s on an EPYC 9V74. So the search only begins when nobody has come for a while: half a second with `wrangler dev`, and two seconds with `node()` on a computer with one or two CPUs.
- **All other files are small at once,** because that takes about 2 ms more at most on average: WebP, JPEG and PNG files, and all animations from GIF files. One `frame` of them is a still picture, so it can get a smaller AVIF file later.
- **Set `effort` if you want only one file.** Then nothing comes later, and the visitor waits as long as it takes: with `"balanced"` for the usual one, and with `"small"` for the smaller one.
- **The source isn't read again for this.** It stays in memory until then, up to 24 MiB for all objects that share one thread, and 64 MiB in Node.js. If there is no room, the first file stays
  [for ten minutes](#ten-minutes-later). If the source has more than 8 MiB, it stays for good. Of a page with 30 photos of phones, 3.9 MB each, 7 got a smaller file with one thread for all objects. With 24 MiB for each of the four objects, it was 24. We expect that on
  Cloudflare where each object has a thread of its own, but haven't checked it.
- **Each of the two files has its own `ETag`.** A browser with the first one gets the second one when it asks again, and not the status 304.
- Pictures with more than about 1.5 megapixels get a shorter search, which saves less.
- Nothing comes later if the result may not stay in a cache: with `private`, `no-cache` or `no-store` in `Cache-Control`, and with `cloudflare()` on `workers.dev` without [`Pictures`](cloudflare.md#visitors-from-many-cities).

### Ten minutes later

**If there was no time or no room for a smaller file, somebody tries it again ten minutes later.** The next visitor after that still gets the first file at once. When nobody else needs the thread, the source is read again, and a smaller
file takes its place. We tried this with a page of 30 large photos, 3.6 MB each, and one thread for all objects. 6 of them got a smaller file at once, and the other 24 within 15 s of the first visit after that time. Then the page had 3.4 % fewer bytes with
1000 pixels, and 5.4 % with 360. If there is no time again, it takes ten more minutes.
On Cloudflare, where the four objects had more room, 19 of the 30 got a smaller file at once with 1000 pixels, and the other 11 later, which was 1.6 % of the bytes. With 360, it was 21 and 9, and 2.5 %. For both, we made the ten minutes shorter.

## What originals don't tell

Some visitors get a picture without a conversion: if that fails, if the file is too large, and [in front of a website](website.md) if it takes too long. Such a file has the same pixels as the source, but not what the camera or a program has written. **The
place, the time, the device, names and comments are gone, and so are a film or a second photo behind the first one.** Phones add those to many photos, and they can have a place of their own. How to turn the picture and its colors (ICC) stay.

| | What happens |
| --- | --- |
| JPEG, PNG, WebP | Only known parts stay. Whatever else is in the file is gone. |
| AVIF, HEIC | The data of the camera becomes zeros, so the file has as many bytes as before. If the list of what is where comes after the picture, as in HEIC files of Samsung phones, the answer is 415. [Nothing converts HEIC files](api.md#heic-photos), and most browsers can't show them. |
| TIFF | The answer is 415. Its data can be anywhere, and only Safari shows such files. |
| GIF, SVG, BMP, ICO | They stay as they are, also with comments. Cameras don't write them. |

- **The file comes while it is read,** so nobody waits for the end, and no large file has to be in memory.
- **On Cloudflare, an object does it,** so the Worker takes 1 to 2 ms more than for a file that stays as it is, also for a large photo. Without an object, it takes about 3 ms for each megabyte: 14 to 23 ms for 5 MB. Up to 256 KB, the Worker always does it.
- A gain map for bright screens (HDR) is a second photo, too, so it's gone. Converted files don't have one, either.

## When a picture can't be converted

The visitor gets it as it is, which is better than none, and the header `X-Kotsubu-Error` has [the code of the
error](api.md#errors). That is so for damaged files, for files above 32 MiB, or [256 MiB for most JPEG files](api.md#resource-bounds), and if the work of a provider fails twice. Of the 1,649 public pictures
of our benchmark, 10 come back like this with 360 or 1000 pixels, and all others are converted.

- **It doesn't tell where a photo was taken,** as in a converted file. [What else is gone](#what-originals-dont-tell)
- Such a file could have scripts, above all as SVG. So it gets a `Content-Security-Policy` that runs none.
- If the source isn't called a picture in its `Content-Type`, the answer is 415 without any content. If the source has another
  status than 200, the answer has the same one.
- `new Kotsubu(provider, { onError(error, request) {} })` hears about it. By default, that's `console.error`.
- Nobody tries a damaged or too large file again while the cache knows it. After all other errors, the next try is a minute later.
- Wrong options are your mistake and not the visitor's, so they are an error of `fetch`.

**Never take the address of a source from a visitor without a check.** Otherwise, everybody can use your server to
read from others. Nor should they choose each `width`: give them a list with `widths`.

## Node.js, Bun and Deno

`kotsubu/node` has threads, because a conversion would stop all other requests, and `listen`, which is a server of `node:http` for a function from a `Request` to a `Response`:

```js
import { Kotsubu } from "kotsubu";
import { listen, node } from "kotsubu/node";

const images = new Kotsubu(node());

listen(3000, request => images.fetch(request, { origin: "https://example.com", widths: [400, 800, 1600] }));
```

Bun and Deno take the function itself: `Bun.serve({ fetch: request => images.fetch(request, …) })` and `Deno.serve(request => images.fetch(request, …))`. `listen` doesn't pass on what somebody sends in a request, so only give it the addresses of your pictures.

There is at most one thread less than the computer has CPUs, and [if there is little memory, there are fewer](api.md#threads). Large JPEG files and animated GIF files go to a thread while they come, and it works on other pictures until the next bytes are there. Other files above 8 MiB wait for each other, and the rest if they have more than 16 MiB for each
thread together. Bun 1.3.14 can't run our WebAssembly modules, because it doesn't know relaxed SIMD. 1.5.0 can.

## Keep what is made

A cache forgets: after the time in `Cache-Control`, which is a day if nobody has said anything, and four hours in Next.js, and sooner if it has no room. Then somebody waits for the same conversion again. With `keep`, the results stay. It's off unless you turn it on:

| Where | What to write |
| --- | --- |
| Cloudflare | `new Kotsubu(cloudflare({ keep: true }))` |
| Next.js on Cloudflare | `withImages(site, { keep: true })` |
| Node.js, Bun and Deno | `new Kotsubu(node({ keep: "./pictures" }))` |
| Astro | `kotsubu({ keep: true })` on Cloudflare, and the path of a folder with Node.js |

We tried it on Cloudflare on 2027-01-02, from five regions, with photos of 1.2 and 5.4 MB that became 640 pixels wide. This is how long the first visitor waited after the time of the files was over:

| 30 visits each, 60 in the first line | Without `keep` | With it |
| --- | ---: | ---: |
| Two minutes after the last visitor, both photos | 148 ms, and 1 of 10 more than 331 ms | 35 ms, 71 ms |
| After 12 minutes without anybody, the first picture of a page | 169 ms, 326 ms | 57 ms, 115 ms |
| The next picture of this page | 188 ms, 405 ms | 31 ms, 49 ms |

The object sleeps after a while, and the first picture waits until it's awake again. The Worker needs about 0.5 ms more of CPU time for such a visit: 2.0 and not 1.5 ms on average, and at most 6 and not 5. The free plan allows 10.

- **When its time is over, the next visitor gets the old file at once.** After that, Kotsubu asks the source if it's still the same, and keeps the file if so. Next.js does the same on a server.
- **That needs `ETag` or `Last-Modified` in the answer of the source.** Without both, each picture is made again after the old file has gone out. On a page with many pictures, the next ones wait for that: with 42 on Cloudflare, each took 98 ms in the median, as long as a
  new one. So `keep` is no gain then, and writes two rows each time.
- **So after you have changed a picture, one visitor can still see the old one,** and others for a minute after that. This is for each data center. Give a changed picture a new address if that matters.
- **Nobody gets a file whose time has been over for more than a week** before the source has answered. `stale-while-revalidate=3600` in `Cache-Control` makes it an hour, and `must-revalidate` means never. Then a visitor waits for the source, but not for a conversion if it's the same.
- **If the source says 401, 403, 404 or 410, the file goes,** and the next visitor doesn't get it. One may still have seen it. If the source doesn't answer, or says 500, everybody gets the old file, and somebody asks again a minute later.
- **Only what everybody may see stays:** nothing with `private`, `no-store` or `no-cache` in `Cache-Control`, or if the source sends `Set-Cookie` or `Vary: Cookie`. If a visitor sends `Authorization`, `Cache-Control` has to say `public`. Your own code still runs first.
- **Other settings or another version of Kotsubu never get an old file.** Each has its own name.

### On Cloudflare

The files are in the storage of a Durable Object, one for each data center. You don't need to set up anything else.

- **It has limits, because the free plan does.** [All objects of an account may write 100,000 rows a day there, and have 5 GB](https://developers.cloudflare.com/durable-objects/platform/pricing/). After that many rows, no object of the account starts until the next day. So each of ours writes at most 2,000 rows a day,
  and keeps at most 256 MiB. A new file needs two rows, and one that somebody still wants two more each day. With more than that, new files just don't stay, and everything else goes on.
- With more than about 50 busy data centers, these limits together can still be more than the free plan has. Then leave `keep` out.
- If there is no more room, the oldest files go, and after a month those that nobody has wanted. Files with more than 1.9 MB don't stay.

### In a folder

The folder has at most 1 GiB. Then those files go that nobody has asked for the longest. Several processes can share a folder. Kotsubu never touches other files in there. So after a restart, nothing has to be made again.

## The cache

`cloudflare()` uses the cache of the data center, and `node()` the memory of the process. `Cache-Control` of the original says how long a result may stay there. [A provider of your own](provider.md#a-cache-of-your-own) can use something else.

The name of a result has the source, all options, the formats of your `Kotsubu` and those that the browser shows. All browsers together have only three of these: with AVIF, with WebP, and without
both. It doesn't know when the original changes. So give a changed one a new address, or a short `Cache-Control`. Only [in front of your own website](website.md), a changed picture is new at once.
