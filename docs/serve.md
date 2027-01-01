# Serve pictures

[Quick start](../README.md) · [API](api.md) · [What fits into 10 ms](limits.md)

`serve()` makes a function from a `Request` to a `Response`. It gets the source, makes it as small as this browser allows, and
keeps the result in a cache. It only uses web standards, imports no codec, and has 3 KB after gzip. So it runs wherever these
standards do: we test it in Cloudflare Workers, Node.js, Bun and Deno.

```js
const images = serve({ convert, heavy, cache, onError });
const response = await images(request, { source, width: 800 });
```

| For `serve()` | What it is |
| --- | --- |
| `heavy` | A function that makes a picture [somewhere else](#somewhere-else), where it has more time or stops nobody |
| `convert` | `convert` of `kotsubu` or of a smaller entry. Without `heavy`, it makes all pictures right here, from files of up to 8 MiB. With both, it makes those that are probably light |
| `cache` | [Where results stay](#the-cache). Without it, each request makes its picture again |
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

## When a picture can't be converted

The visitor gets it as it is, which is better than none, and the header `X-Kotsubu-Error` has [the code of the
error](api.md#errors). That is so for damaged files, for files above 32 MiB, or above 8 MiB without `heavy`, and if `heavy` fails twice. Of the 1,649 public pictures
of our benchmark, 10 come back like this with 360 or 1000 pixels, and all others are converted.

- Such a file could have scripts, above all as SVG. So it gets a `Content-Security-Policy` that runs none.
- If the source isn't called a picture in its `Content-Type`, the answer is 415 without any content. If the source has another
  status than 200, the answer has the same one.
- Nobody tries a damaged or too large file again while the cache knows it. After all other errors, the next try is a minute later.
- Wrong options are your mistake and not the visitor's, so they are an error of the function.

**Never take the address of a source from a visitor without a check.** Otherwise, everybody can use your server to
read from others. Nor should they choose each `width`: give them a list with `widths`.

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
  visitors want it at the same time. `cloudflare({ each: 8 })` makes it eight. We haven't compared these numbers.
- **An object has time, so it uses `effort: "small"`.** With that, 1,498 public still pictures with `accept` get 10 % smaller on average with 360 pixels, and
  11 % with 1000, than with the usual effort, and look about the same. Only 23 of these 2,996 files get larger, and 3 by more than 2 %. A photo with 1000 pixels
  takes about 0.8 s instead of 0.04, by our estimate. Set `effort: "balanced"` if you want the usual one, or `cpuMs: 100` for something between them.
- **With more time, some pictures become another kind of file.** Within 10 ms, 63 of these pictures with 360 pixels, and 202 with 1000, become WebP files, and most of them keep all or nearly all
  colors. They are drawings and parts of screens. An object makes AVIF files with losses from them, because these are at least a sixth smaller. If no pixel may change, set `lossless: true`.
- **Files above 8 MiB have an object for themselves, which makes one after another.** Such a photo can need most of the 128 MB that Cloudflare gives. The
  others wait, and nobody reads them before. If a source doesn't say its `Content-Length`, it waits after the first 8 MiB.
- **The cache needs a domain of your own.** On `workers.dev`, expect that each request makes its picture again.
- **The Worker stays small in time, not in bytes.** It starts in 2 to 3 ms, because it compiles no codec before a picture needs it. It only
  runs its own code once, so that the first visitor doesn't pay for that. It has all codecs, so it's about as
  large as one with `kotsubu`.
- **Light pictures can stay in the Worker** with `serve({ ...cloudflare(), convert })`. This saves the way to the object. But it needs
  `await warmUp()`, with which the start took about 100 ms, and only 12 % of our public pictures are light enough with 360 pixels and `accept`, and 8 % with 1000. This is an
  estimate. **We haven't measured this way on Cloudflare.** The source also has to say its `Content-Length`.
- `cloudflare({ objects })` takes a binding, for a class with another name or in another Worker.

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
less than the computer has CPUs. Files above 8 MiB wait for each other here, too. Bun 1.3.14 can't run our WebAssembly modules, because it doesn't know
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
- If the function fails, it gets a second chance with a new `body`. An error with the `code` of a
  [`KotsubuError`](api.md#errors) that no second try can change, such as `DECODE_FAILED`, has none.

## The cache

A cache has `match(key)`, which gives a `Response` or nothing, and `put(key, response)`. Keys are addresses. So a
[Cache](https://developer.mozilla.org/en-US/docs/Web/API/Cache) of the standard fits as it is, such as `await caches.open("images")` in Deno. `memory(bytes)`
of `kotsubu/serve` keeps the newest results in this process, by default 64 MiB. `Cache-Control` says how long a result may stay.

The key has the source, all options and the formats that the browser shows. All browsers together have only three of these: with AVIF, with WebP, and without
both. It doesn't know when the source changes. So give a changed source a new address, or a short `Cache-Control`.
