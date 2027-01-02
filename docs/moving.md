# From 0.20 to 0.21

[Quick start](../README.md) · [Serve pictures](serve.md) · [On Cloudflare](cloudflare.md) · [Whole websites](website.md) · [API](api.md) · [Changelog](../CHANGELOG.md)

`convert`, `optimize`, `metadata`, `placeholder` and `warmUp` stay as they are, except for [their options below](#options-that-are-gone). What answers requests is new: there is one class, and it learns from a provider where it runs.

**Before**

```js
import { cloudflare, Images } from "kotsubu/cloudflare";
import { serve } from "kotsubu/serve";

export { Images };
const images = serve(cloudflare());

export default {
  fetch(request) {
    const { pathname } = new URL(request.url);
    return images(request, { source: "https://example.com" + pathname, widths: [400, 800, 1600] });
  },
};
```

**Now**

```js
import { Kotsubu } from "kotsubu";
import { cloudflare } from "kotsubu/cloudflare";
export { Images } from "kotsubu/cloudflare";

const images = new Kotsubu(cloudflare());

export default {
  fetch: request => images.fetch(request, { origin: "https://example.com", widths: [400, 800, 1600] }),
};
```

The configuration of the Worker stays the same. Results have new names, so each picture is made once more.

## Functions

| 0.20 | 0.21 |
| --- | --- |
| `serve(cloudflare())` | `new Kotsubu(cloudflare())`, and `images.fetch(request, …)` for `images(request, …)` |
| `serve({ heavy: threads(), cache: memory() })` | `new Kotsubu(node())` |
| `createServer(listener(answer)).listen(3000)` | `listen(3000, answer)` |
| `fromR2(await bucket.get(name))` | `bucket.get(name)` |
| `kotsubu/nodejs` | `kotsubu/node`. Its `convert` is `new Kotsubu(node()).convert` |
| `createKotsubu([jpeg, png, webp])` | `new Kotsubu({ formats: [jpeg, png, webp] })`, also from `kotsubu/custom`. The class has all functions of the package |
| `kotsubu/webp`, `kotsubu/avif` | [`kotsubu/custom` with these formats](#kotsubuwebp-and-kotsubuavif), or `kotsubu/lite` |
| `createPlaceholder(kotsubu)` | `images.placeholder` |
| `imagesBinding()` of `kotsubu/cloudflare` | The same function of [`kotsubu/cloudflare-images`](cloudflare-images.md) |
| `imagesBinding({ objects: {} })` | The same without the class `Images` in your Worker |
| A `heavy` or a `cache` of your own | [A provider of your own](provider.md). `match` of a cache is called `get` there, and `put` is called `set` |

## `kotsubu/webp` and `kotsubu/avif`

Both are gone. `kotsubu/lite` reads and writes all that `kotsubu/webp` did, and only this one word changes. The Worker gets about 230 KB larger after gzip, which is no problem for most: Cloudflare allows 64 MiB before gzip.

To keep it as small as it was, put the same formats together:

```js
import { Kotsubu } from "kotsubu/custom";
import readGif from "kotsubu/read/gif";
import readJpeg from "kotsubu/read/jpeg";
import readPng from "kotsubu/read/png";
import readWebp from "kotsubu/read/webp";
import writeWebp from "kotsubu/write/webp";

const { convert } = new Kotsubu({ formats: [readGif, readJpeg, readPng, readWebp, writeWebp] });
```

For `kotsubu/avif`, that's `read/jpeg`, `read/png`, `read/webp` and `write/avif`. Then AVIF is the format without the option `format`, as before.

## Options that are gone

Each one is an error now that says what to do.

| Option | In its place |
| --- | --- |
| `patience` | Nothing. In front of your own website, the original comes first if a picture takes too long, and the smaller one is for the next visitor. With `origin` and `source`, visitors wait for what they have asked for. |
| `cacheControl` | The header `Cache-Control` of the original. `source` can give a `Response` with it. |
| `key` | Nothing. Each address is one picture. If it depends on who asks, `source` runs for each request with `Cookie` or `Authorization`. |
| `accept` of `serve()` | `format`, or nothing: the browser says it. |
| `maxBytes` | Nothing. To leave large files as they are, look at their size before you call `fetch`. |
| `strip` | Nothing. Originals never say where they were taken. |
| `cpuMs`, `colors` | `effort` |
| `format: "auto"` with `accept` | Only `accept` |
| `format: "auto"` without `accept` | Nothing, for a WebP file as before. In a `kotsubu/custom` that can't write WebP, `accept: null` gives the same file. For `convert`, so does `accept: ["webp", "jpeg", "png"]` |
| `warmUp({ format: "auto" })` | `warmUp({ format: "avif" })` |
| `objects`, `each` | Nothing. Kotsubu chooses them. |
| `format` of `withImages()` | Nothing. Each browser gets the smallest format that it shows. |
| `patience` of `withImages()` and of `kotsubu()` for Astro | Nothing. Visitors wait for the picture. |

[All changes of `convert`](../CHANGELOG.md#fewer-options)

## What else is different

- **The address of the request is a part of the name in the cache if `source` is a function.** `serve()` did the same without `key`.
- **With `Cookie` or `Authorization`, `source` runs for each request.** Before, it didn't run for a picture that was in the cache.
- The text of an error for an option that nobody knows also says what you may have meant.
- `export default images` is an error that says what to write, because Cloudflare gives more than the request to `fetch`.
- `kotsubu/lite` has the same class with fewer formats, and [the objects use these, too](../README.md#choose-an-entry-point). Before, a Worker with `kotsubu/cloudflare` had all formats.
- On Cloudflare, no object starts early for an address that ends with `.gif`.
