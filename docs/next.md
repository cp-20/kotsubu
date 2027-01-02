# Pictures in Next.js

[Quick start](../README.md) · [Astro](astro.md) · [Serve pictures](serve.md) · [Whole websites](website.md) · [API](api.md)

`next/image` asks for its pictures at `/_next/image`. Kotsubu can answer there. Your pages and `next.config` stay as they are.

| Where your website runs | What to do |
| --- | --- |
| Cloudflare, with [vinext](#vinext) | Change two lines of `cloudflare.config.ts` |
| Cloudflare, with [OpenNext](#opennext) | Add a file with four lines |
| [Everywhere else](#a-route-of-your-own), also Cloudflare with upwind | Add a route, and a loader |

**Is this for you?** vinext and OpenNext can use Cloudflare Images. That is [free for 5,000 new pictures or sizes in a month](https://developers.cloudflare.com/images/pricing/), and after that, new ones are an
error on the free plan. Kotsubu has no such limit, and keeps the results in your own cache. Without either of them, visitors get every picture in its full size.

For both, Kotsubu asks your website for the picture as it is. So that still checks the address and the width, and only takes files of other websites if `next.config` allows it. Then [`kotsubu/serve`](serve.md)
converts it: the first visitor gets a file soon, a smaller one [takes its place when nobody waits](serve.md#smaller-files-when-nobody-waits), and the results stay in the cache of Cloudflare. [With visitors from many cities](serve.md#visitors-from-many-cities), data centers can share them.
We have tried this once on Cloudflare, on the free plan, on 2027-01-02 with vinext 1.4.9, and with OpenNext 1.21.2 and Next.js 16.5.3. The first visitor got an AVIF file after 0.8 and 1.1 s, and the second one got it from the cache after 0.05 s.

**Next.js itself can need more than the 10 ms of CPU time that a Worker has on the free plan.** Cloudflare stopped none of our requests, but doesn't promise that. This is the CPU time of the Worker, without the object, on 2027-01-02:

| Right after an upload, four times | vinext 1.4.9 | OpenNext 1.21.2 |
| --- | ---: | ---: |
| The page, without any picture | 55 to 111 ms | 97 to 319 ms |
| The first picture after that | 6, 8, 12 and 24 ms | 3, 5, 10 and 10 ms |
| Four more new pictures, while the Worker runs | 3 to 5 ms | 1 to 4 ms |

vinext and Next.js also run their own code and your middleware before each picture. In another test with vinext, 16 first pictures took 17 ms on average. Without Kotsubu, vinext took 14 ms to find such a picture, and without vinext, Kotsubu took 4 ms. Nearly all
of these pictures came to a copy of the Worker that had just started, and not to the one that had made the page.

## vinext

```ts
// cloudflare.config.ts
import { bindings, defineConfig, exports } from "cf/config";

export default defineConfig({
    worker: {
        // Everything else stays.
        entrypoint: "kotsubu/vinext/worker",
        exports: { Images: exports.durableObject({ storage: "sqlite" }) },
    },
});
```

Before, `entrypoint` was `"vinext/server/fetch-handler"`. You don't need `imagesOptimizer()` or the binding `IMAGES`, so remove them from `vite.config` and from here. If you have a Worker of your own, put this around its handler:

```js
import handler from "vinext/server/fetch-handler";
import { withImages } from "kotsubu/vinext";

export { Images } from "kotsubu/vinext";
export default withImages(handler);
```

**Your middleware still decides who may see a picture,** also if it's in the cache: vinext gets asked every time.

## OpenNext

OpenNext calls this [a custom worker](https://opennext.js.org/cloudflare/howtos/custom-worker):

```js
// worker.mjs
import site from "./.open-next/worker.js";
import { withImages } from "kotsubu/opennext";

export * from "./.open-next/worker.js";
export { Images } from "kotsubu/opennext";
export default withImages(site);
```

```jsonc
// wrangler.jsonc: everything else stays
{
    "main": "worker.mjs",
    "migrations": [{ "tag": "v1", "new_sqlite_classes": ["Images"] }]
}
```

If you have migrations already, add one with a new tag. The binding `IMAGES` isn't needed. When you deploy, OpenNext 1.21.2 says that no class `Images` is exported. You can ignore that: a helper of OpenNext that runs on your computer looks for it, and the object works.

**OpenNext never asks your middleware about pictures,** with or without Kotsubu. Everybody who knows the address gets them.

## What is different

- **Browsers get AVIF, also if `formats` in `next.config` doesn't name it.** Kotsubu doesn't read `formats`. A browser only gets what it says that it shows. `withImages(site, { format: "webp" })` makes WebP for everybody.
- **Animations get smaller, too.** Next.js sends them as they are. A GIF becomes an animated AVIF or WebP file.
- **The quality follows from the picture.** Next.js writes 75 into every address if you don't set `quality`. So Kotsubu takes 75 as no answer, and uses what the picture needs. Other numbers count.
- **AVIF files are larger than those of sharp with its usual quality, because they look better:** 31.4 instead of 23.2 KB, with 75.7 instead of 69.3 points of SSIMULACRA 2. [These are 40 photos with 640 pixels](astro.md#why).
- **Results stay for four hours** if the file doesn't say anything else, as with `minimumCacheTTL` of Next.js. With [`store: true`](serve.md#keep-what-is-made), nobody waits again after that. Files that you import stay for a year.
- A picture that Kotsubu can't convert comes as it is. SVG files stay SVG files.

`withImages(site, options)` takes `quality`, `effort`, `colors`, `cpuMs` and `format` of [`convert`](api.md#options), [`patience`](serve.md#if-nobody-should-wait-long), [`store`](serve.md#keep-what-is-made), and `objects`, `each` and `animations` of [`cloudflare()`](serve.md#cloudflare-workers). Without the Durable Object,
your Worker converts the pictures. It has 10 ms of CPU time on the free plan, and most pictures need more. The log says so once.

**The Worker gets larger,** with OpenNext from 3.6 to 6.1 MB for a small website, or from 0.8 to 1.7 MB after gzip. Cloudflare allows 64 MiB before gzip.

## A route of your own

This uses only what Next.js has for everybody: a route, and [a loader](https://nextjs.org/docs/app/api-reference/config/next-config-js/images#loader-configuration).

```js
// app/picture/route.js
import { convert } from "kotsubu";
import { memory, serve } from "kotsubu/serve";

// Without this, upwind can't load Kotsubu.
export const runtime = "edge";

const images = serve({ convert, cache: globalThis.caches?.default ?? memory() });
// deviceSizes and imageSizes of Next.js
const widths = [32, 48, 64, 96, 128, 256, 384, 640, 750, 828, 1080, 1200, 1920, 2048, 3840];

export function GET(request) {
    const { origin, searchParams } = new URL(request.url), url = searchParams.get("url") ?? "";
    // Only files of this website
    if (!/^\/(?![/\\])/.test(url)) return new Response(null, { status: 400 });
    return images(request, { source: origin + url, widths, cacheControl: "public, max-age=14400" });
}
```

```js
// image-loader.js
export default ({ src, width }) => `/picture?url=${encodeURIComponent(src)}&w=${width}`;
```

```js
// next.config.mjs
export default { images: { loader: "custom", loaderFile: "./image-loader.js" } };
```

- **On your own server, write its address in place of `origin`,** such as `"https://example.com"`. It can come from the header `Host` there, and visitors can write anything into that.
- **The route does the work itself,** so this needs more than the 10 ms of Cloudflare's free plan. [upwind](https://upwind.surf) needs the paid one anyway.
- We have tried it with upwind 0.11.0 in `workerd`, and with `next start` of Next.js 16.5.3. With `images.path` in place of the loader, upwind answers itself, and sends the picture as it is.
- On a server with Node.js, Next.js uses sharp, which is fine for most websites.
