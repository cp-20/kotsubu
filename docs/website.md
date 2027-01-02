# Smaller pictures for a whole website

[Quick start](../README.md) · [Serve pictures](serve.md) · [Astro](astro.md) · [Next.js](next.md) · [API](api.md)

`images.fetch(request)` without `origin` and `source` stands in front of a website and makes its pictures smaller. They stay at their addresses, so no page has to change: `/photo.jpg` is still `/photo.jpg`, but browsers that show AVIF or WebP get such a file there.
It doesn't matter what has made the website.

We tried it on Cloudflare on 2027-01-02, with a page of public pictures that have the same number of pixels before and after:

| | As they are | With Kotsubu |
| --- | ---: | ---: |
| 30 photos, on average | 338 KB | 73 KB |
| 12 screenshots, on average | 222 KB | 11 KB |
| The whole page | 12.8 MB | 2.3 MB |

That was with the static files of a Worker. On the same day, we also tried the way with a route, which comes next, at a real domain on the free plan: in front of another Worker, and in front of files of R2 that were in the cache of Cloudflare already. All pictures got the same small files there, and everything else stayed as it was.

Your website saves less if its files are small already. If you can write the addresses yourself, [`widths`](serve.md#options) also give phones fewer pixels, which this can't do.

## A website behind Cloudflare

This is for every website whose domain is on Cloudflare, also on the free plan. This is the whole Worker. `Images` is the class of the objects that [make the pictures](cloudflare.md):

```js
import { Kotsubu } from "kotsubu";
import { cloudflare } from "kotsubu/cloudflare";
export { Images } from "kotsubu/cloudflare";

const images = new Kotsubu(cloudflare());

export default { fetch: request => images.fetch(request) };
```

```json
{
    "name": "my-pictures",
    "main": "index.js",
    "compatibility_date": "2026-12-01",
    "routes": [{ "pattern": "example.com/images/*", "zone_name": "example.com" }],
    "migrations": [{ "tag": "v1", "new_sqlite_classes": ["Images"] }]
}
```

- **Only take the folder of your pictures as the route,** such as `example.com/wp-content/uploads/*` for WordPress. Each request there is one of the 100,000 that the free plan has in a day. Everything else doesn't come to the Worker.
- **Set the route to "Fail open", and do it again after each upload:** Wrangler turns it off every time (version 4.177). With it, visitors get the pictures as they are after these 100,000, and not an error. [How Cloudflare counts](https://developers.cloudflare.com/workers/platform/limits/#daily-requests)
- For about ten seconds after the first upload, some visitors still get the pictures as they are.
- To stop, delete the route. Nothing of your website has changed, and when we tried it, the originals were back within a second.

## Static files of a Worker

The Worker is the same. It takes the files from the binding `ASSETS`, and has to run before them for your pictures:

```json
{
    "assets": { "directory": "public", "binding": "ASSETS", "run_worker_first": ["/images/*"] }
}
```

**Without the Worker, requests for static files are free and have no limit. With it, those for pictures count.** After 100,000 in a day, [visitors get an error for them on the free plan](https://developers.cloudflare.com/workers/static-assets/billing-and-limitations/), and not the original.
So for a website that you build yourself, smaller files while you build are better, as [Astro](astro.md) does it.

## A website in a Worker

Your own code knows which addresses are pictures. Give these to Kotsubu, with your website as the source. The address and everything else stay as they are:

```js
export default {
    fetch(request, env, context) {
        if (new URL(request.url).pathname.startsWith("/images/")) return images.fetch(request, { source: () => site.fetch(request, env, context) });
        return site.fetch(request, env, context);
    },
};
```

Your website must not answer with a part of a picture there, which is an error, so leave out the header `Range` if it knows that. That's the way for [a source that is a function](serve.md#a-function-for-the-original), so it's a little different from the rest of this page: a changed picture is only new when the time in `Cache-Control` is over, and every browser gets a converted one.

## Node.js, Bun and Deno

`node()` doesn't know where your website is. So say it with `site`, which is a function from a `Request` to a `Response` as your website gives it without this, for example the one of Hono:

```js
import { Kotsubu } from "kotsubu";
import { node } from "kotsubu/node";

const images = new Kotsubu({ ...node(), site: app.fetch });
Bun.serve({ fetch: request => images.fetch(request) });
```

`Deno.serve()` takes this function, too. For Node.js, there is [`listen`](serve.md#nodejs-bun-and-deno), which only passes on requests without a body. So only give it the addresses of your pictures. Results stay in memory, or also [in a folder](serve.md#in-a-folder) with `node({ keep: "./pictures" })`.

## What visitors notice

- **The first one in a data center waits for the conversion.** We asked for the page above eight times from Tokyo, as a browser does, at a domain with a route. With all 42 pictures at once, each one took 0.38 s in the median, and the page 0.5 to 0.8 s. With six at once, it was 0.12 s, and the page 0.8 to 2.4 s. It saves 10.5 MB, which take 1.7 s with 50 Mbit/s. So phones gain something at once, and somebody
  with a fast connection doesn't.
- **Everybody else waits for 4 ms more per picture than without it,** before the smaller file comes: 12 to 13 ms instead of 8 to 9. With a route, it was about 10 ms more.
- **If a picture takes too long, its original comes,** and the smaller one is ready for the next visitor. It waits about as long as the original takes at 10 Mbit/s: at least 1 s, and at most 8 s.
- **The pictures look a little different,** because each one is compressed again. Screenshots and drawings can lose some of their colors. [`quality` and `effort`](api.md#options) are as for `convert`.
- **No picture has more than 2048 pixels in one direction.** `width` and `height` change that.
- **Whoever saves `photo.jpg` has an AVIF file with that name.** Some old programs can't open it.

## What stays as it is

- Everything that isn't a JPEG, PNG, GIF, BMP or TIFF file, by its name and by its `Content-Type`. So pages, scripts, SVG, WebP and AVIF files are never touched.
- Everything for programs that don't say in `Accept` that they show AVIF or WebP, such as `curl`.
- Pictures that wouldn't get smaller.
- Requests for a part of a file (`Range`), and all others than `GET` and `HEAD`.
- Pictures with `private`, `no-store` or `no-transform` in `Cache-Control`, with `Set-Cookie`, or with `Vary: Cookie`.
- Pictures that can't be converted. The header `X-Kotsubu-Error` and the log say why.

## Nobody sees what only others may see

Kotsubu asks your website for each request, without cookies, without a password, and without anything from a cache of its own. Only if your website shows the picture to everybody does it give a smaller one. So:

- **A picture behind a login is never converted, and never stays in the cache.** Whoever may see it gets it as it is. Your website gets two requests for it.
- **A changed or deleted picture is changed or deleted at once,** if your website sends `ETag` or `Last-Modified`, as almost all do for files. Without both, a smaller file stays for the time in `Cache-Control`, or for two hours.
  Behind a route, the cache of Cloudflare can still have the old original. Then the smaller file stays the old one for as long.
- **If your website shows another picture to visitors with a cookie, it has to say `Vary: Cookie`.** Otherwise they get the one for everybody.
- `Cache-Control`, and headers such as those for CORS, stay as your website sends them.

## What it costs

On Cloudflare, the Worker needed 0.3 ms of CPU time for a picture that was in the cache, and 1.4 ms for a new one, on average. The most of 376 requests was 5 ms, and the free plan allows 10. With a route, it was 0.6 ms and 3.1 ms. Of 1,344 new pictures there, 3 needed more than 10 ms, and 11 at most. Cloudflare stopped none of them. New pictures are made in a Durable Object, which has 30 s. Each one needs up to two calls of it,
and the free plan has 100,000 of these in a day, too.

**`cloudflare({ keep: true })` [keeps the results](serve.md#keep-what-is-made) when the cache has forgotten them.** We tried that with the same page on the same day. The first visitor after that waited for 30 ms per picture in the median and not 84, and after 12 minutes without anybody, for 32 and not 88. The Worker needed 7 ms of CPU
time at most. Each picture writes two rows once. If your website sends neither `ETag` nor `Last-Modified`, this is no gain, and after the time of a picture is over, one visitor can still get the old one.
