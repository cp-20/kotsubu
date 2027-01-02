# Smaller pictures for a whole website

[Quick start](../README.md) · [Serve pictures](serve.md) · [Astro](astro.md) · [Next.js](next.md) · [API](api.md)

`website()` stands in front of a website and makes its pictures smaller. They stay at their addresses, so no page has to change: `/photo.jpg` is still `/photo.jpg`, but browsers that show AVIF or WebP get such a file there.
It doesn't matter what has made the website.

We tried it on Cloudflare on 2027-01-02, with a page of public pictures that have the same number of pixels before and after:

| | As they are | With `website()` |
| --- | ---: | ---: |
| 30 photos, on average | 338 KB | 73 KB |
| 12 screenshots, on average | 222 KB | 11 KB |
| The whole page | 12.8 MB | 2.3 MB |

That was with the static files of a Worker. The way with a route, which comes next, we only tried in workerd, the program in which Cloudflare runs Workers, on a server of our own.

Your website saves less if its files are small already. If you can write the addresses yourself, [`serve()`](serve.md) also gives phones fewer pixels, which this can't do.

## A website behind Cloudflare

This is for every website whose domain is on Cloudflare, also on the free plan. This is the whole Worker. `Images` is the class of the objects that [make the pictures](serve.md#cloudflare-workers):

```js
import { website } from "kotsubu/cloudflare";

export { Images } from "kotsubu/cloudflare";
export default website();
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
- **Set the route to "Fail open".** Then visitors get the pictures as they are after these 100,000, and not an error. [How Cloudflare counts](https://developers.cloudflare.com/workers/platform/limits/#daily-requests)
- To stop, delete the route. Nothing of your website has changed.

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

Give it to `website()`. Its `fetch` still answers everything, and all its other functions stay:

```js
export default website(site, { quality: 80 });
```

## Node.js, Bun and Deno

```js
import { website } from "kotsubu/nodejs";

Bun.serve({ fetch: website(app.fetch) });
```

`app.fetch` is the function from a `Request` to a `Response` that answers as your website does without this, for example the one of Hono. `Deno.serve()` takes the result, too. For `createServer()` of Node.js, there is `listener(website(app.fetch))`, which only
passes on requests without a body. So only give it the addresses of your pictures. Results stay in memory, or also [in a folder](serve.md#in-a-folder) with `store: folder("./pictures")`.

## What visitors notice

- **The first one in a data center waits for the conversion.** Each picture of the page above took about 0.2 s then, with six at once, and the page 0.9 to 2.3 s. It saves 10.5 MB, which take 1.7 s with 50 Mbit/s. So phones gain something at once, and somebody
  with a fast connection doesn't.
- **Everybody else waits for 4 ms more per picture than without it,** before the smaller file comes: 12 to 13 ms instead of 8 to 9.
- **If a picture takes too long, its original comes,** and the smaller one is ready for the next visitor. That is [`patience: "auto"`](serve.md#if-nobody-should-wait-long), and you can give a number.
- **The pictures look a little different,** because each one is compressed again. Screenshots and drawings can lose some of their colors. [`quality`, `effort` and `colors`](api.md#options) are as for `convert`.
- **No picture has more than 2048 pixels in one direction.** `width` and `height` change that.
- **Whoever saves `photo.jpg` has an AVIF file with that name.** Some old programs can't open it.

## What stays as it is

- Everything that isn't a JPEG, PNG, GIF, BMP, TIFF or HEIC file, by its name and by its `Content-Type`. So pages, scripts, SVG, WebP and AVIF files are never touched.
- Everything for programs that don't say in `Accept` that they show AVIF or WebP, such as `curl`.
- Pictures that wouldn't get smaller.
- Requests for a part of a file (`Range`), and all others than `GET` and `HEAD`.
- Pictures with `private`, `no-store` or `no-transform` in `Cache-Control`, with `Set-Cookie`, or with `Vary: Cookie`.
- Pictures that can't be converted. The header `X-Kotsubu-Error` and the log say why.

## Nobody sees what only others may see

`website()` asks your website for each request, without cookies, without a password, and without anything from a cache of its own. Only if your website shows the picture to everybody does it give a smaller one. So:

- **A picture behind a login is never converted, and never stays in the cache.** Whoever may see it gets it as it is. Your website gets two requests for it.
- **A changed or deleted picture is changed or deleted at once,** if your website sends `ETag` or `Last-Modified`, as almost all do for files. Without both, a smaller file stays for the time in `Cache-Control`, or for two hours.
- **If your website shows another picture to visitors with a cookie, it has to say `Vary: Cookie`.** Otherwise they get the one for everybody.
- `Cache-Control`, and headers such as those for CORS, stay as your website sends them.

## What it costs

On Cloudflare, the Worker needed 0.3 ms of CPU time for a picture that was in the cache, and 1.4 ms for a new one, on average. The most of 376 requests was 5 ms, and the free plan allows 10. New pictures are made in a Durable Object, which has 30 s. Each one needs up to two calls of it,
and the free plan has 100,000 of these in a day, too. `objects`, `each` and `animations` are as for [`cloudflare()`](serve.md#cloudflare-workers).

**`website(undefined, { store: true })` [keeps the results](serve.md#keep-what-is-made) when the cache has forgotten them.** We tried that with the same page on the same day. The first visitor after that waited for 30 ms per picture in the median and not 84, and after 12 minutes without anybody, for 32 and not 88. The Worker needed 7 ms of CPU
time at most. Each picture writes two rows once. If your website sends neither `ETag` nor `Last-Modified`, this is no gain, and after the time of a picture is over, one visitor can still get the old one.
