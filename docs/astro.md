# Pictures in Astro

[Quick start](../README.md) · [Next.js](next.md) · [Serve pictures](serve.md) · [Whole websites](website.md) · [API](api.md)

With `kotsubu/astro`, `<Image>` and `<Picture>` of [Astro](https://astro.build) get their files from Kotsubu. Your pages stay as they are.

```sh
npm install kotsubu
```

```js
// astro.config.mjs
import kotsubu from "kotsubu/astro";

export default defineConfig({
    integrations: [kotsubu()],
    adapter: cloudflare(), // or node(), or none
});
```

That's all for pages that are built before somebody asks for them. It works with Astro 7.4 or newer, `@astrojs/cloudflare` 14.4 or newer, and `@astrojs/node`. We test the
oldest ones, 7.5.8, and once a week whatever is new. With other adapters, it's used while the website is built. Nobody has tried it on their servers.

## Why

- **No limit for the number of pictures.** By default, `@astrojs/cloudflare` uses Cloudflare Images. That is [free for 5,000 new pictures or sizes in a month](https://developers.cloudflare.com/images/pricing/), and
  after that, new ones are an error on the free plan. If you stay below that, this is no reason to change.
- **`position` works.** Cloudflare's adapter 15.0.1 doesn't pass it on. sharp only knows the names of sides, and an error ends the build for `position="50% 30%"`.
- **Websites build sooner.** These are the files of `<Image>` and `<Picture>` without `quality`:

| 40 public photos, 640 pixels | Bytes on average | SSIMULACRA 2: average | Lowest | Time of a CPU, median |
| --- | ---: | ---: | ---: | ---: |
| WebP, sharp | 45.3 KB | 76.1 | 70 | 51 ms |
| WebP, Kotsubu | 38.3 KB | 75.6 | 73 | 8 ms |
| AVIF, sharp | 23.2 KB | 69.3 | 56 | 1,313 ms |
| AVIF, Kotsubu | 31.4 KB | 75.7 | 74 | 234 ms |

**AVIF files are larger than those of sharp without `quality`, because they look better.** sharp uses 50 for every picture, and Kotsubu as much as each picture needs. At the same points, its
AVIF files are about 3 % smaller, and WebP files 14 %. That is for the 33 and 35 of these photos where we had files of sharp with fewer and with more points. Measured with sharp 0.35.5 on an EPYC 9V74.

## Pages on demand

Pages with `prerender = false` ask for their pictures at `/_image` when somebody opens them. `kotsubu/astro` answers there as [`kotsubu/serve`](serve.md) does: the first visitor
gets a file soon, a smaller one [takes its place when nobody waits](serve.md#smaller-files-when-nobody-waits), and the results stay in a cache. [With visitors from many cities](serve.md#visitors-from-many-cities), data centers of Cloudflare can share them.

**On Cloudflare, add a Durable Object.** Without one, your Worker converts the pictures. It has 10 ms of CPU time on the free plan, and most pictures need more, so visitors would get an error.
Kotsubu warns about that when you build the website. An object has 30 s, also on the free plan. This is the whole `cloudflare.config.ts` if you have none yet:

```ts
import { defineConfig, exports } from "cf/config";

export default defineConfig({
    worker: {
        name: "my-site",
        compatibilityDate: "2026-12-01",
        entrypoint: "kotsubu/astro/worker",
        exports: { Images: exports.durableObject({ storage: "sqlite" }) },
    },
});
```

`kotsubu/astro/worker` is the Worker of the adapter and the class `Images`. If you have a Worker of your own, add `export { Images } from "kotsubu/cloudflare"` to it. We have tried this once
on Cloudflare, on the free plan, on 2027-01-02 with Astro 7.5.8: the deployment creates the object, and the first visitor got an AVIF file with 640 pixels after 0.6 s. Visitors 13 s later got one with 11 % fewer bytes from the cache.
For these pictures, the Worker took 3 to 7 ms of CPU time.

- **The Worker gets larger,** from 0.5 to 2.9 MB for a small website, or from 0.15 to 1.1 MB after gzip. Cloudflare allows 64 MiB before gzip.
- **Your middleware still decides who may see a picture,** also if it's in the cache. Astro runs it before every picture.
- Visitors can write any size into the address `/_image`, as with every other service for Astro.
- On a server with `@astrojs/node`, threads make the pictures, so other requests go on. The results stay in memory, up to 64 MiB.

## Options

`kotsubu({ quality, effort, colors, patience, store })`: the first three are [the options of `convert`](api.md#options) for all pictures that don't say something else. Without them, each picture gets the quality that it
needs. While the website is built, `effort` is `"small"`. With [`patience`](serve.md#if-nobody-should-wait-long), visitors of pages on demand get the original if the smaller
file takes longer than that. `"auto"` isn't for pictures with a `fit` or a `position`. [`store`](serve.md#keep-what-is-made) keeps the files of pages on demand, so that nobody has to make them again.

| What Astro says | What Kotsubu does |
| --- | --- |
| `width`, `height`, `widths`, `densities`, `layout` | The same as sharp. A picture never grows |
| `format`, `formats` | `avif`, `webp`, `png` and `jpeg`. An SVG file stays as it is, and so does a GIF file if `format` is `gif`. In `<Picture>`, that is the last choice for a GIF source |
| `quality` | A number, or `low`, `mid`, `high` and `max` for 25, 50, 80 and 100, as with sharp |
| `fit="cover"`, and no `fit` with both sides | Cuts the picture to this shape |
| `fit="contain"`, `"inside"` and `"scale-down"` | The whole picture, at most this large |
| `position` | Keywords and percentages as in CSS, such as `top` or `50% 30%`, and the directions of sharp, such as `northeast` |

These look different from what you ask for. Kotsubu says so when you build the website, and goes on:

- `fit="fill"` doesn't stretch a picture. It keeps its shape, and the browser stretches it if `width` and `height` are in the page.
- `fit="outside"` works as `"inside"`.
- `background` does nothing. Transparent pictures stay transparent, and have white behind them as JPEG.
- `position="attention"`, `"entropy"` and lengths such as `10px` keep the middle.

A picture that Kotsubu can't convert stays as it is, with a warning.

Astro keeps the pictures of the last build in `node_modules/.astro`. If these options change, or the version of Kotsubu, they are made again.
