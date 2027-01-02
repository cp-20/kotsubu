# Kotsubu 小粒

[日本語](https://github.com/cp-20/kotsubu/blob/main/README.ja.md) · [API](https://github.com/cp-20/kotsubu/blob/main/docs/api.md) · [Benchmarks](https://cp-20.github.io/kotsubu/) · [Build from source](https://github.com/cp-20/kotsubu/blob/main/CONTRIBUTING.md)

**Turn large pictures into small files with your own Worker, also on the free plan of Cloudflare.** Each browser gets the smallest file
that it can show, such as AVIF for photos, and animated GIFs stay animated. JPEG photos can have 200 megapixels, and
[PNG, WebP, TIFF and AVIF files 50 megapixels](https://github.com/cp-20/kotsubu/blob/main/docs/api.md#resource-bounds). Kotsubu runs its codecs in
WebAssembly, in Cloudflare Workers, Node.js, Bun, Deno and web pages. It needs no image service, and has no other npm packages.

```sh
npm install kotsubu
```

### In a Cloudflare Worker

```js
import { Kotsubu } from "kotsubu";
import { cloudflare } from "kotsubu/cloudflare";
export { Images } from "kotsubu/cloudflare";

const images = new Kotsubu(cloudflare());

export default {
  fetch: request => images.fetch(request, { origin: "https://example.com", widths: [400, 800, 1600] }),
};
```

Now `/photo.jpg?w=800` is `https://example.com/photo.jpg` with a width of 800 pixels, as AVIF or WebP if the browser shows that. `Images` makes the
pictures, and has enough time for them on the free plan, too. So name it in `wrangler.json`:

```json
{
  "name": "images",
  "main": "index.js",
  "compatibility_date": "2026-12-01",
  "migrations": [{ "tag": "v1", "new_sqlite_classes": ["Images"] }]
}
```

With a domain of your own, the results stay in Cloudflare's cache. A file that can't be converted comes back as it is. Most JPEG photos can have 256 MiB, and all other files 32 MiB.
[All options](https://github.com/cp-20/kotsubu/blob/main/docs/serve.md) · [More about Cloudflare](https://github.com/cp-20/kotsubu/blob/main/docs/cloudflare.md) · [What we measured on the free plan](https://github.com/cp-20/kotsubu/blob/main/docs/limits.md#large-pictures-on-the-free-plan)

### In Node.js, Bun and Deno

```js
import { Kotsubu } from "kotsubu";
import { listen, node } from "kotsubu/node";

const images = new Kotsubu(node());

listen(3000, request => images.fetch(request, { origin: "https://example.com", widths: [400, 800, 1600] }));
```

Threads do the work, so other requests go on. [More about Node.js, and how to keep results in a folder](https://github.com/cp-20/kotsubu/blob/main/docs/serve.md#nodejs-bun-and-deno)

### In your own app

```js
app.get("/avatars/:id", c => images.fetch(c.req.raw, {
  source: () => c.env.BUCKET.get(c.req.param("id")),
  width: 96, height: 96, fit: "cover",
}));
```

This `app` is one of Hono. Everything that has a `Request` and takes a `Response` works like this. If only some may see a picture, [check that first](https://github.com/cp-20/kotsubu/blob/main/docs/serve.md#pictures-for-some-only).

### In front of a website

```js
export default { fetch: request => images.fetch(request) };
```

The pictures of your website get smaller at the same addresses, so no page has to change. [How to put it there, and what visitors notice](https://github.com/cp-20/kotsubu/blob/main/docs/website.md)

### One picture

```js
const { data, contentType } = await images.convert(photo, { width: 800 });
```

The provider does this, too: an object on Cloudflare, or a thread in Node.js. Without a provider, [`convert` does it right here](#convert-one-file).

### In Astro and Next.js

One line gives the files of `<Image>` and `<Picture>` in Astro to Kotsubu, while the website is built and on demand: `integrations: [kotsubu()]`.
[Astro](https://github.com/cp-20/kotsubu/blob/main/docs/astro.md)

`next/image` needs two lines with vinext, and a small file with OpenNext. Other servers need a route of a few lines.
[Next.js](https://github.com/cp-20/kotsubu/blob/main/docs/next.md)

### Cards for social networks

With [Satori](https://github.com/vercel/satori), a title and a layout become a PNG file of 1200 × 630 pixels: [the whole Worker, and the same in Node.js](https://github.com/cp-20/kotsubu/blob/main/docs/cards.md).

### In a web page

```js
import { convert } from "kotsubu/browser";

const { data, contentType } = await convert(input.files[0], { width: 2000, format: "jpeg" });
```

This makes a photo smaller before somebody uploads it. Threads do the work, so the page doesn't stop. It works with Vite and webpack, and without a bundler.
[How to set it up](https://github.com/cp-20/kotsubu/blob/main/docs/api.md#in-web-pages)

### Convert one file

```js
import { readFile, writeFile } from "node:fs/promises";
import { convert } from "kotsubu/lite";

const image = await convert(await readFile("input.gif"), {
  width: 128,
  height: 128,
});
await writeFile("thumbnail.webp", image.data);
console.log(image.width, image.height, image.frames);
```

This fits the image inside 128 × 128 without cutting anything off or enlarging the
raster. An animated GIF stays animated. The default is WebP with the quality that this picture needs to
look good, and no more bytes than that takes. To keep small details, too, set `quality: 90`: then a WebP file is about 1.7 times as large.
Below 100, a WebP file can lose some of them, and an animation can leave out small
changes. Use `lossless: true` for lossless WebP encoding of the **resized pixels**.
Resizing still discards detail.

For the web, let Kotsubu pick the smallest format that the browser shows, such as AVIF for photos:
`convert(input, { width: 800, accept: request.headers.get("Accept") })`.
[What it picks, and what a cache needs](https://github.com/cp-20/kotsubu/blob/main/docs/api.md#the-smallest-format)

Phones and most laptops have two or three pixels for each CSS pixel. For them, add `dpr`: `{ width: 400, dpr: 2 }` gives up to 800 pixels, and only what one sees at a
width of 400. Photos then take about half the bytes. [When to use it](https://github.com/cp-20/kotsubu/blob/main/docs/api.md#dense-screens)

For a banner, or for tiles of one shape, cut off what is too much: `{ width: 1200, height: 400, fit: "cover", position: { y: 0.3 } }`. People's heads are rarely in the
middle, so `y: 0.3` keeps a bit more of the upper part. [How to choose the place](https://github.com/cp-20/kotsubu/blob/main/docs/api.md#cut-to-a-shape)

To show something before a picture is there, put a tiny blurred one into the HTML: `await placeholder(input, { width: 800 })` gives a `data:` URL with at most 260
characters, the size and the average color. [How to use it](https://github.com/cp-20/kotsubu/blob/main/docs/api.md#placeholderinput-options)

`kotsubu/lite` and `kotsubu` export the same functions. The full entry
adds AVIF, and [with `kotsubu/custom`](#choose-an-entry-point), you choose the formats. In Node.js, those of `new Kotsubu(node())` work in [threads](https://github.com/cp-20/kotsubu/blob/main/docs/api.md#threads). All accept a `Uint8Array`, `ArrayBuffer`,
Node.js `Buffer`, `Blob` or a readable stream of byte chunks, up to **32 MiB**, or 1 MiB
for SVG files. `convert` takes [most JPEG photos up to 256 MiB](https://github.com/cp-20/kotsubu/blob/main/docs/api.md#resource-bounds). [Up to 8 MiB, there is always enough memory](https://github.com/cp-20/kotsubu/blob/main/docs/api.md#resource-bounds).

To install Kotsubu without a network later, download the compiled `.tgz` from
[GitHub Releases](https://github.com/cp-20/kotsubu/releases/latest)
and pass the local file to `npm install`.

For Go, there is [a package that makes the same files](https://github.com/cp-20/kotsubu/blob/main/go/README.md),
without cgo: `go get github.com/cp-20/kotsubu/go`.

## Choose the result you need

| Function | Use it when | Result |
| --- | --- | --- |
| `convert(input, options)` | You need a specific format and bounds. | A new file in this format, even if it is larger than the source, or an error. |
| `optimize(input, options)` | You want to minimize transferred bytes. | The smallest of the original, a new encoding, a JPEG source with the same pixels in fewer bytes and, for SVG, a compact vector. The original wins ties. An SVG with scripts never comes back as it is. |
| `metadata(input, bounds)` | You need source and fitted dimensions. | Dimensions and frame count. This takes as long as a conversion to a tiny picture. |
| `placeholder(input, options)` | You want to show something before the picture is there. | A tiny blurred picture for the HTML, the dimensions and the average color. |

```js
import { readFile } from "node:fs/promises";
import { optimize } from "kotsubu";

const bytes = await readFile("input.png");
const result = await optimize(bytes, { width: 256 });
console.log(result.action, result.contentType, result.data.byteLength);
```

If you already need `convert`, read `width` and `height` from its
result. Calling `metadata` first can do the same work twice. An animation can have fewer `frames`
in the result than in the source, because those in which nothing changes are joined.

`optimize` can return the original file or a compact SVG. Those results may
**exceed the requested dimensions** and keep embedded metadata. Check `result.action`
and use `result.contentType` when serving bytes. For untrusted uploads, prefer
`convert` to a raster format. Do not treat this library as an SVG sanitizer.

## Smaller files, or less time

| If | Set |
| --- | --- |
| small details are missing | `quality: 90`. WebP files get about 1.7 times as large |
| a file is too large | `effort: "small"`, which saves 1 to 3 % for the same look and takes longer. Photos as AVIF get 10 % smaller, in up to 25 times the time. Or a low `quality`, such as 50 |
| you have more than the 10 ms of a free Worker | `effort: "balanced"`. More pictures become AVIF files with `accept`, and `optimize` gets more JPEG files smaller |
| a list only needs a still picture of each animation | `frame: 0`. This is much faster, and most fit into the 10 ms of a free Worker |
| a conversion takes too long | a smaller `width` or `height` |
| you need the exact pixels | `lossless: true`, for WebP. Photos get about 10 times as large |

[What each option does, and what it costs](https://github.com/cp-20/kotsubu/blob/main/docs/api.md#which-option-to-change)

## Call `convert` in a Worker

For files that somebody sends, or if you want to do everything yourself, import the same package in a module Worker. The `workerd`
export imports precompiled Wasm directly, and needs no Node.js compatibility flag.

```ts
import { convert, warmUp } from "kotsubu/lite";

// Convert some small pictures first, so that common code is already compiled.
await warmUp();

export default {
  async fetch(request: Request) {
    if (request.method !== "POST" || !request.body)
      return new Response("POST image bytes", { status: 400 });
    const out = await convert(request.body, { width: 128, height: 128 });
    return new Response(out.data, {
      headers: { "Content-Type": out.contentType },
    });
  },
};
```

With `accept` or `format: "avif"`, call `warmUp({ format: "avif" })` from an entry that writes AVIF. The start takes about 6 ms more
then, and the first AVIF file is ready sooner.

The [complete Worker example](https://github.com/cp-20/kotsubu/tree/main/examples/worker)
also maps decoder errors to HTTP responses. You can pass `request.body` as it is, so
there is no need for `arrayBuffer()`. The conversion starts when the whole file is
there, and runs on the request thread. Large images and long animations can exceed the
[10 ms of CPU time](https://developers.cloudflare.com/workers/platform/limits/#cpu-time) of the free plan. For those, use
[`new Kotsubu(cloudflare())`](#in-a-cloudflare-worker), which also has `convert`.

## Choose an entry point

**Most people can take `kotsubu`.** Cloudflare allows 64 MiB before gzip, on all plans. But a Worker contains everything that it imports, even if no request ever uses it. So there are two smaller entries:

| Import | Reads | Writes | Worker, after gzip |
| --- | --- | --- | ---: |
| `kotsubu/lite` | JPEG, PNG, GIF, WebP, TIFF, SVG | WebP, JPEG, PNG. `optimize` can also make an SVG file smaller | 596 KB |
| `kotsubu` | Everything in lite plus AVIF | Everything in lite plus AVIF | 905 KB |
| `kotsubu/custom` | The formats that you choose | The formats that you choose | 313 KB for JPEG and PNG to WebP |

All of them make the same files, and also read BMP. None reads HEIC: [what to do with photos of iPhones](https://github.com/cp-20/kotsubu/blob/main/docs/api.md#heic-photos). GIF, PNG and WebP input can be animated. Format
support has limits. For example, a multi-frame image cannot be converted to a still JPEG.

With `kotsubu/custom`, you put the formats together yourself:

```js
import { Kotsubu } from "kotsubu/custom";
import jpeg from "kotsubu/read/jpeg";
import png from "kotsubu/read/png";
import webp from "kotsubu/write/webp";

const images = new Kotsubu({ formats: [jpeg, png, webp] });
const small = await images.convert(photo);
```

All entries have the class `Kotsubu` with their formats, and `Images` of `kotsubu/cloudflare` uses the same ones. So only this one word changes: `import { Kotsubu } from "kotsubu/lite";`.

[All parts and their sizes](https://github.com/cp-20/kotsubu/blob/main/docs/api.md#choose-the-formats)
are in the API reference. Check your app with `wrangler deploy --dry-run` and compare
[Worker size limits](https://developers.cloudflare.com/workers/platform/limits/#worker-size): 64 MiB before gzip, on all plans.

Use ESM with Node.js 22.19+ or a module Worker bundled by Wrangler.
See the [API reference](https://github.com/cp-20/kotsubu/blob/main/docs/api.md)
for error codes, format details, stream behavior and resource limits.

## Unusual and damaged files

Images from strangers can be rare, very large or broken. Kotsubu is made for that:

- Every valid file within the [guaranteed limits](https://github.com/cp-20/kotsubu/blob/main/docs/api.md#resource-bounds)
  of the conversion should convert, for example a JPEG photo with 50 million pixels to a
  thumbnail. If one doesn't, please [tell us](https://github.com/cp-20/kotsubu/issues).
- A damaged file gives an error, or a picture that can look wrong. Our C code should
  still not read or write outside of its memory.

We test this with millions of random and damaged files. Computers have also checked proofs
of most of the C code for the second point, for the memory that a conversion needs, and for
many steps of our readers. All these proofs passed for version 0.6.0, and [many functions have
changed since then](https://github.com/cp-20/kotsubu/blob/main/docs/correctness.md#which-code-the-proofs-are-about).
No proof covers a whole conversion, and there is none for our code for AVIF.
[Read what is proven, and what is only
tested](https://github.com/cp-20/kotsubu/blob/main/docs/correctness.md).

## Performance

[![Kotsubu next to wasm-image-optimization: speed, memory and file size](https://raw.githubusercontent.com/cp-20/kotsubu/main/docs/comparison.svg)](https://cp-20.github.io/kotsubu/)

It depends on the format of the picture:

| | All pictures | JPEG | PNG | WebP | AVIF | GIF | SVG |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Speed | **9.7×** | 13× | 7.9× | 7.0× | 6.8× | 114× | 9.3× |
| Memory | **−76%** | −80% | −76% | −76% | −60% | −92% | −76% |
| File size at the same look | **−18%** | −14% | −21% | −19% | – | −16% | −44% |

This is Kotsubu 0.17.0 next to wasm-image-optimization 2.0.15, with 1,649 public pictures, each
as a WebP of at most 360 × 360 pixels. Nobody chose a quality for Kotsubu, and the sizes are those
of files with the same points of SSIMULACRA2, so that both look equally good. With at most
1000 × 1000 pixels, the usual picture takes 12 ms instead of 320 ms.

AVIF photos, photos with many megapixels and long animations need more than the free 10 ms. By our
estimate, 66% of the pictures take less than the 10 ms of CPU time that Workers Free has for a
request, and 7% with wasm-image-optimization. With `accept`, which also gives AVIF files, 54% do.
A still picture then usually takes 26% fewer bytes than a WebP file of wasm-image-optimization
that looks as good. An AVIF file of that one takes 394 ms.
[Read what fits](https://github.com/cp-20/kotsubu/blob/main/docs/limits.md). With [`cloudflare()`](#in-a-cloudflare-worker), none of them has to: it
converts them in a Durable Object, which has more time on the free plan, too.

[On a server, 5.5 times as fast as sharp and FFmpeg](https://cp-20.github.io/kotsubu/compare.html).
This page also has other runtimes, and says where the others are better.

[The benchmark](https://cp-20.github.io/kotsubu/numbers.html) has the numbers of every picture, and
you can [run it yourself](https://github.com/cp-20/kotsubu/blob/main/bench/README.md).

## License

New code is [MIT](https://github.com/cp-20/kotsubu/blob/main/LICENSE).
Bundled codecs, fonts and adapted code retain their own licenses. See
[third-party components](https://github.com/cp-20/kotsubu/blob/main/docs/third-party.md)
and `dist/THIRD_PARTY.txt` in the package.
