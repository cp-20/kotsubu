# Kotsubu 小粒

[日本語](https://github.com/cp-20/kotsubu/blob/main/README.ja.md) · [API](https://github.com/cp-20/kotsubu/blob/main/docs/api.md) · [Benchmarks](https://cp-20.github.io/kotsubu/) · [Build from source](https://github.com/cp-20/kotsubu/blob/main/CONTRIBUTING.md)

Make thumbnails and convert images to WebP in Cloudflare Workers
and Node.js. Animated GIFs stay animated. Kotsubu runs the codecs locally
in WebAssembly. The npm package
includes the compiled modules and has no runtime npm dependencies.

```sh
npm install kotsubu
```

For an offline install, download the compiled `.tgz` from
[GitHub Releases](https://github.com/cp-20/kotsubu/releases/latest)
and pass the local file to `npm install`.

```js
import { readFile, writeFile } from "node:fs/promises";
import { convert } from "kotsubu/lite";

const image = await convert(await readFile("input.gif"), {
  width: 128,
  height: 128,
  quality: 90,
});
await writeFile("thumbnail.webp", image.data);
console.log(image.width, image.height, image.frames);
```

This fits the image inside 128 × 128 without cropping or enlarging the
raster. An animated GIF stays animated. The default is WebP at quality 90.
Use `quality: 100` for lossless WebP encoding of the **resized pixels**.
Resizing still discards detail.

Both `kotsubu/lite` and `kotsubu` export the same functions. The full entry
adds formats such as SVG and AVIF. Both accept a `Uint8Array`, `ArrayBuffer`,
Node.js `Buffer` or a readable stream of byte chunks, up to **8 MiB**.

## Choose the result you need

| Function | Use it when | Result |
| --- | --- | --- |
| `convert(input, options)` | You need a specific format and bounds. | Encoded bytes or an error, even if the output would be larger. |
| `optimize(input, options)` | You want to minimize transferred bytes. | The smallest accepted candidate. The original wins ties. |
| `metadata(input, bounds)` | You need source and fitted dimensions. | Dimensions and frame count. Some formats require a full conversion. |

```js
import { readFile } from "node:fs/promises";
import { optimize } from "kotsubu";

const bytes = await readFile("input.png");
const result = await optimize(bytes, { width: 256, quality: 95 });
console.log(result.action, result.contentType, result.data.byteLength);
```

If you already need `convert`, read `width`, `height` and `frames` from its
result. Calling `metadata` first can do the same work twice.

`optimize` can return the original file or a compact SVG. Those results may
**exceed the requested dimensions** and keep embedded metadata. Check `result.action`
and use `result.contentType` when serving bytes. For untrusted uploads, prefer
`convert` to a raster format. Do not treat this library as an SVG sanitizer.

## Cloudflare Workers

With Wrangler, import the same package in a module Worker. The `workerd`
export imports precompiled Wasm directly. No Node.js compatibility flag,
network fetch for codecs or external image service is required.

```ts
import { convert, warmUp } from "kotsubu/lite";

// Compile the codecs before the first request has to wait for them.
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

The [complete Worker example](https://github.com/cp-20/kotsubu/tree/main/examples/worker)
also maps decoder errors to HTTP responses. Streams still need bounded
buffering, and encoding runs on the request thread. Large images and long
animations can exceed a [10 ms CPU budget](https://developers.cloudflare.com/workers/platform/limits/#cpu-time).
Measure your traffic before relying on a per-request limit.

## Choose an entry point

| Import | Reads | Writes |
| --- | --- | --- |
| `kotsubu/lite` | JPEG, PNG, APNG, GIF, WebP, TIFF, BMP | WebP, JPEG, PNG |
| `kotsubu` | Everything in lite plus SVG, AVIF and HEIC | Everything in lite plus AVIF and vector-only SVG optimization |

Both entries support animated GIF, PNG and WebP input. Format support has
limits. For example, a multi-frame image cannot be converted to a still JPEG.
The full build includes the extra modules in a Worker even if a request never
uses them. The example Worker bundles about **1.91 MiB** with `kotsubu/lite`
and **6.88 MiB** with `kotsubu` (uncompressed, minified). Check your app with
`wrangler deploy --dry-run` and compare [Worker size limits](https://developers.cloudflare.com/workers/platform/limits/#worker-size).

Use ESM with Node.js 22.19+ or a module Worker bundled by Wrangler.
See the [API reference](https://github.com/cp-20/kotsubu/blob/main/docs/api.md)
for error codes, format details, stream behavior and resource limits.

Every valid file up to the [documented sizes](https://github.com/cp-20/kotsubu/blob/main/docs/api.md#resource-bounds)
converts, such as a JPEG photo with 50 million pixels. Computer-checked proofs
show that the memory is enough, and that the SIMD code computes what the
formats prescribe. [Read what is proven and what is tested](https://github.com/cp-20/kotsubu/blob/main/docs/correctness.md).

## Performance on 48 images

[![Output size and median CPU for Kotsubu and wasm-image-optimization at Q90, Q95 and Q100](https://raw.githubusercontent.com/cp-20/kotsubu/main/docs/comparison.svg)](https://cp-20.github.io/kotsubu/)

At Q90, Kotsubu used 15.4% of the source bytes, versus 19.7% for
wasm-image-optimization 2.0.15. A conversion took 2.8 ms of CPU on average,
versus 42.0 ms. All 384 requests finished within 10 ms of CPU, versus 100.
Kotsubu used less Wasm linear memory. Both processes peaked at about the same
RSS. These results are from the full entry point on one logical CPU.

[Explore the benchmark](https://cp-20.github.io/kotsubu/) or
[reproduce it locally](https://github.com/cp-20/kotsubu/blob/main/bench/README.md).
Compare output size, CPU time, throughput, memory and image fidelity at
Q90, Q95 and Q100. The suite uses public photographs and generated graphics
and animations. It runs in local workerd. Cloudflare production CPU billing
can differ. Two runs of the Q90 conversions on Workers Free in December 2026
took 2.5 ms of CPU on average, and 98% of the requests stayed within 10 ms.

## License

New code is [MIT](https://github.com/cp-20/kotsubu/blob/main/LICENSE).
Bundled codecs, fonts and adapted code retain their own licenses. See
[third-party components](https://github.com/cp-20/kotsubu/blob/main/docs/third-party.md)
and `dist/THIRD_PARTY.txt` in the package. Sources and relinking instructions
for the separate LGPL HEIC module ship in `dist/relink/`.

This software is based in part on the work of the Independent JPEG Group.
