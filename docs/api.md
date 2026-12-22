# Kotsubu API

[Quick start](../README.md) · [Worker example](../examples/worker) · [Performance](../bench/README.md)

Both `kotsubu` and `kotsubu/lite` export `convert`, `optimize`, `metadata`,
`KotsubuError` and `MAX_INPUT_BYTES`. They use the same raster codec.
Each entry manages its own instances, so import just one in a Worker.

## Choose a function

Use `convert` for a thumbnail whose media type and pixel bounds are part
of your application's contract. Use `optimize` when sending the original
is an acceptable way to save bytes.

```js
import { convert, optimize } from "kotsubu";

const thumbnail = await convert(input, { width: 320, height: 180 });
const download = await optimize(input, { width: 320, height: 180 });
```

If a 1600 × 1200 PNG fits the resource limits, the thumbnail is a 240 × 180
WebP. The download can still be the original 1600 × 1200 PNG. An SVG source
can also produce a smaller SVG. Check the returned media type before naming
a file or sending a response.

### Input

An `ImageInput` is a `Uint8Array`, Node.js `Buffer`, `ArrayBuffer` or
unlocked `ReadableStream<Uint8Array>`. Specify the image content directly.
There is no URL fetch or base64 decoding. Convert a `Blob` with `blob.stream()`.
Views respect their byte offsets. Keep the input unchanged until the promise
settles. Shared memory is unsupported.

The input limit is `MAX_INPUT_BYTES` (8,388,608 bytes). An empty image is an
error. Streams are consumed once. A stream that exceeds the limit or emits
an invalid chunk is cancelled and its reader is released. Errors from the
transport propagate to the caller.

### Options

All options are optional. Unknown keys and invalid numbers cause
`INVALID_OPTIONS`. Options are flat objects.

| Field | Accepted values | Default |
| --- | --- | --- |
| `width` | Integer from 1 to 8192. Maximum display width in pixels. | Unbounded within codec limits |
| `height` | Integer from 1 to 8192. Maximum display height in pixels. | Unbounded within codec limits |
| `format` | `"webp"`, `"jpeg"`, `"baseline-jpeg"`, `"png"`, `"avif"` | `"webp"` |
| `quality` | Integer from 1 to 100. Applies to WebP, JPEG and AVIF. | `90` |

Kotsubu fits inside the box, keeps the aspect ratio and rounds the shorter
dimension down to a whole pixel, with a minimum of one pixel. Either bound
can be omitted. Raster images never grow in dimensions. An SVG with only a
`viewBox` and no explicit size can render above its intrinsic size. There
is no crop option.

- `metadata` accepts only `width` and `height`.
- `optimize` also accepts `format: "svg"` for SVG input in the full entry.
  This limits the choice to vector representations.
- The lite entry cannot read SVG, BMP, APNG, AVIF or HEIC or write AVIF.
  Its TypeScript declarations narrow the output choices accordingly.

## convert(input, options?)

Returns a `Promise<EncodedImage>`. Success always means a new encoding in the
requested format. This can increase file size.

| Field | Meaning |
| --- | --- |
| `action` | `"encoded"` |
| `data` | Independent `Uint8Array` with the complete encoded file |
| `format` | Actual format, e.g. `"webp"` or `"jpeg"` |
| `contentType` | Matching MIME type, e.g. `"image/webp"` |
| `width`, `height` | Encoded display dimensions in pixels |
| `frames` | Number of frames, including a single still frame |

All output bytes are independent of the Wasm heap. You can keep them across
subsequent calls.

## optimize(input, options?)

Returns a `Promise<OptimizedImage>`. A successful result never contains more
bytes than the input. Kotsubu compares the original, the specified encoding
and, for SVG sources, a compact vector representation when available.
It does not search all possible encoders or quality levels. The original
wins ties when eligible.

```ts
import { optimize, type ImageInput } from "kotsubu";

async function saveBytes(input: ImageInput) {
  const image = await optimize(input, { quality: 95 });
  if (image.action === "encoded") {
    console.log(image.width, image.height, image.frames);
  }
  return { bytes: image.data, type: image.contentType };
}
```

All variants have `data`, `format`, `contentType` and `action`.
Narrow on `action` before reading dimensions.

| Action | What happened |
| --- | --- |
| `"encoded"` | An encoding beat the original. Dimensions and frame count are available. |
| `"original"` | Kotsubu copied the input, including any embedded metadata. |
| `"svg"` | A compact SVG beat the original. The vector can keep its intrinsic dimensions. |

An unsupported animation output can keep the original. A GIF encoder may
stop early once the remaining frame headers alone make a smaller output
impossible. This means a returned original need not have been fully decoded.
Invalid or unsupported files can still raise errors. SVG with removed
active content cannot win solely because its unfiltered source is shorter.
If no acceptable SVG or raster fits the byte budget, the call fails.

## metadata(input, bounds?)

Returns a `Promise<ImageMetadata>` with the source `format`, `contentType`
and `byteLength`, the display dimensions `originalWidth` and `originalHeight`,
the fitted `width` and `height`, and `frames`. Without bounds, fitted and
original dimensions normally match.

```js
import { metadata } from "kotsubu";

const info = await metadata(input, { width: 96 });
console.log(info.originalWidth, info.width, info.frames);
```

This operation can decode, resize and encode a raster. It can hit the same
resource limits as a conversion. If you plan to convert, use the dimensions
that `convert` already returns. Do not use `metadata` as an inexpensive check
on unbounded uploads.

## Formats

| Input | Lite | Full | Behavior |
| --- | :---: | :---: | --- |
| JPEG | Yes | Yes | Handles baseline, progressive, grayscale and CMYK, with EXIF orientation. |
| PNG | Yes | Yes | Includes palettes, color keys, alpha and grayscale. Raster output uses 8-bit channels. |
| GIF | Yes | Yes | Composites subframes and handles disposal, timing and loop count. |
| WebP | Yes | Yes | Still and animated. |
| TIFF | Yes | Yes | Reads the first image directory only. |
| APNG | — | Yes | Identified as `png`. Multiple frames stay animated. |
| BMP | — | Yes | Decoded to an 8-bit pixel buffer. |
| SVG | — | Yes | Static content only. See the limitations below. |
| AVIF | — | Yes | Still images and sequences within the decoder limits. |
| HEIC | — | Yes | Primary HEVC image only. No HEIC encoder. |

WebP is the default animation target. PNG uses APNG for a sequence. The full
entry can also encode AVIF sequences. If a target cannot preserve an
animation, `convert` reports an error. Container timing is represented in
milliseconds. For example, a zero-duration WebP frame cannot be preserved
by the AVIF writer. JPEG output is progressive unless you request
`"baseline-jpeg"`. Both variants report `"jpeg"` and composite alpha on white.

WebP at Q100 uses VP8L for every frame. At Q90–99, some low-color images use
VP8L too. Other images use VP8 with the requested quality. PNG ignores
`quality`. JPEG at Q100 remains lossy. Decoding, orientation, color handling,
8-bit normalization and resampling occur before encoding. A lossless encoder
preserves its input pixels. It does not guarantee byte-for-byte reproduction
of the source, original color profiles or hidden RGB beneath zero alpha.

### SVG

The renderer supports a static subset. Simple shapes have a dedicated
path. More complex documents use svg-hush and resvg, with an embedded Abel
font and no system fonts or remote fetches. Text with unavailable glyphs
can prevent rasterization. Scripts, interactive behavior, external styles
and animations are outside the supported rendering contract. A kept or
optimized SVG remains a document. **Never use Kotsubu as a sanitizer or
insert returned markup into a page.** Prefer forced raster output for
untrusted uploads.

### Resource bounds

The following are ceilings. Decoders, scratch space, frame counts and the
host's total memory budget can reduce the practical limit. A valid file can
still fail if its decoded representation is too large.

| Resource | Limit or behavior |
| --- | --- |
| Input | 8 MiB per call. The general SVG reader accepts up to 1 MiB. |
| Raster dimensions | At most 8192 per side. Common paths cap the source at 12,000,000 pixels. |
| WebP output | Up to 6,000,000 pixels, or 2,400,000 at Q100. |
| AVIF and HEIC input | Up to 4,194,304 pixels per image. |
| AVIF output, APNG canvas, general SVG render | Up to 2,097,152 pixels. |
| Animation | Up to 1,000 frames, with additional input and output pixel budgets. |

These limits protect individual processing paths. They are not a limit on
RSS or a guarantee that several large conversions can run concurrently.
An encoder can also produce a file larger than the input limit. Check the
size before feeding an output back to the library.

## Errors

The exported `KotsubuError` has a stable `code`. Messages are for diagnostics.
Network and stream failures can throw the original transport error.

| Code | Typical cause |
| --- | --- |
| `INVALID_INPUT` | Missing bytes, unsupported input type or locked stream |
| `INVALID_OPTIONS` | Typo, unknown output type or out-of-range number |
| `LIMIT_EXCEEDED` | Byte, dimension, frame or memory budget exceeded |
| `UNSUPPORTED_FORMAT` | Unknown signature, unavailable codec or unsupported representation |
| `UNSUPPORTED_CONVERSION` | A requested output cannot preserve the source |
| `DECODE_FAILED` | Malformed data or a decoder-specific rejection |
| `CODEC_ERROR` | Module initialization or codec execution failed |

A decoder may reject a variant before it can diagnose a specific resource
limit. Do not retry unknown input indefinitely.

## Execution model

Wrangler resolves the `workerd` export and bundles [precompiled Wasm
modules](https://developers.cloudflare.com/workers/runtime-apis/webassembly/).
Node.js loads modules from the installed package on demand. The JS wrapper
is asynchronous. Image processing inside an instance is synchronous and
uses one thread. For a busy Node.js process, consider a bounded worker-thread
pool and measure its total memory.

`optimize` can overlap partial decoding with a slow byte stream for some
bounded JPEG, PNG and GIF to WebP conversions. It keeps the source until it
can compare lengths. Other requests can use the buffered path while that
stream is suspended. Neither operation produces a progressively readable
output. For publicly reachable endpoints, set a request size policy, protect
the origin, limit concurrency and cache repeated results.
