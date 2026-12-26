# Kotsubu API

[Quick start](../README.md) · [Worker example](../examples/worker) · [Performance](../bench/README.md)

Both `kotsubu` and `kotsubu/lite` export `convert`, `optimize`, `metadata`,
`warmUp`, `KotsubuError` and `MAX_INPUT_BYTES`. They use the same raster codec.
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

In a Worker, pass `request.body`, or the body of a response or an R2 object, as
it is. Kotsubu reads such streams in large pieces. This takes about as much CPU
time as `await request.arrayBuffer()` for small files, and 3 to 8% less for the
conversion of files with 2 MB and more. It also stops at the limit, without
the rest of a file that is too large. A stream that went through a
`TransformStream` can have small pieces, which take longer.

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
- `optimize` also accepts `format: "svg"` for SVG input. This limits the choice
  to vector representations.
- The lite entry cannot read AVIF or HEIC, or write AVIF. Its TypeScript
  declarations narrow the choices accordingly.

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

Returns a `Promise<OptimizedImage>` with the smallest of the original, the
specified encoding and, for SVG sources, a compact vector. It does not search all
possible encoders or quality levels. The original wins ties.

The result never has more bytes than the input, with one exception. The original
of an SVG file only counts if it has nothing that Kotsubu would remove, such as
scripts. Without it, both others can be larger in rare cases.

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

The original also comes back if it is [too large to
convert](#resource-bounds), or if the requested format cannot hold its
animation. A GIF encoder may stop early once the remaining frame headers
alone make a smaller output impossible. So a returned original need not have
been fully decoded. Other unsupported files raise errors, and so do damaged ones
that cannot be read. But such a file also comes back if Kotsubu first sees that it
is too large, or that it looks like an animation.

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

This reads the whole file, like a conversion to a tiny picture. So it also
works if a raster result with these bounds would be too large. If you plan to
convert, use the dimensions that `convert` already returns. Do not use
`metadata` as an inexpensive check on unbounded uploads.

## warmUp()

Returns a `Promise<void>` after converting a few pictures that it makes itself.
V8 compiles each Wasm function when it runs for the first time, and optimizes
it after a while. Without this call, the first requests of every new isolate
pay for that. In a Worker, call it once in the global scope.

```ts
import { convert, warmUp } from "kotsubu/lite";

await warmUp();
```

The global scope runs before the first request. Its time counts towards the
[startup limit](https://developers.cloudflare.com/workers/platform/limits/#worker-startup-time)
of a Worker, not towards the CPU limit of a request. That limit is one
second. The pictures cover JPEG, PNG, WebP, GIF and SVG input with WebP output,
and JPEG and PNG output. TIFF, AVIF and HEIC still compile on their first use.


## Formats

| Input | Lite | Full | Behavior |
| --- | :---: | :---: | --- |
| JPEG | Yes | Yes | Handles baseline, progressive, lossless, grayscale and CMYK, with EXIF orientation. Raster output uses 8-bit channels. |
| PNG | Yes | Yes | Includes palettes, color keys, alpha and grayscale. Raster output uses 8-bit channels. |
| GIF | Yes | Yes | Composites subframes and handles disposal, timing and loop count. |
| WebP | Yes | Yes | Still and animated. |
| TIFF | Yes | Yes | Reads the first image directory only. |
| APNG | Yes | Yes | Identified as `png`. Multiple frames stay animated. |
| BMP | Yes | Yes | Decoded to an 8-bit pixel buffer. |
| SVG | Yes | Yes | Static content only. [See what is drawn](#svg). |
| AVIF | — | Yes | Still images and sequences within the decoder limits. |
| HEIC | — | Yes | Primary HEVC image only. No HEIC encoder. |

WebP is the default animation target. PNG uses APNG for a sequence. The full
entry can also encode AVIF sequences. JPEG cannot hold an animation, so
`convert` reports an error. Timing is kept in whole milliseconds. A frame
lasts at most 4.6 hours, and at least one millisecond in AVIF. PNG stores
delays above 65 seconds less precisely. WebP repeats an animation at most
65,535 times. JPEG output is progressive unless you request
`"baseline-jpeg"`. Both variants report `"jpeg"` and composite alpha on white.

WebP at Q100 uses VP8L for every frame. Below that, a still picture also becomes
VP8L if that takes about as few bytes, which is usual for drawings. If the
encoder has made both files, it takes VP8L if that is at most 1.05 times as
large as VP8. For a large picture it usually makes only one of them, and an
estimate decides which one. So a few files are more than 10 % larger than the
other kind would be. At Q90–99, some low-color animations use VP8L too.
Everything else uses VP8 with the requested quality. A frame of an animation also
becomes VP8L if it's smaller like that, and any picture if there is too little
memory for VP8. PNG ignores `quality`. JPEG at Q100 remains lossy. Decoding,
orientation, color handling, 8-bit normalization and resampling occur before
encoding. A lossless encoder preserves its input pixels. It does not guarantee
byte-for-byte reproduction of the source or hidden RGB beneath zero alpha.

VP8, and JPEG below Q90, store one color for 2 × 2 pixels, next to the brightness of
each one. Pixels in a WebP file count for it by their opacity. From Q90 on, a
JPEG file has the color of each pixel. So it is about a fifth larger there than at
Q89, and colored edges are cleaner.

The quality of a JPEG file has the meaning that libjpeg gave it, but the tables for
its steps are our own. Small details that need many bits and are hardly seen can be
missing below Q100. Next to white and black, a file can stand for samples a bit
beyond these. Decoders show them as white and black, so that text has no shadows.
With 420 public pictures at a width of 360 pixels, files of the same quality by
SSIMULACRA2 have about the size of those from mozjpeg: 0.4 % less for photos and
screenshots, 0.3 % more for drawings and 1.1 % more for large photos (medians).
Both were measured from Q40 to Q94.

A WebP file can name a background color for its animation. Kotsubu passes it on, but
this is no promise: animations start with a transparent canvas, as in browsers,
which ignore this color.

RGB color profiles up to 256 KiB from JPEG, PNG, WebP and TIFF files stay
attached to WebP, JPEG and PNG results, except in APNG. Kotsubu never applies
a profile to the pixels. It ignores those of other formats.

These kinds of files are not supported:

- JPEG with two components or without its height in the header.
- GIF without an image.
- TIFF with signed numbers, with integers of 12, 14, 24 or 32 bits, with
  floating-point numbers of 16 or 64 bits, or with ZSTD, LZMA, LERC or JBIG
  compression.
- BMP from OS/2 2.x, from Windows CE with 2 bits per pixel, or with RLE24, JPEG
  or PNG data.
- HEIF with other codecs than HEVC and AV1.

### SVG

Kotsubu draws the static parts of SVG 1.1 and some of SVG 2: shapes, text,
gradients, patterns, clips, masks, markers, filters, style sheets, and PNG, JPEG,
GIF and WebP files that are embedded as data URLs.

- All text gets the same built-in font, Abel. If a visible text has a letter
  that this font doesn't have, only the vector is available.
- Nothing is loaded from other files. Scripts, animations of the drawing,
  `foreignObject` and SVG files inside of SVG files are left out, also in an
  optimized SVG.
- An animated GIF, PNG or WebP file that is embedded keeps all of its frames in an
  optimized SVG, so it can still move in a browser. Pixels show its first frame.
  Without a `format`, `optimize()` may choose pixels, which don't move.

A kept or optimized SVG remains a document. **Never use Kotsubu as a sanitizer or
insert returned markup into a page.** Prefer forced raster output for
untrusted uploads.

### Resource bounds

A file can have 8 MiB, and each side of an image 8192 pixels. The number of
pixels, or the size of the canvas of an animation, decides what converts. Every
valid file does up to the first number. Up to the second one, it depends on how
much memory the image needs. Larger ones raise `LIMIT_EXCEEDED`.
[See how we know](correctness.md#memory), and what the limit of 64 MiB is about.

| Source | Always converts up to | Can convert up to |
| --- | --- | --- |
| JPEG | 52,428,800 | 52,428,800 |
| JPEG with more than 128 scans | 2,097,152 | 52,428,800 |
| PNG | 12,000,000 | 16,777,216 |
| WebP and GIF with a single frame | 12,000,000 | 12,000,000 |
| Animated GIF | 2,097,152 | 12,000,000 |
| Animated WebP | 2,097,152 | 6,000,000 |
| APNG | 2,097,152 | 2,097,152 |
| TIFF | 2,097,152 | 16,777,216 |
| BMP | 4,194,304 | 4,194,304 |
| AVIF and HEIC | 1,000,000 | 4,194,304 |
| SVG | No guarantee | A result of 2,097,152 |

- PNG and TIFF files with more than 12,000,000 pixels need sides up to 4096 and a
  result with sides up to 1024. They cannot be rotated, and PNG files cannot be
  interlaced.
- The guarantee for TIFF is for up to 65,536 strips or tiles which don't share
  their data. Files where they do are refused if the compressed sizes of all strips or tiles
  add up to more than 1 MiB and four times the size of the file. Shared JPEG tables with more
  than 4,096 bytes count for each strip or tile. Each one can have 2,097,152 pixels, sides up to 8192 and 16 bytes
  per pixel. It isn't for JPEG data with separate strips or tiles for each
  sample.
- The guarantee for lossless WebP, also as a frame or as alpha, depends on how many groups of
  prefix codes a picture has. Up to 320 different groups are always fine. With more, count the
  different groups in each row of tiles. No row can have more than 320, and all rows of all such
  pictures in the file together can have up to 4096, and one more for each 1024 pixels. For that,
  each frame has as many pixels as the whole canvas, even if it is smaller or packs several pixels
  into one, but all together no more than 67,108,864. A still picture is a single frame. TIFF
  files with WebP data have the same limit for all of their strips or tiles together. The encoder
  of libwebp stays far below that.
- The guarantee for AVIF and HEIC is for sides up to 4096.
- SVG files can have 1 MiB. Each group with an effect and each filter needs as much
  memory as the part of the picture that it covers. If there is not enough, only
  the vector is available. The same is true for files that would take longer than
  about five seconds to draw. Ordinary files need at most about 1 % of that.

A result has limits too. Use `width` and `height` to stay below them.

| Result | Most pixels |
| --- | --- |
| WebP, JPEG, PNG | 6,000,000 |
| WebP at Q100 | 2,400,000 |
| AVIF | 1,200,000, with both sides rounded up to multiples of 64. An animation always converts up to 512 × 512. |

An animation can have 1000 frames. The first one counts with all pixels of the
picture. Each later one counts with the rectangle that it changes, plus a
sixteenth of the whole picture. All of them together can have 67,108,864 pixels
before and 16,777,216 after resizing.

If the last frame is taken away again before the next one is shown, the
rectangle is the smallest one around both. No frame counts more than the whole
picture. For an AVIF source or result, every frame counts as a whole picture.

The result of an animation can have 12 MiB. That is always enough for a WebP
file with 3,000,000 pixels in all of its frames together, if each of them counts
as a whole picture.

These limits protect individual processing paths. They are not a limit on
RSS or a guarantee that several large conversions can run concurrently.
A large image can also take more CPU time than a Worker has. An encoder can
produce a file larger than the input limit. Check the size before feeding an
output back to the library.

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

If a file is damaged, you get an error or a picture that can look wrong. Nothing
of another picture is ever in it. Kotsubu does not look for damage that it can
read past, such as a wrong checksum in a PNG file, because this would make all
other files slower. If files can break on their way to you, compare a checksum
of the whole file first.

## Execution model

Wrangler resolves the `workerd` export and bundles [precompiled Wasm
modules](https://developers.cloudflare.com/workers/runtime-apis/webassembly/).
Node.js loads modules from the installed package on demand. The JS wrapper
is asynchronous. Image processing inside an instance is synchronous and
uses one thread. For a busy Node.js process, consider a bounded worker-thread
pool and measure its total memory.

Cloudflare can stop a request that exceeds its CPU limit in the middle of a
conversion. The isolate then serves other requests. Their conversions get a
new instance, so they do not depend on what the stopped one left in memory.

A conversion that runs out of memory starts again in a new instance, in a way
that needs less of it. This only happens to large images that are hard to
compress. It takes longer, and WebP files become larger.

A conversion starts when all bytes of a stream are there, and the result is
complete when you get it. While a stream is slow, other requests can use the
same instance. For publicly reachable endpoints, set a request size policy, protect
the origin, limit concurrency and cache repeated results.
