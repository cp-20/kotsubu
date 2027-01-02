# Kotsubu API

[Quick start](../README.md) · [Worker example](../examples/worker) · [Performance](../bench/README.md)

Both `kotsubu` and `kotsubu/lite` export `convert`, `optimize`, `metadata`,
`placeholder`, `warmUp`, `accepted`, `KotsubuError` and `MAX_INPUT_BYTES`. They use the same codecs.
So do `kotsubu/webp` and `kotsubu/avif`, which have fewer formats, and `kotsubu/custom` makes
these functions for [the formats that you choose](#choose-the-formats).
Each entry manages its own instances, so import just one in a Worker.

**To answer requests for pictures, use [`kotsubu/serve`](serve.md).** It calls `convert` for you, and adds the cache, the headers and more time
on the free plan of Cloudflare.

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

An `ImageInput` is a `Uint8Array`, Node.js `Buffer`, `ArrayBuffer`, `Blob`, such as
a file of a form, or unlocked `ReadableStream<Uint8Array>`. Specify the image content directly.
There is no URL fetch or base64 decoding.
Views respect their byte offsets. Keep the input unchanged until the promise
settles. Shared memory is unsupported.

The input limit is `MAX_INPUT_BYTES` (33,554,432 bytes), and [268,435,456 for most JPEG files](#resource-bounds) with `convert`. It is 8,388,608 bytes for
BMP files and animated PNG files, and 1,048,576 for SVG files. An empty image is an error.
Streams are consumed once. A stream that exceeds its limit or emits an invalid
chunk is cancelled and its reader is released. The lower limits are only checked when the whole stream is there.
Errors from the transport propagate to the caller.

In a Worker, pass `request.body`, or the body of a response or an R2 object, as
it is. Kotsubu reads such streams in large pieces. In our measurements, this took
about as much CPU time as `await request.arrayBuffer()`, or a little less for
large files. It also stops at the limit, without waiting for the rest.
A stream that went through a `TransformStream` can have small pieces, which take
longer.

#### Large files that come slowly

**`convert` begins before the last byte is there, with three kinds of files.** So only a few ms of work are left after it. For this, it needs the stream itself, and not its bytes. The result is the
same file, byte for byte.

| | From | What is ready early |
| --- | ---: | --- |
| JPEG, not progressive | 1 MiB | Each row, at its small size. The file is never in memory as a whole. |
| HEIC photos of phones | 256 KiB | Each of their cells, mostly 48 |
| Animated GIF | 1 MiB | Each frame, as a part of the result |

This also works with `serve()`, but GIF files for `kotsubu/cloudflare` [wait for their last byte](serve.md#cloudflare-workers). It works in threads for JPEG and GIF files, too. There, [several threads share a HEIC photo](#threads) when all of it is there. `optimize` and `metadata` read the whole file first, and so does
`convert` for an animation with `frame`, and for a JPEG file with `colors: "fine"` or a result above 4 megapixels.

For GIF files, there is more to know:

- Nobody waits less for the source. If a file with 250 frames comes in 2 s and takes 0.7 s to convert, the result is there after 2 s, and not after 2.7.
- With `format: "auto"` and the usual `cpuMs`, all frames together decide between AVIF and WebP. A stream doesn't tell how long it is, so the work only begins early if its first frames are already
  too many for an AVIF file. Otherwise, everything happens behind the last byte, as for other files. `format: "webp"` and `"avif"` always begin early, and so does `cpuMs: Infinity`.
- A late frame can show that another way is right, mostly if it's the first one with transparent pixels. Then the work begins again. That takes about twice as much CPU
  time, or up to four times in `kotsubu/cloudflare` with a `cpuMs` of your own.
- Files with one frame are read as a whole first.

### Options

All options are optional. Most pages only need `width`, `height`, `accept` and sometimes `fit`. An unknown key or value causes
`INVALID_OPTIONS`.

| Field | Accepted values | Default |
| --- | --- | --- |
| `width` | Integer from 1 to 8192. Maximum display width in pixels. | Unbounded within codec limits |
| `height` | Integer from 1 to 8192. Maximum display height in pixels. | Unbounded within codec limits |
| `dpr` | Number from 1 to 4. How many pixels of the screen are in the width of one CSS pixel. `width` and `height` [are CSS pixels then](#dense-screens). | 1 |
| `fit` | `"inside"` keeps all of the picture. `"cover"` [cuts off what is too much](#cut-to-a-shape), so that it has the shape of `width` and `height`, which both have to be there. | `"inside"` |
| `position` | `{ x, y }` with numbers from 0 to 1, for `fit: "cover"`: [which part stays](#cut-to-a-shape) | `{ x: 0.5, y: 0.5 }`, the middle |
| `format` | `"webp"`, `"jpeg"`, `"baseline-jpeg"`, `"png"`, `"avif"`, or `"auto"` for [the smallest one](#the-smallest-format) | `"webp"`, or `"auto"` with `accept` |
| `accept` | For the format `"auto"`: the `Accept` header of a request, or a list of formats. | WebP, JPEG and PNG |
| `quality` | Integer from 1 to 100, or `"auto"` for [what each picture needs](#one-look-for-all-pictures). Applies to WebP, JPEG and AVIF. WebP at 100 is lossless, unless you set `lossless: false`. | `"auto"` |
| `effort` | `"fast"`, `"balanced"`, `"small"`. Time against bytes, for about the same look. | `"balanced"` |
| `cpuMs` | A number above 0, or `Infinity`. [How many milliseconds a conversion should take](#how-long-a-conversion-should-take) on Cloudflare. | 10, or `Infinity` with `effort: "small"` |
| `colors` | `"auto"`, `"simple"`, `"fine"`. How cleanly thin colored lines and edges are kept, against time and bytes. | `"auto"` |
| `lossless` | `"auto"`, `true`, `false`. Whether a WebP file keeps the exact pixels. PNG only takes `"auto"` and `true`, all others only `"auto"`. | `"auto"` |
| `frame` | Integer from 0. Only [this frame of an animation](#one-frame-of-an-animation), as a still picture. | All frames |

Without `fit`, the result fits inside the box and keeps the aspect ratio. If a raster image gets
smaller, one side fills its bound, and the other one is rounded down to a whole
pixel, with a minimum of one pixel. Either bound can be omitted. Raster images never
grow. An SVG with only a `viewBox` and no explicit size can render above its
intrinsic size. The bounds don't apply if `optimize`
returns the original, a repacked JPEG file or a vector.

### Which option to change

| You want | Set | What you give up |
| --- | --- | --- |
| A still picture for an animation, such as in a list | [`frame: 0`](#one-frame-of-an-animation) | The rest of the animation |
| Small details, too | `quality: 90` instead of the usual [`"auto"`](#one-look-for-all-pictures) | Bytes: files are about 1.7 times as large as WebP, 1.5 times with `accept`, and twice as JPEG or AVIF |
| A banner, or tiles of the same size | [`fit: "cover"`](#cut-to-a-shape) with `width` and `height` | What is outside of this shape |
| A smaller file | A low `quality`, such as 50 | The look |
| A smaller file for phones and other dense screens | [`dpr: 2`](#dense-screens) and half the `width` | Details that only show if somebody enlarges the picture |
| A smaller file with the same look | `effort: "small"` saves about 10 % for photos and 14 to 21 % for screenshots and drawings as still AVIF files, 1 to 4 % for WebP, 3 to 5 % for AVIF animations, 2 to 4 % for drawings as PNG and 1 % for photos as JPEG | Time: up to 10 % more for JPEG, 10 % for small WebP pictures, 20 % for large ones and 30 % for large photos, and 70 % for drawings as PNG. Still AVIF files take 12 to 25 times as long, such as 0.4 s instead of 0.015 for a photo with 1000 pixels on our server, unless [`cpuMs`](#how-long-a-conversion-should-take) says that this is too much. Animations as AVIF take up to twice as long. [Animations without losses](#formats) often take about twice as long, and some small ones 6 times |
| Smaller files from SVG | `cpuMs: Infinity` with [`accept`](#the-smallest-format) saves 17 % with 1000 pixels: then there is time for an AVIF file, too | Time: about 21 ms instead of 11 on our server. The files have losses more often |
| Less time | A smaller `width` or `height` | Pixels |
| PNG files in less time | `effort: "fast"` saves 7 to 17 %. For WebP and JPEG, it's only 3 to 5 % | PNG files are usually 2 to 4 % larger. For lossy files, [nothing is promised](correctness.md#a-correct-result) about their losses |
| JPEG files from Q90 on in less time | `colors: "simple"` saves 15 to 30 % for photos, and 10 % of the bytes for all pictures | Fine details of the colors |
| Cleaner thin colored lines | `colors: "fine"` for JPEG below Q90, and for WebP from GIF recordings | About 10 % more bytes for JPEG, and 2 to 3 ms more for a recording |
| The smallest format that a browser shows | [`accept`](#the-smallest-format) | Time, if that is AVIF: on our server, about 1 ms more for a photo with a width of 360 pixels, and 8 ms for 1000. A Worker needs [about twice as long](limits.md) |
| Exact pixels | `lossless: true` for WebP | Bytes: photos are about 10 times as large, and 5 to 6 times as large as at Q90 |

The percentages are sums for public pictures of each kind, with a width of 360 or 1000 pixels at
Q80 and Q90. A single file can differ. With `effort: "small"`, a lossy one can also grow, because it
keeps more of the picture. The worst of our random pictures, a smooth one, got 76 % larger.

[Formats](#formats) says what each option does in detail. All formats accept `effort` and
`colors`, also where they change nothing.

- `metadata` accepts only `width`, `height`, `dpr`, `fit` and `position`.
- `accept` makes `"auto"` the usual format. With any other format, it's an error.
- `optimize` also accepts `format: "svg"` for SVG input. This limits the choice
  to vector representations.
- The lite entry cannot read AVIF or HEIC, or write AVIF. Its TypeScript
  declarations narrow the choices accordingly.

### The smallest format

With `accept`, Kotsubu picks the format that is probably the smallest for this picture at the same look. It
says what the program at the other end can show:

```js
import { convert } from "kotsubu";

const { data, contentType } = await convert(request.body, {
    width: 800, accept: request.headers.get("Accept"),
});
return new Response(data, { headers: { "Content-Type": contentType, "Vary": "Accept" } });
```

| `accept` | What can come out |
| --- | --- |
| The `Accept` header of a request | AVIF and WebP, each only if the header names it, and JPEG and PNG |
| A list, such as `["avif", "webp"]` | These formats |
| `undefined` or `null`, or nothing | The same as WebP, JPEG and PNG. So a request without a header gets a WebP file |

With AVIF and WebP, photos usually become AVIF. Drawings, icons and screenshots with large flat areas become WebP
without losses if that file is at most a fifth larger, because it looks better. Pictures with few pixels become WebP, too. With WebP but without AVIF, the result is always WebP. With JPEG and PNG
only, transparent pictures become PNG, photos JPEG, and drawings the smaller one of both.

- **Wildcards don't count for AVIF and WebP.** Browsers that can't show AVIF also send `image/*` and `*/*`. A type with
  `q=0` is left out. All other weights are the same, because the smallest file is better for everybody. A
  header that makes no sense is no error, and counts like `*/*`.
- **Only the writers of your entry count.** If none of them is accepted, you get its default format instead of an error.
- **`quality`** isn't needed: each format gets the quality [that is enough](#one-look-for-all-pictures). A number is about the look:
  the result is about as good as a lossy WebP file with it. So an AVIF file for 80
  is the one of `format: "avif"` with 68, and a JPEG file the one with 76. These are medians, and single pictures differ.
  At 100, or with `lossless: true`, all pixels stay exact, and the result is WebP or else PNG.
- **Opaque animations** become AVIF if that is accepted. For public recordings, these files are less than
  half as large as WebP. They take 3 to 4 times as long, so an animation stays WebP if only that is probably ready in 10 ms, as
  below. It also does with at most 30,000 pixels in all frames, or if it's too large for the AVIF writer.
- **Transparent animations** become WebP, or without that PNG. [Older iPhones and Macs show them wrong as AVIF](#formats). If
  only a later frame is transparent, the frames before it are encoded twice.
- **Time comes first.** AVIF takes longer. If that would probably be too long for the 10 ms of a free Worker, and WebP would
  be ready well before, the result is WebP. Kotsubu estimates this from the size of the file and both pictures, and is often
  30 % off, so it only does that for a few pictures. If you have more time, such as on the paid plan or in Node.js, set
  `cpuMs`: with `Infinity`, Kotsubu makes both files where either could be the better one, and takes the one without losses if it's at most a fifth larger. [More about it](#how-long-a-conversion-should-take)
- **`optimize`** only returns the original if its own format is accepted. From a header, this is so for JPEG, PNG, GIF, BMP and
  SVG unless it refuses them, and for WebP, AVIF, HEIC and TIFF if it names them. An original that isn't accepted and is too
  large to convert is the error `LIMIT_EXCEEDED`.

**Caches need to know** that the answer depends on the header. [`kotsubu/serve`](serve.md) does all of this for you. For browsers and other caches, send `Vary: Accept`. But there are many
different headers, and a cache may keep a copy for each one. So use what `accepted()` makes of them as a part of your own key.
It always returns the formats in the same order, and `convert` takes its result, too:

```js
import { accepted, convert } from "kotsubu";

const accept = accepted(request.headers.get("Accept")); // ["avif", "webp", "jpeg", "png", "gif", "svg", "bmp"]
const key = new URL(request.url);
key.searchParams.set("accept", accept.join());
```

This is the same for animations: the answer only depends on the source, the options and these formats.

## convert(input, options?)

Returns a `Promise<EncodedImage>` with a new file in the requested format. It can be
larger than the source.

| Field | Meaning |
| --- | --- |
| `action` | `"encoded"` |
| `data` | Independent `Uint8Array` with the complete encoded file |
| `format` | Actual format, e.g. `"webp"` or `"jpeg"` |
| `contentType` | Matching MIME type, e.g. `"image/webp"` |
| `width`, `height` | Encoded display dimensions in pixels |
| `frames` | Number of frames in the result, including a single still frame. An animation [can have fewer than its source](#formats) |

All output bytes are independent of the Wasm heap. You can keep them across
subsequent calls.

## optimize(input, options?)

Returns a `Promise<OptimizedImage>` with the smallest of the original, the
specified encoding and, for SVG sources, a compact vector. It uses your
options, and doesn't try others. The original wins ties. A JPEG source can also
come back [repacked](#repacked-jpeg-files).

The result never has more bytes than the input, with one exception. The original
of an SVG file only counts if Kotsubu has nothing to change or remove in it, such as
scripts. Without it, both others can be larger in rare cases.

```ts
import { optimize, type ImageInput } from "kotsubu";

async function saveBytes(input: ImageInput) {
  const image = await optimize(input, { width: 800 });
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
| `"encoded"` | You get the new encoding. Dimensions and frame count are available. |
| `"original"` | You get a copy of the input, including any embedded metadata. |
| `"repacked"` | You get the JPEG source with the same pixels in fewer bytes. Its dimensions, which can be larger than yours, are available. |
| `"svg"` | You get a compact SVG. It can keep its intrinsic dimensions. |

The original also comes back if it has [too many pixels](#resource-bounds) to
convert, or if the requested format cannot hold its animation. An input above the
limit for bytes is still an error. So are most unsupported files, and damaged ones
that cannot be read. But a returned original can be damaged or unsupported, too:
Kotsubu can stop decoding when it knows that the image is too large.

### How long a conversion should take

Kotsubu leaves out some work if a conversion would probably end too late with it. Usually, that is after 10 ms of CPU time on Cloudflare, the limit of
[the free plan](limits.md). If you have more time, say so with `cpuMs`. For the smallest files, write `Infinity`, such as on the paid plan, in a Durable Object or on a
server of your own:

```js
await convert(input, { width: 800, accept: request.headers.get("Accept"), cpuMs: Infinity });
```

A number is a limit, like `cpu_ms` in the settings of a Worker. If only WebP would be ready within it, the result is WebP. If not even that would be, the smaller file wins,
except for long animations.
**So a file can also get larger with a higher number:** a recording that takes 40 ms as WebP and 80 as AVIF becomes AVIF with 10, WebP with 50, and AVIF with `Infinity`.

| Bytes of public pictures, compared with 10 | 20 | 50 | `Infinity` | Mean CPU time, 10 → `Infinity` |
| --- | ---: | ---: | ---: | ---: |
| 424 photos with 360 pixels, `accept` | -1.5 % | -1.5 % | -1.5 % | 4.9 → 4.9 ms |
| The same with 1000 pixels | +0.1 % | +4.7 % | 0 % | 17.6 → 17.5 ms |
| 732 screenshots, icons, charts and drawings with 1000 pixels, `accept` | +4.3 % | -7.7 % | -8.6 % | 8.4 → 13.5 ms |
| 91 recordings of screens with 360 pixels, `accept` | -21 % | -27 % | -42 % | 60 → 91 ms |
| 764 pictures with 1000 pixels that aren't JPEG files, `format: "webp"` | -1.9 % | -2.5 % | -2.5 % | 3.6 → 3.7 ms |
| The same with `quality: 90` | -0.5 % | -3.5 % | -3.5 % | 3.8 → 4.1 ms |
| 697 screenshots, icons, charts and drawings with 1000 pixels, `lossless: true` | -0.3 % | -0.4 % | -0.4 % | 3.2 → 3.2 ms |
| The 424 photos, `optimize` with `lossless: true` | -0.2 % | -0.9 % | -8.2 % | 0.3 → 42 ms |

The times are for about 40 % of these pictures, or 80 of the 732, in Node.js on an AMD EPYC 9V74. Cloudflare needs about twice as long.

- **It never makes a conversion fail.** If a picture needs more time in any case, you still get a result, and Kotsubu doesn't stop when the time is over.
  To save time, ask for a smaller picture.
- **It's about estimates, not a clock.** Workers have none while they calculate. So the same options always give the same file, and a single conversion can take
  longer than its number. These are milliseconds on Cloudflare: a fast server, such as one with an AMD EPYC 9V74, needs about half of them.
- **Long animations stay WebP.** With up to 10, that's true if an animation has more than 1000 frames, or if [all of them count
  together](#limits-for-results) with more than 67,108,864 pixels before or 16,777,216 after resizing. With 20, it's twice as many, and so on.
  With `Infinity`, they become AVIF, too.
- **What it decides:** whether a picture or an opaque animation can become AVIF with [`format: "auto"`](#the-smallest-format), whether it makes a lossless WebP file next to the AVIF file and takes the better one, up to which size `optimize` [repacks a
  JPEG file](#repacked-jpeg-files), how long the encoder looks for copies in lossless WebP files, and whether a still picture is also tried as a [lossless WebP file with
  fewer colors](#formats). All of these limits grow by the same factor. With a fixed `format`, only WebP files can change, and photos hardly ever do.
- **With `effort: "small"`, it also decides how a still AVIF file is made.** The [search for the smallest one](#formats) takes about 1.3 ms for 1000 pixels. So with
  `cpuMs: 100`, only pictures with up to 320 × 240 pixels get it, and with 1000, those with up to 1000 × 750. Without a number, all do.
- **`effort` is something else:** it decides how hard the encoder tries at each step, whatever time there is. `effort: "small"` also means `cpuMs: Infinity`, unless you
  set a number.
- With less than 10, more becomes WebP, and fewer files are repacked.

### Repacked JPEG files

A JPEG file is a list of numbers, and most programs don't store them in the shortest way. `optimize` can write the
same numbers again with other codes and in another order, as a progressive file. All pixels stay exactly the
same, and so do the orientation and the colors of a CMYK file. A color profile stays or becomes a short one that
says the same, [as in other results](#formats). Metadata such as the camera and the place
are left out. For public JPEG files, this saves about 20 % up to 110 KB, and 9 % above.

| You ask for | When Kotsubu repacks a JPEG source |
| --- | --- |
| `effort: "balanced"` | If the source has up to 70,000 bytes, and the new encoding isn't smaller. This takes about 2 ms. With [`cpuMs`](#how-long-a-conversion-should-take), the limit is 7,000 bytes for each millisecond. |
| The same with `lossless: true`, but no `width` or `height` | If the source has up to 90,000 bytes, or 9,000 for each millisecond of `cpuMs`. This takes up to 5 ms. |
| `effort: "small"` | If the new encoding doesn't have less than half of the source's bytes. With `lossless: true` and no `width` or `height`, always. A value of `cpuMs` limits both as above. |
| `effort: "fast"`, `format: "baseline-jpeg"`, or `format: "auto"` if JPEG [isn't accepted](#the-smallest-format) | Never. |

Without a limit for the time, that is about 5 ms for each 100 KB, so more than 100 ms for most photos of a phone.

With `lossless: true` and no `width` or `height`, a JPEG source never becomes a WebP file, because that was larger for 283 of 284 files. So the
result is the repacked file or the original.

As with the original, `width` and `height` of a repacked file can be larger than those that you ask for. The original comes back if it cannot
get smaller, if it holds more pictures, such as the gain map of an HDR photo, if it is damaged, if there is too little memory,
or if it uses a rare kind of JPEG, such as one with 12 bits or arithmetic codes. The code for this is in the part
that writes JPEG files, so `kotsubu/webp`, `kotsubu/avif` and a `kotsubu/custom` without `write/jpeg` never repack one.

### One frame of an animation

For a list of pictures or the poster of a player, `frame: 0` makes a still picture of the first frame:

```js
await convert(input, { width: 360, frame: 0 });
```

- **It's much faster, because nothing reads the rest.** Of 132 public animations, 128 then fit into the [10 ms of a free Worker](limits.md) with at most
  360 pixels for each side. As a whole, 35 do. All results together are 34 times as small.
- **0 is the fastest.** Each frame only says what changes, so all frames before the one that you want have to be read, too.
  With `frame: 10`, about 110 of the 132 still fit.
- **If there are fewer frames, you get the last one.** So nobody has to count them first.
- **The result is a still picture like any other,** in the format that you ask for, also JPEG. `frames` is 1. For still pictures, the option changes nothing.
- **Some animations start with an empty picture.** That was so for 3 of the 132. Another frame, such as `frame: 10`, can show more.
- `optimize` never returns the animation itself then.
- With `frame: 0`, damage behind the first frame of a GIF, WebP or PNG file is no error. Long files that are too much as a whole work, too: what
  comes later doesn't count for the [limits](#limits-for-results). For PNG, that is only so with `frame: 0`.
- **The first frame can have as many pixels as a still picture,** so 52,428,800 in WebP, PNG and AVIF files. Later ones need the whole canvas in memory, and have [the limits for animations](#resource-bounds).
  So does a PNG file whose first frame isn't the picture that programs without APNG show.
- With [`fit: "cover"`](#cut-to-a-shape), you get a part of the frame.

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

For a still picture, this takes about as long as a conversion to a tiny one, because it makes one, of
at most 32 × 32 pixels. Of an animation, it only reads the headers of the frames, so you can
[refuse a long one](limits.md#long-animations) before it takes too much time. It doesn't notice all damage in a file.
An SVG file is measured, and not drawn. So `metadata` also works if a raster result
with these bounds would be too large. If you plan to convert, use the dimensions
that `convert` already returns.

## placeholder(input, options?)

Something to see before the picture is there: a tiny picture that fits into the HTML, and that the browser draws large and blurred.

```js
import { placeholder } from "kotsubu";

const { dataURL, width, height, color } = await placeholder(input, { width: 800 });
const html = `<img src="/photo.jpg?w=800" width="${width}" height="${height}" style="background: ${color} url(${dataURL}) center / cover" alt="A bird">`;
```

- **`dataURL`** is a WebP file with up to 16 × 12 pixels, as a text with at most 260 characters. Long pictures have more pixels on one side.
- **`width` and `height`** are those of the picture that `convert` makes with the same options. With them, nothing on the page moves when the picture arrives.
- **`color`** is the average color, such as `#385d2c`. It's all that you need if 260 characters are too many.

The options are `width`, `height`, `dpr`, [`fit` and `position`](#cut-to-a-shape) and [`frame`](#one-frame-of-an-animation). Without `frame`, an animation gets its first frame.

Call it once for each picture, for example when somebody uploads it, and keep the result next to the address of the picture. It took 1.4 ms in the median of 275 public pictures of all
kinds, and 8.4 ms for photos of phones with 12 megapixels, both in Node.js on an AMD EPYC 9V74. These are measurements. On Cloudflare, we expect about [twice as much](limits.md), but didn't measure it: then
four of five pictures fit into the 10 ms of a free Worker, and photos with 12 megapixels don't.

- **Transparent pictures don't hide what is behind them.** So remove the background when they are there: `onload="this.style.background = 'none'"`.
- **No CSS filter is necessary.** Browsers draw smooth colors between the few pixels, and `filter: blur()` makes the edges pale.
- **In Next.js,** use `<Image placeholder="blur" blurDataURL={dataURL}>`. It makes the picture even softer.
- It needs [the writer for WebP](#choose-the-formats), so `kotsubu/avif` doesn't have it. With `kotsubu/custom`, `createPlaceholder(kotsubu)` makes this function from what `createKotsubu` returns.
- Workers that don't import it don't contain it.
- The colors of Display P3, as in photos of phones, become those of sRGB.

Next to [plaiceholder](https://plaiceholder.co), which makes a PNG file with at most 10 × 10 pixels, this takes fewer characters and keeps the colors better. These are medians of 118 public pictures of all kinds.
Differences are in Oklab, times 100, next to the picture with 180 pixels:

| | Characters | Difference | Difference of the colors alone |
| --- | ---: | ---: | ---: |
| `placeholder()` | 249 | 9.9 | 0.60 |
| plaiceholder | 430 | 10.8 | 0.81 |
| The `data:` URL of ThumbHash | 4,218 | 12.8 | 1.63 |

## warmUp()

Returns a `Promise<void>` after converting a few pictures that it makes itself.
V8 compiles each Wasm function when it runs for the first time, and optimizes
it after a while. Without this call, the first requests of every new isolate
pay for that. With it, they pay for less, because the common functions are already
compiled. In a Worker, call it once in the global scope.

```ts
import { convert, warmUp } from "kotsubu/lite";

await warmUp();
```

The global scope runs before the first request. Its time counts towards the
[startup limit](https://developers.cloudflare.com/workers/platform/limits/#worker-startup-time)
of a Worker, not towards the CPU limit of a request. The startup limit is one
second. The pictures cover JPEG, PNG, WebP, GIF and SVG input with WebP output,
and JPEG and PNG output. The code for other formats, such as TIFF, AVIF and HEIC,
still compiles on its first use.

If you use `accept` or the format `"auto"` or `"avif"`, say so: `await warmUp({ format: "auto" });`. Then it also makes a few AVIF files. This adds
about 6 ms to the start, and the first photo that becomes AVIF with 360 pixels takes 10 ms of CPU time instead of 13 (medians in
workerd on an AMD EPYC 9V74). In `kotsubu/avif`, `warmUp()` does that anyway. `format` is the only option, and the other formats change nothing.

A program that converts one picture and ends is faster without this call. In our
measurement, a new process of Node.js took 55 ms for that, and 147 ms with `warmUp()`.


## Threads

`kotsubu/nodejs` and `kotsubu/browser` have `convert`, `optimize`, `metadata`, `placeholder` and `warmUp`, too. They take the same options and give the same files, but
all of the work happens in other threads:

```js
import { convert } from "kotsubu/nodejs";
```

- **Your own thread stays free.** In our measurement with photos of iPhones, it stood still for 5 ms at most, and with `kotsubu` for 280.
- **Several threads decode one HEIC photo together.** Photos of phones consist of cells for that, mostly 48 of them.
- Other pictures take as long as before, but several of them can be converted at the same time.

This is how long a photo of an iPhone with 12 megapixels takes, as a WebP file with a width of 360 pixels: medians of 12 photos on an Intel Core i9-10980XE.

| | One photo | CPU time | The first one in a new process |
| --- | ---: | ---: | ---: |
| `kotsubu` | 119 ms | 134 ms | 313 ms |
| `kotsubu/nodejs` with 1 thread | 120 ms | 145 ms | 386 ms |
| 2 threads | 66 ms | 141 ms | 273 ms |
| 3 threads | 46 ms | 144 ms | 249 ms |
| 4 threads | 39 ms | 146 ms | 212 ms |

There are up to four threads, and one less than the computer has CPUs. They start when somebody needs them, and end after 10 seconds without work, or 30 in a browser. Each of them takes about
14 MB in Node.js, and more while it works: our process had 82 MB with `kotsubu`, and 139 with four threads that wait for the next photo.
If you have threads of your own, or many processes on one computer, `kotsubu` is the better choice. For a server, [`threads()`](serve.md#nodejs-bun-and-deno) has the same ones with a number that you choose.

### In web pages

`kotsubu/browser` makes a photo smaller before somebody uploads it, and the page stays usable:

```js
import { convert } from "kotsubu/browser";

input.onchange = async () => {
    const { data, contentType } = await convert(input.files[0], { width: 2000, format: "jpeg" });
    await fetch("/upload", { method: "POST", body: data, headers: { "Content-Type": contentType } });
};
```

- **Vite and webpack** find all files of Kotsubu on their own. A browser only loads the modules for the formats that it needs.
- **Without a bundler**, import `https://cdn.jsdelivr.net/npm/kotsubu@VERSION/dist/browser.mjs`, or copy the folder `dist` of the package to your website.
- **esbuild** doesn't copy files for threads. So copy `dist` to your website, for example as `/kotsubu`, import `/kotsubu/browser.mjs`, and call it with `--external:/kotsubu/*`.
- It needs no special headers such as `Cross-Origin-Opener-Policy`. With a `Content-Security-Policy`, allow `'wasm-unsafe-eval'` in `script-src`. `worker-src` has to allow `'self'`, or `blob:` if Kotsubu comes from another
  address. If a page can't have threads, it does the work itself, and stands still meanwhile.
- It works in Chrome, Firefox and Safari. Safari doesn't know some instructions of our modules, so Kotsubu puts others in their place while it loads them. The files are the same. On our servers,
  WebP files then took up to 8 % longer, AVIF files of photos 6 to 10 %, and those of screenshots, charts and drawings 14 to 21 %. We have tried
  Safari 27.2, and WebKit, on which it's built, from 18.2 on.
- With Vite and webpack, `import { convert } from "kotsubu"` gives the same functions in a web page.

## Choose the formats

A Worker contains every module that it imports, used or not. Two entries have the formats that many apps need:

| Import | Reads, and BMP | Writes |
| --- | --- | --- |
| `kotsubu/webp` | JPEG, PNG, GIF, WebP | WebP |
| `kotsubu/avif` | JPEG, PNG, WebP | AVIF, which is the default there |

For other formats, `createKotsubu` from `kotsubu/custom` takes an
array of parts, and returns `{ convert, optimize, metadata, warmUp }` for their formats. Each part has an import of its
own, because Wrangler uploads all modules that a file names, even if your code ignores them:

```ts
import { createKotsubu } from "kotsubu/custom";
import jpeg from "kotsubu/read/jpeg";
import png from "kotsubu/read/png";
import webp from "kotsubu/write/webp";

export const { convert, warmUp } = createKotsubu([jpeg, png, webp]);
```

| Part | After gzip | Also needs |
| --- | ---: | --- |
| `kotsubu/custom`, always there, reads BMP files | 92 KB | |
| `kotsubu/read/jpeg` | 55 KB | |
| `kotsubu/read/png`, with animated PNG files | 25 KB | |
| `kotsubu/read/gif` | 25 KB | |
| `kotsubu/read/webp` | 45 KB | |
| `kotsubu/read/tiff` | 35 KB | `read/jpeg` or `read/webp` for files with such data inside |
| `kotsubu/read/svg` | 115 KB | The readers for pictures inside of a drawing |
| `kotsubu/read/avif`, with animations | 156 KB | |
| `kotsubu/read/heic` | 64 KB | |
| `kotsubu/write/webp` | 125 KB | |
| `kotsubu/write/jpeg`, also for [repacking](#repacked-jpeg-files) | 40 KB | `read/jpeg` for repacking |
| `kotsubu/write/png` | 33 KB | `write/webp` for animated PNG files |
| `kotsubu/write/avif` | 153 KB | |

- The files are the same as those of the other entries, byte for byte.
- If a part is missing, the error is `UNSUPPORTED_FORMAT`. Most of its messages name the part.
- The default output is WebP. Without `write/webp`, it is the first of AVIF, JPEG and PNG that has a writer. TypeScript knows
  that, and only accepts the formats of your writers.
- `metadata` also needs a writer, and `write/webp` for the metadata of an animation.
- In Node.js, the parts work in the same way. There, they only save memory.

## Formats

| Input | Lite | Full | Behavior |
| --- | :---: | :---: | --- |
| JPEG | Yes | Yes | Handles baseline, progressive, lossless, grayscale and CMYK, with EXIF orientation. Raster output uses 8-bit channels. |
| PNG | Yes | Yes | Includes palettes, color keys, alpha and grayscale. Raster output uses 8-bit channels. |
| GIF | Yes | Yes | Composites subframes and handles disposal, timing and loop count. |
| WebP | Yes | Yes | Still and animated. |
| TIFF | Yes | Yes | Reads only the first picture of a file. In a DNG file from a camera or phone, that is often a small preview. |
| APNG | Yes | Yes | Identified as `png`. Multiple frames stay animated. |
| BMP | Yes | Yes | Decoded to an 8-bit pixel buffer. |
| SVG | Yes | Yes | Static content only. [See what is drawn](#svg). |
| AVIF | — | Yes | Still images and sequences within the decoder limits. |
| HEIC | — | Yes | The main picture, also if it is made of cells or of several pictures on top of each other. Samples with up to 12 bits. No HEIC encoder. |

**Animations.** WebP is the default for them. PNG results are APNG files then, and
AVIF results are image sequences. JPEG cannot hold an animation, so
`convert` reports an error, unless you only want [one frame](#one-frame-of-an-animation). **At each moment, the result shows the picture that the source has then,** but it can
have fewer frames: if nothing changes on the screen, the frame before stays longer instead. That is also so
if a change is too small for the quality to keep it. Frames of up to 10 ms always stay, because browsers show them for longer, and so
do the first two. The times at which frames end
are rounded to whole milliseconds, so these errors don't add up. A frame lasts at
most 16,777,215 ms, about 4 hours and 39 minutes, and at least one millisecond in
AVIF. PNG rounds the time of each frame above 65 seconds to 10 ms or more. This can
change the time of the whole animation. WebP plays an animation at most 65,535
times, or forever.

**Transparent AVIF animations look wrong on older iPhones and Macs.** There, Safari shows colors where nothing should be, also in files that libavif
made. This is [a known fault below Safari](https://bugs.webkit.org/show_bug.cgi?id=275906), so the version of the system decides. It's still there in iOS 18.5 and 26.2, and in
macOS 15.8.3 with Safari 27.2. In iOS 26.5 and macOS 26.7.3, it's gone. Still pictures and opaque animations are fine everywhere. If your visitors may
have such a system, use WebP or [`format: "auto"`](#the-smallest-format) for transparent animations.

**iOS 18.5 repeats an AVIF animation that should play once.** We saw this in the simulator, also with a file that FFmpeg made. In iOS 26.2,
and in Safari 27.2 on macOS 15, it stops at the last frame.

**On slow devices, Safari can play long WebP and AVIF animations too slowly,** also those of libwebp and libaom. It needs more time for each frame, the more frames
there are before it. We saw this with Safari 27.2 on a virtual Mac, which is far slower than a real one: a recording of a screen with 602 frames, 1000 pixels
wide, should take 12 seconds. It took 13 as a GIF file, 79 as WebP and 109 as AVIF. By [a report about Safari](https://bugs.webkit.org/show_bug.cgi?id=285487), a real Mac is at least 17 times
as fast as this one. Of the five heaviest AVIF animations that we tried, only one would be late there, by 8 %. We haven't measured iPhones. If each frame
has to be in time everywhere, keep a long GIF file as it is.

**JPEG.** `"baseline-jpeg"` always gives a baseline file with one scan, which the simplest
decoders can read. With `"jpeg"`, files with more than 10,000 pixels are progressive, and
up to Q80 only those with more than 16,384 (128 × 128). That is usually smaller. Below, one
scan is smaller, so these are baseline files, too. Both report `"jpeg"`, and put
transparent pictures on white. JPEG always has losses, also at Q100.

In progressive files below Q97, `effort` decides if the last bits of brightness are sent apart.
These bits don't change the pixels. They make photos about 1 % smaller, but take 3 to 5 % more
time. `"small"` always does it, `"fast"` never, and `"balanced"` up to 409,600 pixels
(640 × 640). Screenshots and drawings are often a bit smaller without it.

`"fast"` can also change the pixels. Pictures that get smaller are usually made with a shorter
filter. With `colors: "fine"`, a JPEG file of the same size as its JPEG source can have slightly
different colors, if the source has one color for 2 × 2 pixels.

To write JPEG files even faster from Q90 on, also set `colors: "simple"`. At Q90 and widths of
360 to 1000 pixels, photos then take 15 to 30 % less time and about 10 % fewer bytes, but lose
fine details of the colors. Screenshots and drawings get as much smaller, but hardly take less time.

Most JPEG photos have one color for 2 × 2 pixels. If such a file becomes a JPEG file of the same
size, it keeps that at every quality, unless you set `colors: "fine"`. More colors would only take
bytes, because the source doesn't have them.

With `"jpeg"`, a picture without any color becomes a grayscale JPEG file if that is
shorter. It shows exactly the same, but some programs treat such files in another way:
Pillow opens them in mode `L` instead of `RGB`, and getRGB() of Java's ImageIO returns
pixels that are too bright, an old bug of Java. If this could be a problem, use
`"baseline-jpeg"`, whose files always have three components.

**PNG** has no losses, and ignores `quality`. `effort` decides how long it looks for a short way to
write the pixels:

- With `"fast"`, drawings, icons and photos take about 15 % less time, and screenshots 7 to 10 %.
  Files are usually 2 to 4 % larger, and up to 25 % if noise repeats itself. Photos and
  JPEG files that get smaller are usually made with a shorter filter, so they have slightly different pixels.
- With `"small"`, drawings are 2 to 4 % smaller, and take 40 to 70 % more time. No still picture gets a larger
  file than with `"balanced"`. Only those with up to 256 colors and more than about 66,000
  pixels change. With up to 16 colors, it takes about 130,000 pixels, and with up to 4, about 260,000.
- In animations, `"fast"` takes 8 to 13 % less time, and files are 1 to 4 % larger. With `"small"`, each
  frame gets as much time as a still picture: screen recordings are 1 to 9 % smaller, and take 35 to 100 %
  more time. Small animations like stickers take 2 to 3 times as long, and some 6 times. A few files get
  larger, by 0.2 % at most in our tests.

**WebP** can store a picture without losses, or with losses, which is usually smaller for photos.
`lossless` decides:

- **`true`:** a file has exactly the pixels of the resized picture, in each frame and at any quality.
- **`"auto"`** does the same at Q100. Below, Kotsubu looks for the smallest of three kinds of
  files for a still picture:
  1. A lossless one. It's also taken if it needs about as few bytes as a lossy one.
  2. A lossless one with fewer colors, which is usual for drawings, and for many screenshots and stamps: rare colors at
     edges become similar ones of the same picture. No red, green or blue moves by more than 6 of
     255 levels, as seen against the same background. Without `quality`, or with `"auto"`, it's up to 16 if at most 256
     colors are left: a lossy file with the same goal changes such edges far more. The stored color of a nearly
     transparent pixel can move further. At edges, the opacity of a half-transparent pixel can also move, by up to 8 of 255 levels, but
     not in soft shadows, except for their last pixels, next to fully transparent ones. Fully opaque and fully transparent pixels stay as they are. Edges are sharper than in a lossy file.
  3. A lossy one, which is usual for photos. The opacity of half-transparent pixels can move as in the second kind, but soft shadows stay as they are.

  Kotsubu often estimates the sizes instead of making all files. So another kind would
  sometimes be smaller. It also estimates the time: near the end of [what a conversion should take](#how-long-a-conversion-should-take),
  it tries fewer files.
- **`false`:** a still picture gets a lossy file, also at Q100. Only if there is too little memory
  for that, it becomes lossless.

An animation can have both kinds of frames, unless all have to be lossless. That is also so with
`false`, and all frames can be lossless if that is smaller. Small differences to the frame before can
be left out, also if a frame itself is stored without losses.

With `effort: "fast"`, photos and JPEG files that get smaller are usually made with a shorter filter.
So the pixels of a lossless file can be slightly different. `"balanced"` and `"small"` give the same ones.

With `effort: "small"`, each frame of a lossless animation is searched like a still picture. Screen
recordings then take 12 % fewer bytes in their own size and 4 to 5 % fewer at a width of 360 pixels, but
1.6 to 2.4 times as much time. Without a resize, `"fast"` doesn't change these animations: the usual way
is the fastest already.

"Without losses" is about the resized pixels with 8 bits for each channel. Resizing
and a change of the format before that can still lose details. The color of a fully
transparent pixel isn't kept.

**AVIF.** Still pictures where many pixels are the same as the next one count as drawn: screenshots, logos and
charts. They get other settings than photos, which make their files smaller. Photos on a white ground stay photos.
If all pixels at the edge of a still picture have the same color, such as those of a product on white, they keep it, so that no box
shows on a page with this color. White and black usually stay exactly the same, unless something else is less than 16 pixels away. Other colors are rounded, as everywhere.

With `effort: "fast"`, the encoder doesn't look for slanted lines that go on from one block into
the next, and codes each block in the way that seems best at first. Files of photos are then about 4 % larger, those of screenshots
15 to 20 % and those of drawings 40 to 60 %. Pictures that get smaller also have the shorter
filter. With `"small"`, it searches for the smallest file: it codes each part of a still picture with blocks of all shapes,
such as squares, halves and stripes, each in many ways, and keeps what costs the fewest bits for its errors. Photos are then about 10 % smaller, screenshots 14 to 18 %
and drawings 17 to 21 %. This takes 12 to 25 times as long. If [`cpuMs`](#how-long-a-conversion-should-take) has too little time for that, it only codes many areas twice,
with one large block and with four small ones, and tries more ways for each small block. Files are then 4 to 7 % smaller, and take 2 to 3.3 times as long.
At Q100, all pixels stay exact, and the search isn't used. The transparency of an animation always stays exact, too.

Each part of an animation can move on its own: people, leaves, or a window over another one. A block of 8, 16, 32 or 64 pixels
then tells how far it went since the last frame, in quarters of a pixel. By default, the encoder only looks for that where much changed, and pauses for some
frames if it finds little. With `effort: "small"`, it looks everywhere, and farther away. Files are then 3 to 5 % smaller again at the same look, one of 20
by more than 10 %, and a few get up to 4 % larger. It takes about 1.3 times as long as the default, and at most twice. To stay below the
30 s of the paid plan, this doesn't happen if [all frames count
together](#limits-for-results) with more than 268,435,456 pixels before or 67,108,864 after resizing. Then the file is that of `effort: "balanced"`.
With `"fast"`, only the whole picture can move.

**Colors.** Lossy WebP files store the brightness of each pixel, but only one color for 2 × 2
pixels. JPEG files can have the color of each pixel, too, which makes colored edges cleaner,
and the file larger. `colors` decides that for JPEG and AVIF files, and how a GIF animation becomes WebP:

| Value | JPEG | AVIF | GIF animations as WebP |
| --- | --- | --- | --- |
| `"auto"` | The color of each pixel from Q90 on, and without `quality` where [a picture needs it](#one-look-for-all-pictures), unless the source is a JPEG file with one color for 2 × 2 pixels and keeps its size | The color of each pixel, but for JPEG photos only from Q75 on | Below Q90 the fast way, up to Q94 only if the first frames are small with it. Files with few colors take the other one |
| `"simple"` | One color for 2 × 2 pixels, at every quality | One color for 2 × 2 pixels below Q100 | Nearly always the fast way, if the animation also gets smaller |
| `"fine"` | The color of each pixel, at every quality | The color of each pixel, at every quality | Keeps thin colored lines better, such as a red frame around a button |

`"fine"` also has an effect on other pictures that become WebP files:

- Photos with very strong colors take longer and keep them better.
- For still pictures with up to 64 colors, or 255 in SVG files, Kotsubu also tries a lossless file
  below Q90. It rarely takes this file if `"auto"` makes a lossy one.
- Animated WebP and PNG files with up to 64 colors in the first frame usually become lossless in all
  frames below Q90, too, and not only from Q90 on.

The last two don't happen with `lossless: false`.

### One look for all pictures

The same number means something else for each picture: at Q80, a blue sky looks perfect, and a photo of grass has
lost details that one sees. So without a number, or with `quality: "auto"`, each picture gets its own quality, and none should
look bad. Kotsubu looks at about 100 to 200 squares of
16 × 16 pixels, and guesses how well the picture hides losses. That happens for still WebP files, which get between Q50 and Q88,
for still AVIF files, which get between Q55 and Q80, or from Q45 on for drawings and screenshots, and for JPEG files, which get between
Q60 and Q88. With `effort: "small"`, AVIF files get a quality that is up to 3 lower, because they look as good with it. Animations start with the quality that their first frame needs: WebP between Q50 and Q88, and AVIF between Q55 and Q73. If
much has changed later and a frame needs more, the rest gets a higher one, but never a lower one. Pictures with less than 16 of these squares get Q80 as WebP, Q75 as JPEG
and Q69 as AVIF.

A JPEG file usually has one color for 2 × 2 pixels. If a picture from a PNG, SVG, GIF, BMP or lossless WebP file wouldn't look good with that at
Q76, its file gets the color of each pixel, for example for thin red lines. Pictures from all other files only get it if Q82 isn't enough, because most of them have
lost some of their colors already. With `colors: "simple"` or `"fine"`, the colors stay as you say, and only the quality follows
the picture. JPEG files as sources nearly always keep one color for 2 × 2 pixels.

The goal is 75 points of [SSIMULACRA2](https://github.com/cloudinary/ssimulacra2). The guess is about 3 points off, so
some files look worse than that. All WebP files together had these sizes compared with Q80. Behind them is how many had less than 71 points,
and how many would have at Q80:

| Public pictures | WebP | Below 71 points |
| --- | ---: | ---: |
| 200 photos, 360 pixels | -17 % | 2.0 % (0.0 %) |
| 488 others, 360 pixels | -21 % | 2.5 % (0.2 %) |
| 200 photos, 1000 pixels | -13 % | 3.5 % (1.0 %) |
| 488 others, 1000 pixels | -20 % | 2.3 % (0.2 %) |

For animations, these are the averages of the files, and up to 12 frames of each. WebP is compared with Q80, and AVIF with Q69. Later frames of a WebP
animation look a bit worse than the first one, because parts of them are left from earlier frames. So the goal there is 79 points for the frames that
Kotsubu looks at:

| Public animations | Bytes | Frames below 71 points |
| --- | ---: | ---: |
| WebP: 238, 360 pixels | -12 % | 5.5 % (5.1 %) |
| 160, 1000 pixels | -8 % | 6.7 % (8.3 %) |
| AVIF: 236, 360 pixels | -20 % | 0.2 % (0.0 %) |
| 118, 1000 pixels | -22 % | 0.9 % (1.0 %) |

The same for AVIF, compared with Q69. We fitted the formula ten times, each time without a tenth of the pictures, and counted only these:

| Public pictures | AVIF | Below 71 points |
| --- | ---: | ---: |
| 443 photos, 360 pixels | -8 % | 1.4 % (1.4 %) |
| 770 others, 360 pixels | -16 % | 0.8 % (0.4 %) |
| 423 photos, 1000 pixels | -5 % | 0.7 % (1.9 %) |
| 604 others, 1000 pixels | -14 % | 0.7 % (0.3 %) |

And for JPEG, compared with Q75, counted in the same way, but in five turns:

| Public pictures | JPEG | Below 71 points |
| --- | ---: | ---: |
| 443 photos, 360 pixels | -1 % | 1.1 % (3.6 %) |
| 770 others, 360 pixels | -6 % | 2.1 % (2.2 %) |
| 423 photos, 1000 pixels | -1 % | 0.7 % (3.3 %) |
| 604 others, 1000 pixels | -8 % | 2.2 % (1.7 %) |

WebP has one color for 2 × 2 pixels, and so do most JPEG files. So a few pictures with very fine patterns of strong colors look
worse than the guess says. For these, use `lossless: true` or AVIF.

Looking at a picture takes about 0.1 ms, and Kotsubu looks at most 12 times at an animation.

### Cut to a shape

A banner, or a list of tiles, needs pictures of one shape. With `fit: "cover"`, the picture fills `width` and `height`, and what is too much at two of its sides is cut off:

```js
await convert(input, { width: 1200, height: 400, fit: "cover", position: { y: 0.3 } });
```

**`position` says which part stays.** It means the same as `object-position` in CSS: 0 keeps the left or upper end, 1 the other one, and 0.5 the middle. `{ x: 0.3, y: 0.5 }` puts the point at 30 %
of the width of the picture at 30 % of the width of the result. So if you know where the face is, take that place, and it's always in the result.

**If you don't know it, use `position: { y: 0.3 }` for photos of people, and for photos that can show anything.** Heads are rarely in the middle of a picture. Keep the middle for photos of
products. We marked by eye what matters in 112 public pictures, and then counted how often it was lost where something is cut off at the top and bottom: the eyes of people, or more than 30 % of anything else.

| Shape | What is there | Pictures | The middle | `y: 0.3` | `attention` of sharp |
| --- | --- | ---: | ---: | ---: | ---: |
| 16:9 | People | 41 | 14 | 1 | 16 |
| 16:9 | Things and landscapes | 53 | 0 | 3 | 5 |
| 16:9 | Screenshots | 10 | 1 | 0 | 1 |
| 3:1 | People | 42 | 29 | 3 | 29 |
| 3:1 | Things and landscapes | 55 | 3 | 7 | 13 |
| 3:1 | Screenshots | 14 | 2 | 0 | 1 |

`attention` looks for the most interesting part by itself. It did worse than one fixed place, so Kotsubu doesn't look at the picture. Most of these people are in portraits. For squares and for 3:4, the place hardly matters.

- **It's faster, and files are smaller.** Most of what is cut off isn't read or made smaller first. For 24 public landscape photos with a width of 1200 pixels, 1200 × 400 takes 36 % less time than the whole
  picture, and all files together have 47 % fewer bytes.
- **Nothing grows here, either.** A picture with fewer pixels than `width` × `height` only gets their shape. An SVG file with only a `viewBox` can, as without `fit`.
- The cut is at a whole pixel of the source, so the shape can differ by less than one of them.
- It works for animations, for turned photos, where `x` and `y` are those of the picture as one sees it, and with `dpr`, which then makes both sides as many times longer. If one of them would
  get more than 8192 pixels, both grow less.
- `optimize` only returns the original or a repacked JPEG file if nothing has to be cut off. It can't cut a vector, so `format: "svg"` is an `INVALID_OPTIONS` error with `fit: "cover"`.
- Damage in a part that is cut off may stay unnoticed.

### Dense screens

Phones and most laptops have two or three pixels in the width of one CSS pixel. So a picture with a width of 360 CSS pixels needs 720 or 1080 pixels to look sharp there, but
each of its errors is so small that hardly anybody sees it. Say how dense the screen is, and the file only gets what one sees:

```js
await convert(input, { width: 360, dpr: 2, accept: request.headers.get("Accept") });
```

- `width` and `height` are CSS pixels, and the result has `dpr` times as many: up to 720 here, and 8192 at most.
- Without `quality`, or with `"auto"`, the quality follows from the picture as somebody sees it on such a screen. A number for `quality` stays as it is, and so do PNG files and
  files without losses. For now, animations get the larger size, but not a lower quality.
- If the source has fewer pixels than that, it doesn't grow. Then the screen counts as less dense: with 540 pixels for `width: 360`, that is 1.5.
- Without `width` and `height`, the result has all pixels of the source, and is meant to be shown at its width divided by `dpr`.
- Don't use it for pictures that people enlarge, such as maps, or photos in a viewer. There, they see what is missing.

This is how much smaller the files get, compared with the same number of pixels without `dpr`. We didn't use these public pictures to find the formula. With `dpr: 2`, they are shown at up
to 200, 360 and 720 CSS pixels, and with `dpr: 3` at 360:

| All files together, `dpr: 2` and then `dpr: 3` | With `accept` | WebP | AVIF | JPEG |
| --- | ---: | ---: | ---: | ---: |
| Photos: 452, 119 | -52 %, -67 % | -43 %, -59 % | -52 %, -67 % | -51 %, -64 % |
| Scans and comics: 132, 41 | -47 %, -63 % | -35 %, -50 % | -47 %, -63 % | -45 %, -58 % |
| Screenshots and charts: 401, 91 | -19 %, -14 % | -24 %, -23 % | -18 %, -13 % | -32 %, -30 % |
| Drawings: 349, 101 | -8 %, -8 % | -10 %, -12 % | -11 %, -11 % | -26 %, -26 % |

Drawings often become WebP files without losses, which stay the same. Of 1,334 results with `dpr: 2`, 4 are larger with `accept`, by up to 14 bytes. As AVIF, 20 are,
by up to 101 bytes, nearly all of them small drawings. Going by what one sees on such a screen, 1.9 % of those with `accept` have less than 71 points, and the worst one has 63.9. A conversion takes
about as long as without `dpr`, or less: with `accept`, 0.6 ms less on average for 52 pictures on an EPYC 9V74.

The goal is 75 points of SSIMULACRA2 again, but for both pictures after they have been made smaller by `dpr`<sup>0.8</sup>, which is 1.74 for 2 and 2.41 for 3. It isn't all of
`dpr`, because people hold such screens closer. The points don't see two things: skin without its structure, and shadows around letters. We looked at both, so photos get at least Q16 as WebP,
Q25 as AVIF and Q20 as JPEG. Pictures with much flat ground, such as screenshots and drawings, get at least Q27, Q40 and Q40.

**The quality of JPEG files** goes from 1 to 100, as in libjpeg, but our tables for it
are different. So the same number doesn't give the same file as another program.
Below Q100, small details can be missing.

We compared our files with those of mozjpeg, for 418 public pictures with a width of 360
pixels. Both writers got the same reduced pixels, and [sharp](https://sharp.pixelplumbing.com/)
0.35.5 ran mozjpeg. At the same SSIMULACRA2 score, from Q40 to Q94, ours are 4 % smaller for
photos, 3 % for large photos, 11 % for screenshots and 10 % for drawings (medians).

At the same number, our files are larger than those of mozjpeg, and look better. At Q80,
all files of a kind together are 10 to 19 % larger, and score 2 to 5 points higher. So
compare files at the same visual quality, and not at the same number. If you come from
mozjpeg, you can use a lower number. These get the same score as its Q80:

| Source | In the median | For 8 of 10 pictures |
| --- | --- | --- |
| Photos | Q75 | Q70 to Q77 |
| Large photos | Q76 | Q73 to Q79 |
| Screenshots | Q65 | Q40 or lower to Q73 |
| Drawings | Q61 | Q40 or lower to Q73 |

**Color profiles.** RGB profiles up to 256 KiB from JPEG, PNG, WebP, TIFF, AVIF and HEIC files stay
attached to all results except for APNG. A profile with a broken header
is left out. Kotsubu never applies a profile to the pixels.

Most profiles become short, with less than 400 bytes. The primary colors stay exactly the same, and no sample means something else by more
than a quarter of one of 255 levels. macOS adds a profile of the screen to each screenshot, with 3 to 4 KB. Nearly all of them
are facts about the screen, and a long table for a simple curve. Texts such as the name aren't kept.

AVIF files have numbers for the colors of Display P3, which photos of phones often have, and of BT.2020. If a profile says the
same, the file has such numbers in its place, which take no extra bytes. Only at Q100, it has the profile, because FFmpeg would
show wrong colors otherwise. AVIF and HEIC sources can have such numbers, too. Those with a high dynamic range
(PQ or HLG) are still ignored, so their colors look pale.

A profile that says the same as sRGB is left out, too, because browsers show pictures without
one as sRGB. The profile of most cameras and programs takes 0.5 to 25 KB, often more than a
tenth of a small photo. Only its primary colors and curves count, not its name: for all colors,
no channel may differ by more than 1 of 255 levels from sRGB. Adobe RGB, and also a
profile with sRGB in its name and a gamma of 2.2 stay as they are. So does every profile
with tables of colors or with a tag that Kotsubu doesn't know.

Floating-point numbers in a TIFF file go from 0 for black to 1 for white, and count as sRGB
like all other samples. Some programs, such as sharp, take RGB without a profile as linear
light instead, which looks brighter.

**Background.** Animations start with a transparent canvas. A WebP file can name a
background color, but browsers ignore it, and Kotsubu doesn't draw it. In results, it's
always transparent.

These kinds of files are not supported, among others:

- JPEG with two components, with more than four, or without its height in the header.
- GIF without an image.
- TIFF with signed numbers, with integers of 12, 14, 24 or 32 bits, with
  floating-point numbers of 24 or 64 bits, or with ZSTD, LZMA, LERC or JBIG
  compression. Also a few files with JPEG data of the old kind, if the distance of its restart
  markers doesn't fit the tiles or strips.
- BMP from OS/2 2.x, from Windows CE with 2 bits per pixel, or with RLE24, JPEG
  or PNG data.
- HEIF with other codecs than HEVC and AV1.

### SVG

Kotsubu draws the static parts of SVG 1.1 and some of SVG 2: shapes, text,
gradients, patterns, clips, masks, markers, filters, style sheets, and PNG, JPEG,
GIF and WebP files that are embedded as data URLs.

- All text gets the same built-in font, Abel. If a visible text has a letter
  that this font doesn't have, `convert` fails with `UNSUPPORTED_FORMAT`, and
  `optimize` can only return a vector.
- Nothing is loaded from other files. Scripts, animations of the drawing,
  `foreignObject` and SVG files inside of SVG files are left out, also in an
  optimized SVG.
- An animated GIF, PNG or WebP file that is embedded stays an animation in an
  optimized SVG, so it can still move in a browser. Pixels show its first frame.
  `optimize()` may choose pixels, which don't move, unless you ask for
  `format: "svg"`.

A kept or optimized SVG remains a document. **Never use Kotsubu as a sanitizer or
insert returned markup into a page.** Prefer forced raster output for
untrusted uploads.

### Resource bounds

A file can have 32 MiB. With `convert`, a JPEG file can have 256 MiB, because it never has to be in memory as a whole. That is so in all entries, and for `serve()` with `cloudflare()` or `threads()`, but not for progressive files,
with [`colors: "fine"`](#options), or for results above 4 megapixels. These can have 32 MiB, too.
Each side of a JPEG, HEIC, PNG, TIFF or AVIF picture can have 16384 pixels, and 16368 in a WebP file. In all other files and in
animations it's 8192. Up to 8 MiB and 8192 pixels, the guarantees below hold. A larger file is tried, and `convert` reports `LIMIT_EXCEEDED` if it needs too much
memory. BMP files and animated PNG files can only have 8 MiB. The table is about the
number of pixels in the source. For an animation, that is the size of its canvas.

- The first number is the guaranteed limit. Up to there, a valid file should convert if
  it also keeps to the limits below the table, and to those of the
  [result](#limits-for-results).
- Up to the second number, it depends on how much memory the image needs.
- Above that, `convert` reports `LIMIT_EXCEEDED`. `optimize` can return the original.

[Read how we know](correctness.md#memory) that the memory is enough, and what we
assume for that.

| Source | Enough memory up to | Can convert up to |
| --- | --- | --- |
| JPEG | 52,428,800 | 209,715,200 |
| JPEG with more than 128 scans | 2,097,152 | 209,715,200 |
| PNG | 12,000,000 | 52,428,800 |
| WebP with a single frame | 12,000,000 | 52,428,800 |
| GIF with a single frame | 12,000,000 | 12,000,000 |
| Animated GIF | 2,097,152 | 12,000,000 |
| Animated WebP | 2,097,152 | 6,000,000 |
| APNG | 2,097,152 | 2,097,152 |
| TIFF | 2,097,152 | 52,428,800 |
| BMP | 4,194,304 | 4,194,304 |
| AVIF | 4,194,304 (measured) | 52,428,800 |
| Animated AVIF | 750,000 (measured) | 4,194,304 |
| HEIC | 52,428,800 (measured) | 209,715,200 |
| SVG | No guarantee | A result of 2,097,152 |

For AVIF and HEIC, the first number comes from measurements and not from a proof. An APNG
file with a single frame counts as a PNG file, unless it has another picture for
programs that don't know APNG.

- A JPEG file with more than 52,428,800 pixels, or with a side above 8192, needs a result with
  at most half of its width and height, or of those of the part that stays with `fit: "cover"`. Lossless JPEG files can't have so many.
- The rows of most PNG, WebP and TIFF files are reduced one after the other, so they need little memory. These files need more, because the
  picture has to be there as a whole: interlaced PNG files, lossless WebP files that refer to rows far above, and a few
  kinds of TIFF files. An interlaced PNG file with 24 million pixels still fits.
- If a side has more than 8192 pixels, a result with a single pixel there can be refused. TIFF files with JPEG data follow the rule for JPEG files, and some of them can only have 8192.
- The first number for TIFF is for files with up to 65,536 strips or tiles. Each one can
  have 2,097,152 pixels, sides up to 8192 and 16 bytes per pixel. JPEG data with
  separate strips or tiles for each sample isn't included. If strips or tiles share
  their data, their compressed sizes are added up. More than 1 MiB plus four times the
  size of the file is refused. Shared JPEG tables with more than 4,096 bytes count for
  each strip or tile.
- Lossless WebP pictures can have different tables for different parts of a picture,
  called groups of prefix codes. Up to 320 different groups in a picture are always fine.
  If a picture has more, count the different groups in each row of its tiles. No row can
  have more than 320. All rows of all such pictures in the file together can have 4096, and
  one more for each 1024 pixels. For that, multiply the size of the canvas with the number
  of frames, but take at most 67,108,864 pixels, also if the animation has more. All of this also applies to the lossless
  frames of an animation, and to compressed alpha in a lossy WebP file. TIFF files with
  WebP data have the same limit for all of their strips or tiles together.
- The first number for AVIF is for sides up to 4096.
- HEIC files with several pictures on top of each other can have 12,000,000 pixels. Above 6,000,000, they need a smaller result. If the
  transparency of a picture made of cells has another size than its colors, 4,194,304 pixels always fit. Cells can share their data, but
  their sizes together can't be more than 1 MiB plus four times the size of the file.
- In an animated AVIF file, each frame can refer to eight others, and all of them stay in memory. The first number
  is for frames with 12 bits, colors in full size and transparency. The usual ones, with 8 bits
  and one color for 2 × 2 pixels, always fit up to 2,000,000 pixels.
- SVG files can have 1 MiB. Each group with an effect and each filter needs as much
  memory as the part of the picture that it covers. Drawing also has a limit for the
  work, which most files stay far below. A file that needs more fails with
  `LIMIT_EXCEEDED`, but `optimize` can still return a vector.

### Limits for results

A result has limits too. Use `width` and `height` to stay below them.

| Result | Most pixels |
| --- | --- |
| WebP, JPEG, PNG | 6,000,000 |
| WebP with `lossless: true`, or with `"auto"` at Q100 | 2,400,000 |
| AVIF | 6,000,000, or 2,400,000 at Q100 |
| Animated AVIF | 2,400,000, or 500,000 from an AVIF animation |

An animation can have 2000 frames. All of them together can have 536,870,912 pixels
before and 134,217,728 after resizing. They count like this:

- The first frame counts with all pixels of the picture.
- Each later one counts with its rectangle, plus a sixteenth of the whole picture.
  This is the rectangle that the file gives for the frame, even if fewer pixels
  change.
- If the frame before is taken away again, the rectangle is the smallest one around
  both.
- No frame counts more than the whole picture. For an AVIF source, each one counts as a
  whole picture, and all of them can only have 67,108,864 pixels before resizing.

The result of an animation can have 12 MiB. For a larger one, `convert` reports
`LIMIT_EXCEEDED`.

**A long animation can take seconds.** The free plan of Cloudflare stops a Worker long before that, and your code can't catch this: it's no error of
`convert`. [How to refuse such files first](limits.md#long-animations)

For WebP, 12 MiB are always enough if all frames together have at most 3,000,000
pixels, where each frame counts as a whole picture.

These limits are for one conversion. They say nothing about the memory of the whole
process, or about several large conversions at the same time. A large image can also
take more CPU time than a Worker has. A result can be larger than the limit for
inputs, so check its size before you convert it again.

## Errors

The exported `KotsubuError` has a stable `code`. Messages are for diagnostics.
Network and stream failures can throw the original transport error.

| Code | Typical cause |
| --- | --- |
| `INVALID_INPUT` | Missing bytes, unsupported input type or locked stream |
| `INVALID_OPTIONS` | Typo, unknown output type, out-of-range number, or `lossless: true` for a format that can't keep it |
| `LIMIT_EXCEEDED` | Byte, dimension, frame or memory budget exceeded |
| `UNSUPPORTED_FORMAT` | Unknown signature, unavailable codec or unsupported representation |
| `UNSUPPORTED_CONVERSION` | A requested output cannot preserve the source |
| `DECODE_FAILED` | Malformed data or a decoder-specific rejection |
| `CODEC_ERROR` | Module initialization or codec execution failed |

A decoder may reject a variant before it can diagnose a specific resource
limit. Do not retry unknown input indefinitely.

If a file is damaged, you get an error or a picture that can look wrong, and
`optimize` can also return it as it is. [Tests](../test/leftovers.test.mjs) check that
nothing of an earlier picture gets into the result. Kotsubu does not look for damage
that it can read past, such as a wrong checksum in a PNG file, because this would
take time for all other files, too. If files can break on their way to you, compare a
checksum of the whole file first.

## Execution model

Wrangler resolves the `workerd` export and bundles [precompiled Wasm
modules](https://developers.cloudflare.com/workers/runtime-apis/webassembly/).
Node.js loads modules from the installed package on demand. The JS wrapper
is asynchronous. Image processing inside an instance is synchronous and
uses one thread. In Node.js and in browsers, there are [entries that use more](#threads).

Cloudflare can stop a request that exceeds its CPU limit in the middle of a
conversion. If the isolate then serves other requests, their conversions get a
new instance, so they do not depend on what the stopped one left in memory.

Conversions that start at the same time share one instance of each module.

A conversion that runs out of memory starts again, in a way
that needs less of it. This takes longer, and WebP files can become larger. It
mostly happens to large images that are hard to compress. If the memory isn't enough
for that either, `convert` reports `LIMIT_EXCEEDED`.

A conversion starts when all bytes of a stream are there, except for [large files that come slowly](#large-files-that-come-slowly), and the result is
complete when you get it. While a stream is slow, other requests can use the
same instance. A large file that is converted while it comes has its own one until then. For publicly reachable endpoints, set a request size policy, protect
the origin, limit concurrency and cache repeated results.
