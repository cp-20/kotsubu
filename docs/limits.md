# What fits into 10 ms

[API](api.md) · [Performance](../bench/README.md) · [What is
proven](correctness.md)

Workers Free allows [10 ms of CPU
time](https://developers.cloudflare.com/workers/platform/limits/#cpu-time) for
each request, and stops a Worker that often needs more. By our estimate, 67 % of
the 1,649 public pictures of [the benchmark](https://cp-20.github.io/kotsubu/numbers.html) stay
within that when they become a WebP of at most 360 × 360 pixels, and
42 % with at most 1000 × 1000:

| Source | 360 × 360 | 1000 × 1000 | What decides |
| --- | --- | --- | --- |
| Photos as JPEG, up to 4 megapixels | 244 of 301 | 32 of 301 | The size of the file. For the small result, 236 of 241 up to 0.5 MB fit, 8 of 34 up to 1 MB, and none of the 26 larger ones |
| Camera photos as JPEG, from 8 megapixels on | 18 of 114 | 7 of 114 | The same: 15 of 16 up to 0.5 MB, 3 of 8 up to 1 MB, and none of the 90 larger ones |
| Photos as WebP | 35 of 100 | 18 of 100 | The same: 33 of 40 up to 50 KB, 2 of 28 up to 100 KB, and none of the 32 larger ones |
| Photos as AVIF, about 0.8 megapixels | 0 of 75 | 0 of 75 | All of them need more. The usual one takes 30 ms, and 45 ms for the large result |
| Scans and prints as JPEG | 42 of 86 | 10 of 86 | The size of the file: 34 of 35 up to 0.5 MB, 8 of 23 up to 1 MB, and none of the 28 larger ones |
| Screenshots, mostly PNG | 274 of 334 | 221 of 334 | The pixels, and how much detail they have |
| Screenshots as lossless WebP | 48 of 60 | 33 of 60 | The same |
| Charts and icons, mostly PNG | 154 of 170 | 141 of 170 | The same |
| Drawings as SVG | 246 of 264 | 202 of 264 | What they draw. Of the 18 that don't fit, Kotsubu refuses 5, and only 4 have more than 600 KB |
| Recordings of screens as GIF | 25 of 105 | 15 of 105 | How many pixels change in all frames together |
| Small animations as GIF, WebP and PNG | 12 of 40 | 12 of 40 | The same |

A picture that Kotsubu refuses counts as one that doesn't fit. Photos as HEIC take longer than
10 ms, too. [Try one of yours](https://cp-20.github.io/kotsubu/#try) to see its time on your computer.

**These counts are an estimate.** Nobody measured these pictures on Cloudflare. Local workerd
converted them on a server with an AMD EPYC 9V74, a processor of many of Cloudflare's servers. We
multiply these times by 2, so a picture counts as fitting if it takes at most 5 ms there.

The factor comes from a trial on Cloudflare on 2026-12-28, with version 0.3.0 and nine of the pictures.
Most took 1.8 to 2.3 times as long as on that server. With 1.8, 71 % of the pictures would fit
into 10 ms with the small result, and with 2.3, 61 %. The factor can be further off, because
these were few pictures, and Cloudflare tells whole milliseconds. It only belongs to times of
the tool of the benchmark.

A Worker with more requests than our trial could be faster, because V8 only optimizes
functions that run often. But single requests can also take much longer
than usual: another trial had two over 10 ms, for pictures that take at most 4 ms on
the server. So look at the CPU times of your own Worker.

## What to do with the others

- **Ask for less.** A smaller `width` or `height` helps most. With at most 360 × 360 pixels,
  JPEG results usually take less time than WebP: about 10 % less for photos, 20 % for screenshots and
  35 % for drawings. But the files of photos are usually about 30 % larger and those of screenshots
  80 %, and nothing can be transparent. `effort: "fast"` is no way to stay below 10 ms: it saves 3 to
  5 %, and only about 2 % more of the pictures would fit with it.
  [Which option changes what](api.md#which-option-to-change)
- **Convert each picture once.** Put the result into a cache or a bucket, so
  that only the first request pays for it. The free plan accepts that a request
  sometimes takes too long.
- **Look at the size first.** A Worker can send the original, or a placeholder,
  for files that won't fit. The number of bytes is a good measure for photos.
- **Convert the others in a Durable Object.** It has more time, also on the free
  plan. The next section shows how.
- **Or use the paid plan.** It allows 30 s by default. Then tell Kotsubu with [`cpuMs`](api.md#how-long-a-conversion-should-take) that it has more time, for
  smaller files.

## Long animations

An animation can have 2000 frames, and [so many pixels](api.md#limits-for-results) that a conversion takes seconds. The slowest file that we could
make took 5 s as WebP and 10 s as AVIF on an AMD EPYC 9V74, so expect about 10 and 20 s on Cloudflare. That is below the 30 s of the paid plan, but far
above the free one. `effort: "small"` takes no longer, because AVIF animations with more than half of the pixels that they may have get the usual effort.

**When the time is over, Cloudflare stops the Worker, and `try` can't catch that.** The visitor gets an error page, and no line of your code
runs any more. If you can't use a Durable Object or the paid plan, refuse such a file before you convert it. `metadata()` says whether it's an
animation. It only reads the headers of the frames, which took 0.1 ms for most public animations, and 1 ms at most:

```js
import { convert, metadata } from "kotsubu";

const { frames, byteLength } = await metadata(input);
if (frames > 1 && byteLength > 200_000)
    return new Response("This animation is too large.", { status: 413 });
const { data, contentType } = await convert(input, { width: 360 });
```

- **For 10 ms, the bytes tell most.** Of 92 public recordings of screens as GIF, 11 of the 22 with up to 200,000 bytes fit as WebP with 360 pixels, and
  the other 11 need 10 to 15 ms. Of the 70 larger ones, 2 fit. This is an estimate like the one above.
- **If you have seconds, look at the pixels:** `frames * width * height`, with the `width` and `height` of the result from `metadata(input, { width: 360 })`.
  With up to 20,000,000, each of these recordings took at most 0.16 s on that server as WebP. AVIF takes 3 to 4 times as long.

## More time in a Durable Object

[Cloudflare's
limits](https://developers.cloudflare.com/durable-objects/platform/limits/) give
a Durable Object 30 s of CPU time for each request, and don't name less for
Workers Free. We tried it once with a free account and version 0.3.0, and all five
pictures came back:

| Source | CPU time of the object | CPU time of the Worker |
| --- | --- | --- |
| Photo as JPEG, 2.1 MB | 22 ms | 2 ms |
| Photo as JPEG, 5.4 MB | 29 ms | 5 ms |
| Animation as GIF, 0.8 MB | 74 ms | 1 ms |
| Animation as GIF, 4.5 MB | 83 ms | 5 ms |
| Photo as AVIF, 0.8 megapixels | 169 ms | 1 ms |

```js
import { DurableObject } from "cloudflare:workers";
import { convert, warmUp } from "kotsubu";

await warmUp();

export class Converter extends DurableObject {
    async convert(input) {
        const { data, contentType } = await convert(input, { format: "webp", width: 360 });
        return { data, contentType };
    }
}

export default {
    async fetch(request, env) {
        // An object converts one picture after another, so choose one of four.
        const object = env.CONVERTER.getByName("converter-" + Math.floor(Math.random() * 4));
        const { data, contentType } = await object.convert(await request.arrayBuffer());
        return new Response(data, { headers: { "Content-Type": contentType } });
    },
};
```

The configuration of the Worker needs the class. The free plan only has objects
with SQLite, although this one doesn't store anything:

```json
{
    "durable_objects": { "bindings": [{ "name": "CONVERTER", "class_name": "Converter" }] },
    "migrations": [{ "tag": "v1", "new_sqlite_classes": ["Converter"] }]
}
```

[The free plan
includes](https://developers.cloudflare.com/durable-objects/platform/pricing/)
100,000 requests to objects and 13,000 GB-s each day. An object always counts
with 128 MB while it works, so that is about 28 hours. After that, requests fail
until the next day. The Worker can still convert small photos itself, which
saves the way to the object.

## Why the rest isn't faster

We can't prove that it is impossible. For a problem like this, nobody knows how
to show that no program at all can be faster than a certain time. This is what
we know:

**Little can be skipped.** To get the [right result](correctness.md#a-correct-result),
a program has to look at each part of a file that can change it. That is nearly
everything, but not all: Kotsubu can leave out scans of a progressive JPEG file and
frequencies that the requested size doesn't need.

**Codes come one after another.** Where a code starts is only known when the one
before it has been read. In a lossy WebP file, even the meaning of the next bit
depends on all bits before it. Only in a JPEG file codes soon find their right
places again if a reader starts somewhere in the middle. Kotsubu uses that to
read at up to four places at once.

**A processor does a limited number of things at a time.** The table is about
the 40 pictures of the benchmark that take more than 10 ms with version 0.3.0 on a
laptop with a Ryzen 9 6900HS. It has the time that their instructions would take if the
processor (Zen 3) always did six things at once and never waited for a result or
for memory, with 15 cycles for each branch that it guesses wrong.

| Source | Pictures | Time | Without any waiting |
| --- | --- | --- | --- |
| Large photos as JPEG | 11 | 10 to 16 ms | 6 to 8 ms |
| Photos as WebP | 7 | 10 to 13 ms | 5 to 8 ms |
| Screenshots as PNG | 4 | 10 to 26 ms | 7 to 16 ms |
| Screenshots as WebP | 2 | 18 to 24 ms | 12 to 16 ms |
| Drawings as SVG | 2 | 11 to 13 ms | 6 ms |
| Animations as GIF | 14 | 10 to 182 ms | 7 to 118 ms |

Ten of these pictures wouldn't fit even then. For the other 30, the instructions
alone would. What they wait for are mostly results of the step before, which is
the chain of codes above. So with another idea, some of them could fit one day.
We have tried what we know: larger and smaller tables, more codes for each
look-up, more places at once, and doing two different things in turns. Most of
these made them slower, and the others gained a few percent.
