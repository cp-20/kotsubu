# What fits into 10 ms

[API](api.md) · [Performance](../bench/README.md) · [What is
proven](correctness.md)

Workers Free allows [10 ms of CPU
time](https://developers.cloudflare.com/workers/platform/limits/#cpu-time) for
each request, and stops a Worker that often needs more. By our estimate, 64 % of
the 879 public pictures of [the benchmark](https://cp-20.github.io/kotsubu/) stay
within that when they become a WebP of at most 360 × 360 pixels at quality 80, and
36 % with at most 1000 × 1000:

<!-- TODO(final): 64 %, 879 and 36 % above, and all numbers of this table. -->

| Source | 360 × 360 | 1000 × 1000 | What decides |
| --- | --- | --- | --- |
| Photos as JPEG, up to 4 megapixels | 136 of 161 | 14 of 161 | The size of the file. For the small result, 126 of 132 up to 0.5 MB fit, 10 of 23 up to 1 MB, and none of the 6 larger ones |
| Camera photos as JPEG, from 8 megapixels on | 22 of 83 | 7 of 83 | The same: 15 of 16 up to 0.5 MB, 6 of 17 up to 1 MB, and 1 of the 50 larger ones |
| Photos as WebP | 19 of 60 | 0 of 60 | The size of the file. Half of those that fit have less than 42 KB, and half of the others more than 91 KB |
| Photos as AVIF, about 0.8 megapixels | 0 of 60 | 0 of 60 | Nothing helps. They usually take about 200 ms |
| Scans and prints as JPEG | 9 of 30 | 1 of 30 | The size of the file. Those that fit have up to 0.3 MB |
| Screenshots, mostly PNG | 127 of 145 | 101 of 145 | The pixels, and how much detail they have |
| Screenshots as lossless WebP | 53 of 60 | 37 of 60 | The same |
| Charts and icons, mostly PNG | 51 of 60 | 46 of 60 | The same |
| Drawings as SVG | 114 of 120 | 88 of 120 | What they draw, and the size of the file. Three of the six that don't fit have more than 600 KB |
| Recordings of screens as GIF | 24 of 80 | 15 of 80 | How many pixels change in all frames together |
| Small animations as GIF, WebP and PNG | 7 of 20 | 7 of 20 | The same |

A picture that Kotsubu refuses counts as one that doesn't fit. Photos as HEIC take longer than
10 ms, too. [The page](https://cp-20.github.io/kotsubu/) estimates the time for a picture of yours.

**These counts are an estimate.** Nobody measured these pictures on Cloudflare. Local workerd
converted them on a server with an AMD EPYC 9V74, a processor of many of Cloudflare's servers. We
multiply these times by 2, so a picture counts as fitting if it takes at most 5 ms there.

<!-- TODO(final): the processor above, and 67 % and 58 % below. -->

The factor comes from a trial on Cloudflare on 2026-12-28, with version 0.3.0 and nine of the pictures.
Most took 1.8 to 2.3 times as long as on that server. With 1.8, 67 % of the pictures would fit
into 10 ms with the small result, and with 2.3, 58 %. The factor can be further off, because
these were few pictures, and Cloudflare tells whole milliseconds. It only belongs to times of
the tool of the benchmark.

A Worker with more requests than our trial could be faster, because V8 only optimizes
functions that run often. But single requests can also take much longer
than usual: another trial had two over 10 ms, for pictures that take at most 4 ms on
the server. So look at the CPU times of your own Worker.

## What to do with the others

- **Ask for less.** A smaller `width` or `height` helps most. At Q80 and at most 360 × 360 pixels,
  JPEG results take less time than WebP: 37 % less for drawings, and about 15 % for screenshots and
  photos. But the files of photos are 24 % larger and those of screenshots 71 %, and nothing can be
  transparent. `effort: "fast"` is no way to stay below 10 ms: it saves 1 to 3 %, and hardly any
  other picture would fit with it.
  [Which option changes what](api.md#which-option-to-change)
  <!-- TODO(final): all percentages of this point. -->
- **Convert each picture once.** Put the result into a cache or a bucket, so
  that only the first request pays for it. The free plan accepts that a request
  sometimes takes too long.
- **Look at the size first.** A Worker can send the original, or a placeholder,
  for files that won't fit. The number of bytes is a good measure for photos.
- **Convert the others in a Durable Object.** It has more time, also on the free
  plan. The next section shows how.
- **Or use the paid plan.** It allows 30 s by default.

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
