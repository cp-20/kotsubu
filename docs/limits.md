# What fits into 10 ms

[API](api.md) · [Performance](../bench/README.md) · [What is
proven](correctness.md)

**With [`kotsubu/serve`](serve.md), you don't need to know this:** it makes large pictures on the free plan, too, because it
sends them to a [Durable Object](#large-pictures-on-the-free-plan). This page is for everybody who calls `convert` in a Worker.

Workers Free allows [10 ms of CPU
time](https://developers.cloudflare.com/workers/platform/limits/#cpu-time) for
each request, and stops a Worker that often needs more. By our estimate, 66 % of
the 1,649 public pictures of [the benchmark](https://cp-20.github.io/kotsubu/numbers.html) stay
within that when they become a WebP of at most 360 × 360 pixels, and
41 % with at most 1000 × 1000:

| Source | 360 × 360 | 1000 × 1000 | What decides |
| --- | --- | --- | --- |
| Photos as JPEG, up to 4 megapixels | 242 of 301 | 32 of 301 | The size of the file. For the small result, 233 of 241 up to 0.5 MB fit, 9 of 34 up to 1 MB, and none of the 26 larger ones |
| Camera photos as JPEG, from 8 megapixels on | 17 of 114 | 6 of 114 | The same: 15 of 16 up to 0.5 MB, 1 of 8 up to 1 MB, and 1 of the 90 larger ones |
| Photos as WebP | 43 of 100 | 16 of 100 | The same: 38 of 40 up to 50 KB, 5 of 28 up to 100 KB, and none of the 32 larger ones |
| Photos as AVIF, about 0.8 megapixels | 0 of 75 | 0 of 75 | All of them need more. The usual one takes 31 ms, and 44 ms for the large result |
| Scans and prints as JPEG | 41 of 86 | 9 of 86 | The size of the file: all 35 up to 0.5 MB, 6 of 23 up to 1 MB, and none of the 28 larger ones |
| Screenshots, mostly PNG | 274 of 334 | 219 of 334 | The pixels, and how much detail they have |
| Screenshots as lossless WebP | 49 of 60 | 33 of 60 | The same |
| Charts and icons, mostly PNG | 151 of 170 | 137 of 170 | The same |
| Drawings as SVG | 246 of 264 | 197 of 264 | What they draw. Of the 18 that don't fit, Kotsubu refuses 5, and only 4 have more than 600 KB |
| Recordings of screens as GIF | 21 of 105 | 15 of 105 | How many pixels change in all frames together |
| Small animations as GIF, WebP and PNG | 12 of 40 | 12 of 40 | The same |

A picture that Kotsubu refuses counts as one that doesn't fit. Photos as HEIC take longer than
10 ms, too. [Try one of yours](https://cp-20.github.io/kotsubu/#try) to see its time on your computer.

**These counts are an estimate.** Nobody measured these pictures on Cloudflare. Local workerd
converted them on a server with an AMD EPYC 9V74, a processor of many of Cloudflare's servers. We
multiply these times by 2, so a picture counts as fitting if it takes at most 5 ms there.

The factor comes from a trial on Cloudflare on 2026-12-28, with version 0.3.0 and nine of the pictures.
Most took 1.8 to 2.3 times as long as on that server. With 1.8, 70 % of the pictures would fit
into 10 ms with the small result, and with 2.3, 60 %. The factor can be further off, because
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
  80 %, and nothing can be transparent. `effort: "fast"` is no way to stay below 10 ms: it saves about
  6 %, and only about 2 % more of the pictures would fit with it.
  [Which option changes what](api.md#which-option-to-change)
- **Convert each picture once.** Put the result into a cache or a bucket, so
  that only the first request pays for it. The free plan accepts that a request
  sometimes takes too long.
- **Look at the size first.** A Worker can send the original, or a placeholder,
  for files that won't fit. The number of bytes is a good measure for photos.
- **Convert them in a Durable Object.** It has more time, also on the free
  plan. [`kotsubu/serve` does that for you](serve.md#cloudflare-workers).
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

## Large pictures on the free plan

[Cloudflare's
limits](https://developers.cloudflare.com/durable-objects/platform/limits/) give
a Durable Object 30 s of CPU time for each request, and don't name less for
Workers Free. [`kotsubu/cloudflare`](serve.md#cloudflare-workers) makes all pictures there. On 2027-01-01, we sent it 95 requests in Tokyo, with a free account. Every one got a
picture, and no Worker or object that we have a log of took too long. These are from 1,000 pixels and `accept`:

| Source | CPU time of the object | CPU time of the Worker |
| --- | --- | --- |
| Photo as JPEG, 0.5 MB | 23 and 74 ms | 1 to 3 ms |
| Photo as JPEG, 12 megapixels, 8.2 MB | 81 to 115 ms | 1 to 2 ms |
| Photo as AVIF, 0.8 megapixels | 103 and 140 ms | 2 ms |
| Screenshot as PNG, 0.1 MB | 21 to 72 ms | 2 to 6 ms |
| Recording as GIF, 5.7 MB, 93 frames | 406 to 812 ms | 1 to 2 ms |
| The slowest: a recording as GIF, 7.7 MB, 250 frames | 2.7 s | 4 ms |

- **Since version 0.17.0, an object makes a second, smaller AVIF file when nobody waits.** With 1,000 pixels, 350 public still pictures take 266 ms on average for that on an EPYC 9V74,
  and 1.04 s at most. Expect twice as much on Cloudflare. [How it works](serve.md#smaller-files-when-nobody-waits)
- **The Worker took 2 ms in the median, and 8 ms at most,** in the 71 logs that we have of Workers that sent a picture to an object. Some logs are missing.
  The size of the source doesn't matter: with up to 150 KB, it was 2.1 ms on average, and above 5 MB 1.9 ms.
- **Visitors waited for 0.33 s in the median,** and 9 of 10 for at most 1.1 s. These are 64 requests with 1,000 pixels, including the first
  ones, for which an object has to start. Once it runs, a photo often takes less than 0.1 s. With a cache, only the first visitor waits.
- **Two of the 95 requests took 5.8 s and 11 s. We don't know why.** The object needed less than 1 s of CPU time in the longer one. Both
  pictures took at most 1.2 s in four more tries each.
- **11 requests got the picture as it was.** All of them were within half a minute after the same upload of the Worker, when some of Cloudflare's servers didn't
  know it yet. We have no message of these errors.
- **Cloudflare only promises the cache for a domain of your own.** On `workers.dev`, pictures stayed there when we tried it on 2027-01-02, but don't count on it. [Workers Cache](serve.md#workers-cache) works on both.

**A photo with 200 megapixels became an AVIF file in 2.5 s, also on the free plan.** On 2027-01-02, we sent 12 more requests to the [Worker of the README](../README.md#in-a-cloudflare-worker) with version
0.16.0, one after another, from two minutes after the upload on. The sources were files that belong to the Worker, except for the last one:

| Source and width of the result | CPU time of the Worker | CPU time of the object | The visitor waited |
| --- | ---: | ---: | ---: |
| Photo, 0.5 MB, 800 pixels | 4 ms | 84 ms | 0.7 s |
| The same as WebP | 3 ms | 25 ms | 0.1 s |
| The same as AVIF again | 2 ms | 44 ms | 0.1 s |
| Photo of a phone, 48 megapixels, 17.9 MB, 800 pixels | 3 ms | 169 ms | 2.0 s |
| Another one, 22.3 MB, 1,600 pixels | 3 ms | 319 ms | 2.0 s |
| Photo of a phone, 50 megapixels, 13.2 MB, 1,600 pixels with `dpr: 2` | 3 ms | 241 ms | 1.5 s |
| Photo of a phone, 200 megapixels, 17.7 MB, 800 pixels | 2 ms | 178 ms | 2.5 s |
| The same with 1,600 pixels | 2 ms | 266 ms | 0.6 s |
| Screenshot as PNG, 3834 × 1882, 1,600 pixels | 2 ms | 95 ms | 0.7 s |
| Drawing as SVG, 800 pixels | 2 ms | 85 ms | 0.6 s |
| Recording as GIF, 7.8 MB, 250 frames, 800 pixels | 2 ms | 732 ms | 2.6 s |
| Photo of the sky, 39.7 MB: above the limit of 32 MiB that this version had, so it came back as it was | 2 ms | none | 0.8 s |

- **All 11 pictures are right:** they have exactly the same bytes as from Node.js. The file that was too large left one message in the log of the Worker.
- **Since version 0.19.0, most JPEG photos can have 256 MiB.** On the same day, we sent it a photo of 78 megapixels with 47.4 MB, and one of 200 megapixels with 58.2 MB, for 800 pixels. Each took 2 s to arrive.
  The visitors waited for 2.0 to 2.6 s, also if they asked for four at once. The Worker took at most 3 ms of CPU time, and the object 0.2 to 0.4 s for each. Both are public photos that we have made larger.
- **Large files take most of their time on the way.** The object worked for 0.3 to 0.5 s on a photo with 48 megapixels or more. The rest of up to 2.5 s is for starting an object and for
  bringing the file there. We didn't measure these two apart.
- **These are single requests,** so they say nothing about many visitors at once, or about rare delays like those below.

**The worst moment is the first one after an upload,** when nothing runs yet and many visitors come at once. So on 2027-01-02, we sent eight photos and screenshots at
once to six new Workers. Three had the code of version 0.16.0, which runs once while the Worker starts, and three the code before that change:

| Eight at once to a new Worker, 1,000 pixels | Before | Version 0.16.0 |
| --- | ---: | ---: |
| Pictures with a log of their Worker | 19 | 21 |
| CPU time of the Worker, on average | 4.2 ms | 3.0 ms |
| The median | 3 ms | 2 ms |
| The most | 9 ms | 7 ms |

- **None of these 40 took more than 10 ms, but 7 isn't far away.** One more has no log. The difference between both would be as large by chance in 3 of 100 such trials.
- **Most visitors waited for 0.6 to 1.1 s,** because each object needs about half a second to start for the first time. In 4 of the 41 answers, it took Cloudflare 4 to 9 s to start the object. The
  conversion itself was as fast as the others. Each data center has four objects, and each of them starts like this when the first picture for it comes.
- **2 of the 41 answers had the picture as it was.** Cloudflare said "internal error" for both calls of each, and not why. This was
  half a minute after the upload or sooner, like the 11 above. So the second try didn't always help, and such an answer only stays for a minute. [Version 0.18.0 asks another object then](#the-first-half-minute-of-a-new-worker). 7 more requests didn't even reach our Worker, and got
  the status 404 from Cloudflare.

[The free plan
includes](https://developers.cloudflare.com/durable-objects/platform/pricing/)
100,000 requests to objects and 13,000 GB-s each day. An object always counts
with 128 MB while it works, so that is about 28 hours. If a picture takes less than one second on average, the limit for
requests comes first. When one of both is over, objects fail until the next day, and visitors get the pictures as they are.

### The first half minute of a new Worker

**Cloudflare can't start every object of a Worker that has just been created.** The call fails with "internal error" after about half a second, and the same object fails again if somebody asks at once. Up to
version 0.17.0, `kotsubu/cloudflare` did just that. Now it asks another one. On 2027-01-02, we created new Workers, and sent eight visitors at once, 2 to 12 s after that:

| New Workers, 640 pixels | The same object again | Another object, as in 0.18.0 |
| --- | ---: | ---: |
| Visitors who reached the Worker | 101 | 99 |
| Their first object couldn't start | 19 | 14 |
| They got the picture as it was | 17 | 0 |

- **A Worker that exists already doesn't have this problem.** We uploaded three of them ten times each while they ran, and eight visitors came at once right after that, three times. All of them got their files, also if the same object was asked again.
- **Visitors of a new Worker can also get the status 404 or 500 from Cloudflare,** before any of our code runs. Kotsubu can't change that.
- **The next object also helps with a slow start.** Six times, an object hadn't started after 0.9 s, and the next one had, 0.3 s after it was asked. We don't know how long the first one would have needed. Starts of 4 to 9 s like those above
  are rare: of about 2,250 that we saw on that day, the longest took 1.3 s, and the median 0.25 s.
- **An object that has slept starts sooner,** in 0.01 to 0.08 s, after 15 s as well as after 15 minutes without any visitor. We tried that 22 times.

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
