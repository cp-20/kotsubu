# What fits into 10 ms

[API](api.md) · [Performance](../bench/README.md) · [What is
proven](correctness.md)

Workers Free allows [10 ms of CPU
time](https://developers.cloudflare.com/workers/platform/limits/#cpu-time) for
each request, and stops a Worker that often needs more. 85% of the pictures in
[the benchmark](https://cp-20.github.io/kotsubu/) stay below that when they
become a WebP of at most 360 × 360 pixels:

| Source | Within 10 ms | What decides |
| --- | --- | --- |
| Photos as JPEG, about 0.8 megapixels | 120 of 120 | |
| Large photos as JPEG | 48 of 60 | The size of the file. All 40 up to 2 MB fit, and 8 of the 20 larger ones |
| Photos as WebP | 59 of 60 | The pixels and the size of the file. The largest ones here have 1 megapixel, and our estimate for the limit is 1.2 |
| Screenshots as PNG | 117 of 120 | The pixels, and how much detail they have |
| Screenshots as lossless WebP | 58 of 60 | The same |
| Drawings as SVG | 116 of 118 | The size of the file. The two others have more than 800 KB |
| Animations as GIF | 33 of 45 | How many pixels change in all frames together |
| Photos as AVIF | 0 of 60 | None fits, and HEIC is alike |

A larger result, or another format, takes longer. [The
page](https://cp-20.github.io/kotsubu/) estimates the time for a picture of
yours.

**Leave some room.** These are times in local workerd, on a server with an AMD
EPYC 9V74. On another one with an EPYC 7763, 39 of the large photos fit and 53
of the photos in WebP. On Cloudflare, single requests can take much longer than
usual. We sent pictures there that take at most 4 ms here, and stopped when a
second request needed more than 10 ms. With 0.2.0 and other pictures, 98% of 763
requests stayed below that. So look at the CPU times of your own Worker, too.

## What to do with the others

- **Convert each picture once.** Put the result into a cache or a bucket, so
  that only the first request pays for it. The free plan accepts that a request
  sometimes takes too long.
- **Look at the size first.** A Worker can send the original, or a placeholder,
  for files that won't fit. The number of bytes is a good measure for photos.
- **Use the paid plan** for long animations, AVIF and HEIC. It allows 30 s by
  default.

## Why the rest isn't faster

We can't prove that it is impossible. For a problem like this, nobody knows how
to show that no program at all can be faster than a certain time. This is what
we know:

**Nothing can be skipped.** A result has to be [right for every valid
file](correctness.md). So a program has to look at each part of a file that can
change the result. That is nearly everything, but not all: Kotsubu leaves out
the scans of a progressive JPEG file and the frequencies that the requested size
doesn't need.

**Codes come one after another.** Where a code starts is only known when the one
before it has been read. In a lossy WebP file, even the meaning of the next bit
depends on all bits before it. Only in a JPEG file codes soon find their right
places again if a reader starts somewhere in the middle. Kotsubu uses that to
read at up to four places at once.

**A processor does a limited number of things at a time.** The table is about
the 40 pictures of the benchmark that take more than 10 ms on a laptop with a
Ryzen 9 6900HS. It has the time that their instructions would take if the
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
