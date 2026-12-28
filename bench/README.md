# Benchmark

[Open the results](https://cp-20.github.io/kotsubu/)

How long does a conversion take, and how does that depend on the picture?
This benchmark makes a WebP of at most 360 × 360 pixels from 680 pictures,
with Kotsubu and with the latest version of
[wasm-image-optimization](https://www.npmjs.com/package/wasm-image-optimization).
It measures the CPU time that Cloudflare Workers limits, 10 ms for each
request on the free plan, and also the size of the results, how much they
differ from the source, and the memory.

## Run it

You need Linux, Node.js 24 and a [source build](../CONTRIBUTING.md).

```sh
npm run bench -- --smoke    # one picture of each group, about a minute
npm run bench -- --every=8  # every eighth picture, about ten minutes
npm run bench               # all of them, more than an hour
```

The first run downloads the pictures, which are 270 MB in total. The page is
`index.html` in `bench/local/smoke/`, `every8/` or `run/`, and works without
a network. If a run stops, the next one goes on with the first group that
isn't finished.

Everything runs on one CPU, so that nothing hides in another thread.
`taskset -c 3 npm run bench` chooses the CPU. Times are only comparable from
the same computer, without other work on it.

To compare two builds of Kotsubu, give the other ones a name and the folder
with their `node.mjs` and `worker.mjs`. The report prints how the times and
sizes differ, picture by picture.

```sh
taskset -c 3 node bench/measure.mjs --every=8 before=/path/to/dist
node bench/verify.mjs --every=8 && node bench/report.mjs --every=8
```

### How small the files are

```sh
node bench/fetch.mjs              # the pictures, if you don't have them yet
node bench/quality.mjs --every=8  # about a minute
node bench/quality.mjs            # all still pictures, about seven minutes with four CPUs
```

This isn't part of `npm run bench`. It writes `quality.json` next to the other
results, and the next report shows it. Without this file, the page has no such
part. It uses all CPUs, and needs Linux on x86-64 for the two programs that
judge the quality. They come from a
[release of libjxl](https://github.com/libjxl/libjxl/releases/tag/v0.11.1),
which the first run downloads and compares with its SHA-256 digest.

### On Cloudflare

```sh
npx wrangler login
node bench/cloud.mjs
```

This finds out how much longer the same conversions take on Cloudflare
Workers. It uploads a Worker with a random name, and deletes it at the end.
The free plan allows a request to exceed its 10 ms from time to time, but not
often. So this only sends pictures which take up to 4 ms on your computer, at
most 300 requests, and stops when two of them take too long. It begins with
the fastest pictures, and leaves out those that would come close to 10 ms
there. `bench/local/run/cloud-requests.json` keeps the time of each request.
The report multiplies its times with the result.

## Pictures

[pictures.json](pictures.json) has the address, the SHA-256 digest, the title,
the author and the license of 500 files. They were chosen at random from
sources that offer them to programs, with the same number from each
repository, and nobody has removed any because of its result.

| Group | Pictures | Source |
| --- | --- | --- |
| Photos | 120 JPEG files with about 0.8 megapixels | [Open Images](https://storage.googleapis.com/openimages/web/index.html), photos from Flickr |
| Large photos | 60 JPEG files with up to 14 megapixels | [The Metropolitan Museum of Art](https://metmuseum.github.io/), works in the public domain |
| Screenshots | 120 PNG files, from icons to whole screens | Documentation of eight projects on GitHub |
| Drawings | 120 SVG files: logos, icons, flags, emoji and diagrams | Eight projects on GitHub |
| Animations | 80 GIF files, mostly recordings of a screen | Documentation of seven projects on GitHub |
| Photos in WebP, photos in AVIF, screenshots in WebP | 60 files each | Every second picture of the groups above, written by sharp |

An opaque GIF file with many colors takes a shorter way below quality 90, which [no other
animation takes](../docs/proofs.md#what-a-lossy-animation-leaves-out). So these files say
little about other animations. To compare the sizes of animations, also make WebP and PNG
files of them, both opaque and with transparent pixels.

### More kinds of pictures

All 120 photos above have 1024 pixels on the longer side and no EXIF data, and no
screenshot is from a phone. [more.json](more.json) has 205 other files for that:
original photos of phones and cameras, photos and logos from websites, food products,
faces, scans, screenshots of phones, prints, pixel art, charts, maps, banners, and small
animations. They come from other sources. The number of each kind was fixed before any of
them was converted, and nobody has exchanged one because of its result. Five animated PNG
files were added after the first results, because nothing else showed how animations with
soft transparency do.

With `--more`, the scripts take these pictures instead of the first ones. The published
page doesn't have them.

```sh
node bench/fetch.mjs --more
node bench/quality.mjs --more --every=8
```

## Method

1. [measure.mjs](measure.mjs) bundles [one small Worker](worker.mjs) with each
   package and runs it in workerd, the runtime of Cloudflare Workers. It sends
   one picture after another. All packages convert a picture before the next
   one, five times each and in alternating order, after one conversion that
   doesn't count. The time is that of workerd's main thread, which Linux
   counts, and includes everything that a request needs.
2. Every eighth picture also becomes smaller, larger, better, and a JPEG, PNG
   and AVIF file. These numbers are only about Kotsubu.
3. A Worker of its own reports the most linear memory of all modules together.
   It isn't the one with the times, because looking costs time.
4. [verify.mjs](verify.mjs) reads every result with sharp, which uses libvips
   and none of our code. The difference is 1 minus the
   [SSIM](https://en.wikipedia.org/wiki/Structural_similarity_index_measure)
   of the brightness, compared with a reduction by libvips. The number of
   frames, the duration and the repetitions of animations have to match.
5. [stages.mjs](stages.mjs) asks V8's profiler which part of a conversion
   takes the time.
6. [cloud.mjs](cloud.mjs) compares some of the times with those in the log of
   Cloudflare Workers.
7. [quality.mjs](quality.mjs) compares how many bytes the same quality takes.
   The next part explains it.
8. [report.mjs](report.mjs) makes the page. Medians and shares only count
   pictures that both packages convert. The estimate for a new picture is a
   fixed time plus one for each megapixel and each megabyte, chosen by least
   squares of the relative errors.

The numbers don't include the network, a cache, several requests at once, or
the start of a new isolate. The page gives the additional time of the first
conversion separately. The Worker with Kotsubu calls `warmUp()` in its global
scope, as the [API guide](../docs/api.md#warmup) recommends.

### Bytes at the same quality

Quality 80 means something else in each package, so two files at 80 say little
about which package is better. This comparison asks for the bytes of files
that are equally good:

- sharp reduces each photo, screenshot and drawing to at most 360 × 360
  pixels, and both packages get these pixels. So only what writes the files
  counts, and not how a package reduces.
- Both write a WebP and a JPEG at six qualities. Transparent pictures are put
  on white before that.
- [SSIMULACRA2](https://github.com/cloudinary/ssimulacra2) and
  [butteraugli](https://github.com/google/butteraugli) (its 3-norm) compare
  each file with the pixels. Pictures with a side below 256 pixels get
  mirrored copies first, because SSIMULACRA2 also looks at reductions, and
  leaves out those that are too small.
- Straight lines between the six points give the logarithm of the bytes at
  each score. The result is the mean difference over the scores that both
  packages reach.
- PNG and WebP without loss only need their sizes. Our files must have exactly
  the pixels that they got, or the script stops. Those of the other package
  count if the difference in front of any background is at most one level of
  255, and the page says how many aren't exact.

What this can't say: a metric isn't an eye. The two metrics often disagree,
and that's why the page shows both. The result is a mean over a wide range of
qualities, so it can be different at the one that you use. It's also only
about small still pictures.

## Update the published page

```sh
npm run bench
cp bench/local/run/results.json bench/results/reference.json
cp bench/local/run/stages.json bench/results/stages.json
node bench/quality.mjs && cp bench/local/run/quality.json bench/results/quality.json
node bench/cloud.mjs && cp bench/local/run/cloud.json bench/results/cloud.json
npm run bench:report -- --reference
npm run bench:check
```

The last command also checks the numbers in both READMEs, and prints the
sentences that belong there.
