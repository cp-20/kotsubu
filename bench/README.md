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
7. [report.mjs](report.mjs) makes the page. Medians and shares only count
   pictures that both packages convert. The estimate for a new picture is a
   fixed time plus one for each megapixel and each megabyte, chosen by least
   squares of the relative errors.

The numbers don't include the network, a cache, several requests at once, or
the start of a new isolate. The page gives the additional time of the first
conversion separately. The Worker with Kotsubu calls `warmUp()` in its global
scope, as the [API guide](../docs/api.md#warmup) recommends.

## Update the published page

```sh
npm run bench
cp bench/local/run/results.json bench/results/reference.json
cp bench/local/run/stages.json bench/results/stages.json
node bench/cloud.mjs && cp bench/local/run/cloud.json bench/results/cloud.json
npm run bench:report -- --reference
npm run bench:check
```

The last command also checks the numbers in both READMEs, and prints the
sentences that belong there.
