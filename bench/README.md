# Benchmark

[Open the results](https://cp-20.github.io/kotsubu/)

How long does a conversion take, how large is the result, and how good does it
look? This benchmark makes WebP files of public pictures, at most 360 and 1000
pixels wide and high, with Kotsubu and with the latest version of
[wasm-image-optimization](https://www.npmjs.com/package/wasm-image-optimization).

Nobody chooses a quality for Kotsubu, as in most programs that use it. The other
package then makes files without losses, about 8 times as large. So it gets
quality 70 for the times, which usually looks as good, and
[quality.mjs](quality.mjs) finds the size of its files with the same score.

## Run it

You need Linux, Node.js 24 and a [source build](../CONTRIBUTING.md).

```sh
npm run bench -- --smoke    # one picture of each group
npm run bench -- --every=8  # every eighth picture
npm run bench               # all of them, some hours
```

The first run downloads the pictures, about 1.2 GB for all of them. The page is
`numbers.html` in `bench/local/smoke/`, `every8/` or `run/`, and works without a
network. `results.json` next to it has all numbers. If a step stops, the same
command goes on where it was.

The times only use one CPU, and they are only comparable from the same
computer, without other work on it. The other steps use all CPUs.

To compare two builds of Kotsubu, give the other one a name and the folder with
its `worker.mjs`. The table at the end shows the times and sizes of this
checkout as a part of those of the other build, for each group.

```sh
node bench/fetch.mjs --every=8
taskset -c 3 node bench/versus.mjs times --every=8 before=/path/to/dist
```

Several computers can share the work: give each one another `--part=1/4`, and
the folders with their files to [versus-join.mjs](versus-join.mjs). Computers
with another CPU than the others shouldn't measure times.

### Did a build get slower?

```sh
node bench/fetch.mjs --smoke
node bench/instructions.mjs --smoke before=/path/to/published/dist now=dist
```

This counts the instructions that workerd takes for the same conversions. The
numbers only change by about 0.1 % between runs, and other work on the computer
doesn't disturb them, so half a minute is enough. The change of the time is
usually about half as large. This needs `perf`, and a computer that lets it count
instructions. Most virtual machines don't.

### Do edges keep their color?

```sh
node bench/fetch.mjs --every=8
node bench/edges.mjs --every=8 --package=dist
```

A product on white looks like a gray box if its white became a little darker. So this
converts each picture that has only one color all around, and looks at its
outermost pixels again. It lists the results where most of them changed, and
fails if an AVIF is among them.

### How large a Worker is

```sh
node bench/bundle.mjs bench/results/bundle.json
```

This makes a small Worker for some choices of formats, and one with the other
package. Wrangler says how large they are, without uploading anything. The page
and the READMEs show the sizes after gzip. Cloudflare only limits the size
before it, to 64 MiB, so all of them fit.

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

### In other runtimes

```sh
bash bench/runtimes/run.sh --every=8
```

The same conversions with the same module in Node.js, Bun, SpiderMonkey,
Wasmtime, Wasmer, WasmEdge, WAMR and wazero, one after another on one CPU. The
command downloads their official packages, and also needs Go, CMake, a C
compiler and GNU time. It stops if one of them isn't the file that
[packages.txt](runtimes/packages.txt) describes. The results are in `bench/local/runtimes/results.json`.
wazero and WAMR don't know relaxed SIMD, so they get a module without it, which
makes the same files. The other runtimes get both. `ONLY="wazero bun"` in front
of the command only measures these and Node.js.

## Pictures

The lists have the address, the SHA-256 digest, the title, the author and the
license of each file. The files were chosen at random from sources that offer
them to programs. The number of each kind was fixed before any of them was
converted, and nobody has removed or exchanged one because of its result.

- [pictures.json](pictures.json) has 500 files: photos from Flickr
  ([Open Images](https://storage.googleapis.com/openimages/web/index.html)) and
  from [The Metropolitan Museum of Art](https://metmuseum.github.io/), and
  screenshots, drawings and animations from the documentation of projects on
  GitHub. Every second photo and screenshot also exists as WebP, and every
  second photo as AVIF, written by sharp.
- [more.json](more.json) has 201 files of kinds that are missing there:
  original photos of phones and cameras, photos from websites, products, faces,
  scans, screenshots of phones, prints, pixel art, charts, banners, icons, and
  small animations. Five animated PNG files were added after the first results,
  because nothing else showed how animations with soft transparency do. Four
  photos were taken out, because their license asks for the name of the author
  and the source doesn't give one. The ten portraits come from the Swedish
  parliament, and its [own terms](https://www.riksdagen.se/sv/dokument-och-lagar/riksdagens-oppna-data/anvandarstod/anvandningsvillkor/)
  allow free use if the source is named.
- [held-out.json](held-out.json) has 772 files of the same kinds. 564 of them were held
  back while the code was changed: those who changed it only got totals for each kind, to
  see if an improvement also holds for pictures that it wasn't made with. The other 208
  screenshots and drawings were a second check for PNG files, and a few of them were also
  looked at one by one. All are public since this version, so the next one needs others.
  26 pictures were left out before this measurement: the addresses of 16 receipts were only
  valid for some hours, and the license of 10 photos has no version.

[pictures.mjs](pictures.mjs) has the groups. A picture whose server has another
file now, or doesn't answer, is left out. The results name it.

An opaque GIF file with many colors takes a shorter way below quality 90, which [no other
animation takes](../docs/proofs.md#what-a-lossy-animation-leaves-out). So these files say
little about other animations.

## Method

1. [versus.mjs](versus.mjs) bundles [one small Worker](worker.mjs) with each
   package, and runs both in workerd, the runtime of Cloudflare Workers. They
   convert each picture in turns (ours, theirs, theirs, ours, …), up to eight
   times after one that doesn't count, and slow ones less often. The time is the
   median. It is that of workerd's main thread, which Linux counts, and includes
   everything that a request needs. A conversion that takes more than 20 seconds
   is stopped.
2. Our result has the size that a picture gets inside of the box. The other
   package gets exactly this size with `fit: "fill"`, because its own
   `"contain"` often makes the picture one pixel smaller.
3. An error only counts if a new process has it, too.
   The same Workers also convert each picture with `format: "auto"` and `quality: "auto"`. For a still one, the other package writes an AVIF
   file at quality 55 in these turns, so that the page can say how many of its AVIF files are done within 10 ms.
4. Every eighth picture also becomes 128, 360, 640 and 1000 pixels large, as
   WebP, JPEG and PNG.
5. Seven new processes show the CPU time until a Worker is ready, and what a
   Worker that converts nothing needs for that. Five others show the time of the
   first conversion. Kotsubu calls `warmUp()` in its global scope, as the
   [API guide](../docs/api.md#warmup) recommends. That makes its start longer and
   the first conversion shorter, so look at both numbers.
6. The memory is the most linear memory that all modules have together for one
   conversion in a new process, with every instance that the conversion makes.
   It isn't the process with the times, because looking costs time.
7. [SSIMULACRA2](https://github.com/cloudinary/ssimulacra2) compares each still
   result with a careful reduction: libvips reduces all pixels of the source
   with a Lanczos filter. A drawing is drawn 8 times as large before that, because
   librsvg loses thin lines when it draws small. 100 is the same picture, 90 looks the same, 70 is good,
   and a number below 30 is bad. So this score is about everything that a package
   does: reading, reducing and writing. Transparent pictures are put on white.
   Drawings with text have no score: librsvg draws them for this, with other fonts
   than Kotsubu, and the score would only be about that. A photo in CMYK without a
   profile has none either, because nobody knows its right colors.
   The way to make the reference changes the scores. Kotsubu reduces JPEG, WebP and AVIF
   files with a Lanczos filter, too, but PNG, GIF and TIFF files with averages, so this
   reference counts against it there. With averages as the reference, the median of every
   eighth picture is 81 instead of 79 at 360 pixels, and 68 instead of 65 for the other
   package. At 1000 pixels, these are 81 instead of 80, and 76 instead of 73. The order is
   the same for every kind.
8. For animations, the number of frames, the duration and the repetitions are
   compared with the source. There is no score. A still picture of an animation
   isn't a conversion of it, so it has the error `STILL`, and its time and bytes
   count nowhere. Fewer frames with the same duration are right: a package may join
   frames that look the same.
9. [cloud.mjs](cloud.mjs) compares some of the times with those in the log of
   Cloudflare Workers, and [versus-join.mjs](versus-join.mjs) makes one file of
   everything.

The numbers don't include the network, a cache, or several requests at once.

### Next to sharp and FFmpeg, and what the options do

[native.mjs](native.mjs) makes the numbers of the [page about servers](https://cp-20.github.io/kotsubu/compare.html).
It needs Linux on x86-64, a compiler for C, and an hour for each 300 pictures or so. [others.mjs](others.mjs)
downloads FFmpeg, and has the exact options of both programs.

```sh
npm install --no-save sharp@0.35.6      # the version to compare with
npm pack kotsubu@0.4.0 && tar xzf kotsubu-0.4.0.tgz -C /tmp
node bench/fetch.mjs --every=8
for step in whole server equal options memory; do node bench/native.mjs $step --every=8 --before=/tmp/package/dist; done
node bench/native-join.mjs --partial && npm run bench:report
```

The [published numbers](results/native.json) are for all pictures instead of every eighth one,
except for the step `server`, and `equal` with `--side=1000`. Machines with the same CPU shared the
others with `--part=I/N`.

- **whole:** each program reads the file and writes a WebP at quality 80, in turns. Kotsubu
  and sharp run in one process of Node.js that is warm. FFmpeg starts for each picture, so
  the page takes off what a picture with a single pixel needs. The time is the CPU time of
  all threads.
- **equal:** each one gets the same small picture and writes it at 6 or 7 qualities.
  The bytes are compared at the same SSIMULACRA2, with the
  mean over all scores that both reach. For FFmpeg, the best of its presets counts for each picture. For sharp, it's what it does without options.
- **Transparent pictures and SVG files** get two filters more in FFmpeg. Without them, their
  edges are too dark. It also ignores color profiles, so the colors of some
  photos are off.
- **server:** three rounds with the still pictures of the run on all CPUs. Kotsubu has a
  thread for each CPU, sharp its own threads, and FFmpeg as many processes. The memory is what a process needs more than
  Node.js with nothing in it. If this version isn't on npm yet, the step needs its file from `npm pack`: `--package=FILE`.
- **memory:** the largest resident memory of a new process that converts one picture as in `whole`,
  the median of three. For Kotsubu and sharp, it's without the memory of a Node.js that does nothing. FFmpeg
  has no Node.js, so its whole process counts, with one thread. This step can run on any CPU, but how much of
  the file of Node.js counts depends on how Linux has it in its cache. That moves Kotsubu and sharp together, by up to 6 MB.
- **options:** each option next to the same call without it, also `quality: "auto"` and that together with `format: "auto"`, and next to the version before.

### The pictures on the page

A rule chooses the pictures that show what the scores mean. For screenshots,
scans and photos, it is the still picture whose difference between both scores
at 360 pixels is the closest to the median of its group (the lower one of two),
among those with a result of at least 160 × 120 pixels. If it shows a person
that somebody could recognize, the next closest one takes its place. Nobody
leaves one out for another reason. The page shows the same 160 × 120 pixels of the careful reduction and of both
results: those with the most detail in the reduction. That is the largest sum of
differences in brightness between each pixel and its right and lower neighbour,
looked for in steps of 8 pixels.

The small pictures at the rows are only decoration. Somebody chose them from
those with a time close to the median and a license that only asks for the name
of the author, or for nothing. They show no recognizable person either.
[versus-pictures.mjs](versus-pictures.mjs) makes both.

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

**Format and quality "auto"** can't be compared at the same number. So Kotsubu picks both for these small pictures, and the
points of its file say which files of the other package count: those with the same points, on the lines between its WebP files
at seven qualities and between its AVIF files at seven. If its WebP file without losses is smaller, or if ours has no losses either, that one counts.
A picture is left out if no quality of the other package reaches these points. The page shows our bytes and those of its AVIF as parts of its WebP.

What this can't say: a metric isn't an eye. The two metrics often disagree,
and the page only gives SSIMULACRA2. The result is a mean over a wide range of
qualities, so it can be different at the one that you use. It's also only
about small still pictures.

```sh
node bench/quality.mjs    # results.json gets these numbers when versus-join.mjs runs after it
```

## The front page

[front.mjs](front.mjs) makes it from the same results, and [play.mjs](play.mjs) is its script. The wall has pictures of
the benchmark without logos and without faces that somebody could recognize: `node bench/wall.mjs`
writes it with Kotsubu, and `results/wall.json` has their names. The tiles appear in real time, as many in a second as
the usual time of each package allows. The two photos of a lake wait as long as
they did in workerd, on an EPYC 9V74: [waiting.mjs](waiting.mjs) measures that, with a server that sends the photo of an iPhone from "Try yours" evenly within a second. It also makes `lake.avif` and the placeholder. "Try yours" runs the published package from jsDelivr, in the version of the results.
`flower.avif` is `flower.jpg` after `convert(input, { accept: "image/avif", cpuMs: Infinity })`. Both files of the
pudding come from `web/045`: `pudding.avif` with `format: "avif"` and a width of 720, and `pudding-2x.avif` with 360 and `dpr: 2`.
`iphone.avif` is a part of the HEIC photo that the page loads from jsDelivr when somebody asks for it:
`{ width: 360, height: 340, dpr: 2, fit: "cover", position: { y: .55 }, format: "avif" }`.

[heic.mjs](heic.mjs) measures 51 public photos of iPhones for one line on the page with all numbers.

## Update the published page

```sh
npm run bench
node bench/quality.mjs
node bench/cloud.mjs && cp bench/local/run/cloud.json bench/results/cloud.json
node bench/versus-join.mjs --commit=$(git rev-parse --short HEAD) && node bench/versus-pictures.mjs
cp bench/local/run/results.json bench/results/reference.json
npm run bench:report
npm run bench:check
```

`bench:report` also puts the numbers into both READMEs and `docs/limits.md`, and the last command checks them.
The sentences about JPEG and `effort: "fast"` in `docs/limits.md` are written by hand.
