# Reproduce the WebP comparison

[Open the report](https://cp-20.github.io/kotsubu/) · [Per-image CSV](../docs/summary.csv) · [Samples and hashes](results/reference.json)

The report answers two different questions. How much CPU time and how
many output bytes does a requested WebP cost? How much could you transfer
if keeping the original or a compact SVG is also acceptable? The first
view compares three WebP conversions. In the second view only Kotsubu
uses its smallest-file policy. That policy may keep the original dimensions.

## Run locally

Start with a [source build](../CONTRIBUTING.md). Use Linux, Node.js 24,
Python 3.12 and the system Cairo library (`libcairo2` on Ubuntu).

```sh
python3 -m venv build/bench-venv
source build/bench-venv/bin/activate
python -m pip install -r bench/requirements.txt
npm run bench -- --smoke
npm run bench
```

Open `bench/local/run/index.html` directly. The page works offline and
downloads the per-input CSV. The same directory contains `measure.json`
(timing samples), `verified.json` (including pixel and animation checks)
and `summary.csv`. The smoke run writes to `bench/local/smoke/` and uses
one image per group. Smoke results exercise the harness only.

- `npm run bench:report` rebuilds a local report from `verified.json`.
- `npm run bench:report -- --reference` rebuilds the published files
  from [the checked-in reference](results/reference.json).
- `npm run bench:check` verifies the reference matrix, report generation,
  all interactive selectors, byte accounting and the numbers in the READMEs.
- The manual **Build and test** workflow accepts a full benchmark run and
  uploads its report as an artifact. Avoid comparing absolute CPU times
  between dissimilar hosts.

The runner pins its descendants to the first allowed logical CPU.
`taskset -c 3 npm run bench` selects CPU 3 if available. Use an idle machine,
a fixed power profile and the same dependency versions for comparisons.
The runner uses local workerd processes. It does not deploy a Worker or
make remote image requests. Fixture generation uses installed Python wheels.

## Inputs

The [generator](fixtures.py) builds 48 inputs, eight per workload. It
selects explicit files from the scikit-image installation. It never scans
a user-supplied image directory. Each measurement records the input hash,
size, source dimensions, target box and frame count.

| Workload | Coverage |
| --- | --- |
| JPEG photos | Eight scenes, quality 92, baseline and progressive, three chroma sampling choices |
| PNG photos | The same scenes before JPEG encoding, including grayscale textures converted to RGB |
| PNG graphics | Flat icons, palettes, transparency, gradients and interface-like diagrams |
| SVG illustrations | Static shapes from single circles to dense compositions, including viewBox-only files |
| Short GIF | 3–12 frames, 32–160 px, opaque and transparent, finite and infinite loops |
| Long GIF | 16–48 frames, 96–224 px, moving patterns and palette-quantized photo pans |

Targets include unchanged sizes and reductions by factors from 2 to 8.
Photos are cropped by at most a few edge pixels so both target dimensions
are exact integers. The paired photographic encodings isolate input codec
differences. They also mean this is a controlled suite with repeated scenes.
Each image and quality receives equal repetitions. It is a small test set,
not a traffic distribution or a random sample of the web.

### Photo credits

The images ship in the scikit-image 0.26.0 wheel. Its
[dataset documentation](https://scikit-image.org/docs/stable/api/skimage.data.html)
provides the origin and reuse notes for each file.

| Sample | Credit and source |
| --- | --- |
| [astronaut](https://scikit-image.org/docs/stable/api/skimage.data.html#skimage.data.astronaut) | NASA, public domain |
| [coffee](https://scikit-image.org/docs/stable/api/skimage.data.html#skimage.data.coffee) | Rachel Michetti, CC0 |
| [camera](https://scikit-image.org/docs/stable/api/skimage.data.html#skimage.data.camera) | Lav Varshney, CC0 |
| [chelsea](https://scikit-image.org/docs/stable/api/skimage.data.html#skimage.data.chelsea) | Stefan van der Walt, CC0 |
| [rocket](https://scikit-image.org/docs/stable/api/skimage.data.html#skimage.data.rocket) | SpaceX, public domain |
| [grass](https://scikit-image.org/docs/stable/api/skimage.data.html#skimage.data.grass) | linolafett, CC0 |
| [brick](https://scikit-image.org/docs/stable/api/skimage.data.html#skimage.data.brick) and [gravel](https://scikit-image.org/docs/stable/api/skimage.data.html#skimage.data.gravel) | CC0 Textures, CC0 |

## Experimental design

1. [Wrangler](../scripts/workerd.mjs) bundles minified module Workers in
   dry-run mode. The implementations are Kotsubu `convert`, Kotsubu
   `optimize`, and the `workerd` exports of
   [wasm-image-optimization](https://www.npmjs.com/package/wasm-image-optimization)
   2.0.8 and 2.0.15. The baseline uses `optimizeImage` with
   `animation: true`, `fit: "contain"` and its default speed. Each request
   asks for WebP with the same target box and explicit Q90, Q95 or Q100.
   No additional image service participates.
2. Each workload and trial starts a fresh Miniflare process per implementation.
   All four processes and the driver share one logical CPU. Requests are
   sequential. All implementations run each input at each quality once to
   warm the code and save the bytes. Warm-up times are excluded.
3. In each of two trials, [the scheduler](schedule.mjs) shuffles the cases
   with a fixed seed. All four engines process a case before the next one.
   Four balanced rounds put every engine in every slot once per case.
   This yields 4,608 timed requests (48 × 3 × 4 × 2 × 4). Timing includes
   the request body and reading the complete response.
4. After the single requests, each process runs a control that consumes the
   body and returns one byte. The recorded control CPU cost is never
   subtracted. Another pass performs four sequential conversions per
   request and returns the last result. The SHA-256 digest of every returned
   file must match the warm-up digest. The batch pass measures amortized
   dispatch cost, with two batch samples per image, quality and engine.
5. [The verifier](verify.py) reads each saved output with Pillow or
   CairoSVG. It checks dimensions, frame count, per-frame durations and
   loop semantics. A nonzero GIF repeat count excludes the initial play,
   while WebP counts all plays. Both use zero for infinite looping.
   The verifier walks RIFF chunks, including every ANMF payload, to tell
   lossless VP8L from lossy VP8. A quality argument alone is insufficient.
   Differing playback semantics are flagged and remain in the comparison.

## Read the numbers

| Measure | Calculation |
| --- | --- |
| Output / input | Sum of output bytes divided by sum of input bytes. 100% equals the original size. A 25% result saves 75%. |
| CPU | Main-thread runtime delta from Linux `/proc/<pid>/schedstat` on the workerd child. Includes request handling. Excludes descheduled time, the driver and background threads. |
| CPU p50 and p95 | Linear interpolation over pooled, warmed single-request samples for the selected workload and quality. Each image has eight samples. |
| CPU ≤ 10 ms | Fraction of timed single requests at or below 10 ms. This is a local comparison with the [Workers Free limit](https://developers.cloudflare.com/workers/platform/limits/#cpu-time). It cannot certify production CPU usage. |
| CPU in batch | Median main-thread time per batch divided by four. The harness reuses input bytes. No application result cache is used. |
| Latency and throughput | Median end-to-end wall time and completed requests divided by summed wall time. Includes Miniflare transport, excludes network fetches. Single request in flight. |
| Wasm capacity | A separate, untimed Worker records the latest exported memory per compiled module. The report uses the largest sum of their byte lengths after any request. Old module references can outlive the application cache in this probe. |
| Peak RSS | Highest Linux `VmHWM` for the entire workerd process after the single-request pass, including startup, warm-up, JS and compiled code. It is neither incremental image memory nor Cloudflare's isolate accounting. |
| Bundle | Size of minified JavaScript plus Wasm modules. Gzip is the sum of individually compressed modules. These sizes exclude npm documentation and the HEIC source archives. |
| RGB SSIM | Per-frame, per-channel structural similarity against Pillow Lanczos or a CairoSVG render at the target size. Average black and white composites, then frames, then images. The original may be resized for this check by the verifier. |

Memory results span all three qualities within the selected group. A
single CPU figure can hide the long tail of animated files, so inspect
p95 and individual items. Quality numbers are encoder-specific. The SSIM
score includes decoding and resizing differences, and can be below one
even when the WebP bitstream is lossless. The suite excludes cold-start
latency, network fetches, distributed caches, concurrent requests and
production billing.

## Updating the reference

Use a clean build and a full run. Check the output differences, the
measured versions, the CPU model and all fixture hashes. The report includes
no original image bytes. Copy only the verified numeric results.

```sh
cp bench/local/run/verified.json bench/results/reference.json
npm run bench:report -- --reference
npm run bench:check
```

The check fails if the numbers in the two READMEs differ from the new ones.
It prints the sentences that belong there.

Do not commit `bench/fixtures/` or `bench/local/`. To experiment with a
different corpus, keep the result private until you have reviewed its
provenance and distribution terms.
