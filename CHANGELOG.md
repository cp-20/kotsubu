# Changelog

## 0.2.0

Conversions take less CPU time, so more of them fit into the 10 ms of Workers
Free. In the [benchmark](bench/README.md) at Q90, a conversion takes 2.8 ms on
average instead of 6.4 ms. All 384 requests finish within 10 ms instead of
317. The files are 2% larger in total, with a slightly higher SSIM.

### Added

- `warmUp()` compiles the codecs while a Worker starts. Without it, the first
  requests of each isolate have to. See [the API guide](docs/api.md#warmup).
- JPEG files can have 52,428,800 pixels instead of 12,582,912. This includes
  photos from phones with 50 megapixels.
- Every valid file of a supported kind converts, up to the [documented
  sizes](docs/api.md#resource-bounds). Computer-checked proofs show that the
  memory is enough and that the SIMD code computes what the formats
  prescribe. [Read what is proven and what is tested](docs/correctness.md).
- A conversion that runs out of memory starts again in a way that needs less.
  Many files failed near the limits before, such as detailed pictures at Q100.

### Faster

- JPEG has its own decoder. It only keeps what the requested size needs, and
  skips the scans of a progressive file that add nothing to it. Lossy WebP is
  made from the decoded brightness and colors without a detour to RGB.
- Animations: only the changed part of a frame is resized and encoded. This
  now includes APNG, animated WebP and AVIF sequences.
- PNG, GIF, resizing and both kinds of WebP have new code for Wasm SIMD.
- SVG icons with rotated or translucent shapes use the fast path. The general
  reader draws about twice as fast.

### Fixed

- Cloudflare can stop a request at its CPU limit in the middle of a
  conversion. Later requests in the same isolate could then fail with
  `DECODE_FAILED` or `CODEC_ERROR`, or never finish. They get a new instance
  of the codec now.
- A stream whose client had disconnected kept the memory of the codec, and no
  other stream could be decoded while it arrived.
- GIFs with a screen of 640 × 480, 800 × 600 or more than 2048 pixels are
  accepted if their first frame is smaller.
- These files were refused:
  - GIF with 65,535 repetitions.
  - APNG with more than 65,535 plays, without delays or with very long ones.
  - Animated WebP without delays or with the longest ones, to PNG or AVIF.
  - Animated WebP with a single frame, to JPEG.
  - WebP with 8 or more bytes behind the picture.
  - PNG with more picture data than its size needs.
  - PNG pixels with an index behind the end of the palette, in most cases.
    They are black, as in libpng.
  - JPEG with a damaged color profile, or one with an odd number of bytes.
    A damaged one is ignored.
  - SVG that declares entities or has a prefix for its namespace.
- TIFF files whose fourth number is not the transparency had wrong pixels.
- Unsupported TIFF files raise `UNSUPPORTED_FORMAT` instead of
  `DECODE_FAILED`.

### Changed

- `optimize` returns the original if a picture is too large to convert.
  This was an error.
- `metadata` also works if a result with the same bounds would be too large.
- Pixels differ slightly from 0.1.0. Resized values are rounded correctly
  now. JPEG files are reduced by leaving out high frequencies, which is
  sharper.
- Damage in the parts of a JPEG that a smaller size does not need goes
  unnoticed. So does a wrong Adler-32 checksum in a PNG.
- libnsgif and libdeflate are no longer part of the package.

## 0.1.0

First public release for Cloudflare Workers and Node.js.

- Fit an image inside a bounding box, preserve animation and encode WebP at Q90 by default.
- Choose a fixed output with `convert` or compare actual byte lengths with `optimize`.
- Read source dimensions and frame counts with `metadata`.
- Import `kotsubu/lite` for common raster formats or `kotsubu` for the additional readers and AVIF encoder.
- Use typed ES modules with byte arrays, ArrayBuffers or readable byte streams.
- Reproduce the Q90, Q95 and Q100 comparisons on public photographs and generated inputs.

See the [API limits](docs/api.md#resource-bounds) and [benchmark methodology](bench/README.md).
