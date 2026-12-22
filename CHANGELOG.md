# Changelog

## 0.1.0

First public release for Cloudflare Workers and Node.js.

- Fit an image inside a bounding box, preserve animation and encode WebP at Q90 by default.
- Choose a fixed output with `convert` or compare actual byte lengths with `optimize`.
- Read source dimensions and frame counts with `metadata`.
- Import `kotsubu/lite` for common raster formats or `kotsubu` for the additional readers and AVIF encoder.
- Use typed ES modules with byte arrays, ArrayBuffers or readable byte streams.
- Reproduce the Q90, Q95 and Q100 comparisons on public photographs and generated inputs.

See the [API limits](docs/api.md#resource-bounds) and [benchmark methodology](bench/README.md).
