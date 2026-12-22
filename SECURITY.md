# Reporting a security issue

Please report suspected security problems privately through
[GitHub security advisories](https://github.com/cp-20/kotsubu/security/advisories/new).
If private reporting is unavailable, open an issue requesting a private
contact method. Leave reproduction details and image data out of the issue.

Include the package version, entry point, runtime, image type, options and
observed behavior. Use a minimal synthetic input when possible. Remove
private metadata and identifying content before sharing any file.

## Handling uploads

The library parses untrusted binary formats in WebAssembly. Resource
limits can reject a valid file. They do not replace request limits,
concurrency controls, a cache or authentication at your application layer.
Review the [resource and SVG notes](docs/api.md#resource-bounds) before
connecting the example to a public endpoint.

Use `convert` to produce a known raster media type. An `optimize` result
can contain the original bytes, metadata or SVG markup. Treat those bytes
with the same care as the uploaded file. Never inject returned XML into
your application DOM. When serving images, set the actual output
`Content-Type` and `X-Content-Type-Options: nosniff`.
