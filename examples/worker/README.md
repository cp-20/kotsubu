# A thumbnail Worker

Send the original bytes in a POST body. This Worker returns a WebP that
fits inside 128 × 128. Small images keep their dimensions.
Animated GIFs stay animated. Multipart forms and URL fetching are outside
this example. To serve pictures that are somewhere already, use
[`new Kotsubu(cloudflare())`](../../docs/serve.md).

## Try it locally

In an existing module Worker, run `npm install kotsubu` and copy
[the handler](src/index.ts) into your project. The
[Wrangler configuration](wrangler.jsonc) needs no Node.js compatibility
flags or external service bindings.

From a [built checkout](../../CONTRIBUTING.md#build), run these commands
at the repository root. The dry run prints the size of the bundled code
and Wasm. Neither command publishes the Worker.

```sh
npx wrangler deploy --dry-run --config examples/worker/wrangler.jsonc
npx wrangler dev --local --config examples/worker/wrangler.jsonc
```

In another terminal, send an image to the local address printed by Wrangler.

```sh
curl --fail --data-binary @input.gif -H 'Content-Type: image/gif' \
  http://localhost:8787/ -o thumbnail.webp
```

A successful response has `Content-Type: image/webp`. The example returns
413 for a resource limit, 415 for an unsupported format and 422 if decoding
or conversion fails. See [all error codes](../../docs/api.md#errors).

## Before deployment

The example uses `kotsubu/lite`. Switch the import to `kotsubu` for AVIF,
or [choose the formats](../../docs/api.md#choose-the-formats) for a smaller
Worker, and run the size check again. Add authentication, request limits and
caching appropriate to your deployment. Large photos and long animations
can exceed 10 ms of CPU even at thumbnail sizes, so test your actual images
against your CPU budget. The [benchmark](https://cp-20.github.io/kotsubu/numbers.html)
shows how much time different kinds of images take.
