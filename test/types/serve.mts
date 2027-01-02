import { createServer } from "node:http";
import { convert, KotsubuError } from "kotsubu";
import { convert as avif } from "kotsubu/avif";
import { createKotsubu } from "kotsubu/custom";
import { convert as lite } from "kotsubu/lite";
import jpeg from "kotsubu/read/jpeg";
import png from "kotsubu/read/png";
import { convert as small } from "kotsubu/webp";
import writeAvif from "kotsubu/write/avif";
import writePng from "kotsubu/write/png";
import webp from "kotsubu/write/webp";
import { listener, threads } from "kotsubu/nodejs";
import { memory, serve } from "kotsubu/serve";

const images = serve({ convert, heavy: threads(), cache: memory(), onError: error => console.error(error) });
createServer(listener(request => images(request, { source: "https://example.com/photo.jpg", widths: [320, 640], dpr: "auto" })));
serve({ convert: small, maxBytes: 1_000_000 });
images(new Request("https://example.com"), { source: "https://example.com/photo.jpg", patience: "auto" });
// The way of the documentation, with each entry that has a convert()
const some = createKotsubu([jpeg, png, webp]), other = createKotsubu([jpeg, writeAvif]), one = createKotsubu([png, writePng]);
serve({ heavy: ({ body, options }) => convert(body, options) });
serve({ heavy: ({ body, options }) => small(body, options) });
serve({ heavy: ({ body, options }) => lite(body, options) });
serve({ heavy: ({ body, options }) => avif(body, options) });
serve({ heavy: ({ body, options }) => some.convert(body, options) });
serve({ heavy: ({ body, options }) => other.convert(body, options) });
serve({ heavy: ({ body, options }) => one.convert(body, options) });
serve({ heavy: async ({ body, options, size }) => {
    if (size > 4 << 20) throw new KotsubuError("LIMIT_EXCEEDED", "Too large for here");
    return some.convert(body, { ...options, effort: "fast" });
} });
serve({ convert: some.convert, heavy: job => some.convert(job.body, job.options) });
// @ts-expect-error All other options still have their types.
serve({ heavy: ({ body, options }) => convert(body, { width: options.quality }) });
serve({ heavy: async ({ key, body, options }) => ({ data: new Uint8Array(await new Response(body).arrayBuffer()), contentType: "image/webp", tag: key + options.width }) });
// @ts-expect-error A source is needed.
images(new Request("https://example.com"), { width: 3 });
// @ts-expect-error A cache needs both functions.
serve({ convert, cache: { match: () => undefined } });
