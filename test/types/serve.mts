import { createServer } from "node:http";
import { convert } from "kotsubu";
import { convert as small } from "kotsubu/webp";
import { listener, threads } from "kotsubu/nodejs";
import { memory, serve } from "kotsubu/serve";

const images = serve({ convert, heavy: threads(), cache: memory(), onError: error => console.error(error) });
createServer(listener(request => images(request, { source: "https://example.com/photo.jpg", widths: [320, 640], dpr: "auto" })));
serve({ convert: small });
serve({ heavy: async ({ key, body, options }) => ({ data: new Uint8Array(await new Response(body).arrayBuffer()), contentType: "image/webp", tag: key + options.width }) });
// @ts-expect-error A source is needed.
images(new Request("https://example.com"), { width: 3 });
// @ts-expect-error A cache needs both functions.
serve({ convert, cache: { match: () => undefined } });
