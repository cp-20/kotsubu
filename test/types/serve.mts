import { Kotsubu, type Job, type Provider, type Result } from "kotsubu";
import { Kotsubu as Avif } from "kotsubu/avif";
import { Kotsubu as Some } from "kotsubu/custom";
import { Kotsubu as Lite } from "kotsubu/lite";
import { listen, node } from "kotsubu/node";
import jpeg from "kotsubu/read/jpeg";
import png from "kotsubu/read/png";
import { Kotsubu as Webp } from "kotsubu/webp";
import webp from "kotsubu/write/webp";

const images = new Kotsubu(node({ keep: "./pictures" }), { onError: (error, request) => console.error(request.url, error) });
listen(3000, request => images.fetch(request, { origin: "https://example.com", widths: [320, 640], dpr: "auto" })).close();
const request = new Request("https://example.com"), bytes = new Uint8Array(9);
await images.fetch(request);
await images.fetch(request, { source: new URL("https://example.com/photo.jpg"), width: 96, height: 96, fit: "cover", position: { y: 0.3 }, effort: "small" });
for (const one of [bytes, bytes.buffer, new Blob([bytes]), new Response(bytes), null, undefined]) await images.fetch(request, { source: () => one });
await images.fetch(request, { source: async () => ({ body: new Blob([bytes]).stream(), size: 9, httpEtag: '"a"', httpMetadata: { contentType: "image/jpeg" } }), format: "avif" });
// @ts-expect-error A path of a file is no picture.
await images.fetch(request, { source: () => "photo.jpg" });
// @ts-expect-error Each browser says itself what it shows.
await images.fetch(request, { accept: "image/webp" });
// @ts-expect-error Each of them has its own.
await images.fetch(request, { widths: 300 });
const made: "image/webp" = (await images.convert(bytes, { width: 9 })).contentType, avif: "image/avif" = (await images.convert(bytes, { format: "avif" })).contentType;
const width: number = (await images.metadata(bytes)).width, color: string = (await images.placeholder(bytes, { width: 9 })).color;

// The same class with the formats of each entry
const some = new Some(node(), { formats: [jpeg, png, webp] });
await some.fetch(request, { format: "webp" });
// @ts-expect-error There is no writer for AVIF.
await some.fetch(request, { format: "avif" });
await new Lite(node()).fetch(request, { format: "png" });
// @ts-expect-error There is no writer for AVIF.
await new Lite(node()).fetch(request, { format: "avif" });
const small: "webp" = (await new Webp().convert(bytes)).format, smaller: "avif" = (await new Avif().convert(bytes)).format;
// @ts-expect-error These entries have all of their formats.
new Lite(node(), { formats: [jpeg] });
// @ts-expect-error Nobody knows which formats it needs.
new Some(node());

// A provider of somebody else. Only run() has to be there.
const own: Provider = {
    async run(job: Job): Promise<Result> { const { body, size } = await job.open(); return job.task === "clean" ? undefined : { data: new Uint8Array(await new Response(body).arrayBuffer()), contentType: "image/webp", tag: job.key + size }; },
    later(work) { void work; },
};
new Kotsubu(own);
new Kotsubu({ run: job => new Kotsubu().run(job) });
const where = new Map<string, Response>();
new Kotsubu({ ...node(), cache: { get: async key => where.get(key)?.clone(), set: async (key, result) => { where.set(key, result); }, delete: async key => where.delete(key) }, site: async asked => fetch(asked) });
// @ts-expect-error It needs run().
new Kotsubu({ later: () => {} });
// @ts-expect-error A cache needs all three functions.
new Kotsubu({ ...node(), cache: { get: () => undefined } });
// @ts-expect-error In Node.js, results stay in a folder.
node({ keep: true });
