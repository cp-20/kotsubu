// The entry point for Cloudflare
import { answering } from "./serve/answer.mjs";
import { MADE, SOURCE } from "./serve/notes.mjs";

export { cloudflare } from "./providers/cloudflare/provider.mjs";
export { Images, Pictures } from "./providers/cloudflare/images.mjs";

// The first request would also pay for compiling all that it calls. So the whole way runs once while the Worker starts, which costs no request anything.
// Nothing may have content then: a body counts as input and output.
const nothing = { data: null, contentType: "image/webp", tag: "a" };
const { setTimeout } = globalThis, old = { arrayBuffer: async () => null, headers: new Headers({ [SOURCE]: '{"lifetime":"max-age=1, stale-while-revalidate=9999999999"}', [MADE]: "1" }) };
// There are no timers yet, and nobody needs one here.
globalThis.setTimeout = () => {};
// Once without a file, and once with one whose time is over
for (const kept of [undefined, old]) {
    const works = [], answer = answering({ run: async () => ({ ...nothing, rough: true }), cache: { async get() {}, async set() {}, async delete() {} }, keep: { async get() { return kept; }, async set() {}, async delete() {} }, later: work => { works.push(work); } }, { onError() {} });
    await answer(new Request("https://example.com/?w=1", { headers: { Accept: "image/webp", "If-None-Match": "a" } }), { open: async () => ({ ok: true, body: { cancel: async () => {} }, headers: new Headers }), key: "a", widths: [1], dpr: "auto" });
    await Promise.all(works);
}
globalThis.setTimeout = setTimeout;
