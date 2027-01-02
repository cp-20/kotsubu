// The entry point for Cloudflare
import { withObjects } from "./providers/cloudflare/provider.mjs";
import { kotsubuOf } from "./serve/kotsubu.mjs";
import { MADE, SOURCE } from "./serve/notes.mjs";

export { cloudflare } from "./providers/cloudflare/provider.mjs";
export { Images, Pictures } from "./providers/cloudflare/images.mjs";

// The first requests would also pay for compiling all that they call. So every way runs once while the Worker starts, which costs no request anything.
// Nothing may have content then: a body counts as input and output.
const nothing = { data: null, contentType: "image/webp", tag: "a" }, original = async () => ({ ok: true, status: 200, body: { cancel: async () => {} }, headers: new Headers({ "Content-Type": "image/jpeg", ETag: '"a"' }) });
const { setTimeout } = globalThis, old = { arrayBuffer: async () => null, headers: new Headers({ [SOURCE]: '{"lifetime":"max-age=1, stale-while-revalidate=9999999999"}', [MADE]: "1" }) };
// There are no timers yet, and nobody needs one here.
globalThis.setTimeout = () => {};
// No object runs yet, either. This one takes the place of all of them.
const object = { convert: async () => ({ ...nothing, rough: true }), better: async () => nothing, soon: async () => {} }, provider = withObjects(() => ({ idFromName: () => ({}), getByName: () => object })), Any = kotsubuOf([], () => ({}));
// Once without a file, once with one whose time is over, and once with one in the cache
for (const [kept, found] of [[], [old], [undefined, { headers: new Headers({ ETag: '"a"' }) }]]) {
    const works = [], images = new Any({ run: provider.run, cache: { async get() { return found; }, async set() {}, async delete() {} }, keep: { async get() { return kept; }, async set() {}, async delete() {} }, later: work => { works.push(work); }, site: original });
    const ask = options => images.fetch(new Request("https://example.com/a.jpg?w=1", { headers: { Accept: "image/webp", "If-None-Match": '"a"' } }), options);
    await ask();
    await ask({ source: original, widths: [1], dpr: "auto" });
    await Promise.all(works);
}
globalThis.setTimeout = setTimeout;
