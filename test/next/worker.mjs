// Small websites that answer /_next/image as vinext and OpenNext do, with pictures of Kotsubu
import { env, exports } from "cloudflare:workers";
import * as opennext from "./dist/opennext.mjs";
import * as vinext from "./dist/vinext.mjs";

export { Images } from "./dist/cloudflare.mjs";
const asked = {}, seen = { vinext: 0, opennext: 0 };
/** What vinext does with each answer, and what costs so much time: all of it comes through code. */
function counted(answer) {
    const reader = answer.body?.getReader();
    return !reader ? answer : new Response(new ReadableStream({ async pull(to) { const { done, value } = await reader.read(); if (done) return to.close(); seen.vinext += value.length; to.enqueue(value); }, cancel: why => reader.cancel(why) }), answer);
}
async function source(name, request, assets) {
    const url = new URL(request.url).searchParams.get("url");
    asked[name] = (asked[name] ?? 0) + 1;
    if (url === "secret.jpg" && !request.headers.get("Cookie")) return new Response("Who are you?", { status: 401 });
    if (request.method !== "GET" || request.headers.has("If-None-Match") || request.headers.has("Range")) return new Response("Only ask for the whole file.", { status: 500 });
    return url ? assets.fetch(new Request(env.ORIGIN + url)) : new Response('"url" parameter is required', { status: 400, headers: { "X-Why": "url" } });
}
// Objects that take their time
const slow = { idFromName: () => ({}), getByName: name => {
    const object = exports.Images.getByName(name);
    return { improve: key => object.improve(key), async convert(...all) { await new Promise(done => setTimeout(done, 1000)); return object.convert(...all); } };
} };
// Objects that never have time for the smallest file, until ten minutes later
const now = Date.now.bind(Date), busy = { idFromName: () => ({}), getByName: name => {
    const object = exports.Images.getByName(name);
    return { renew: (...all) => object.renew(...all), async convert(...all) { const { data, contentType, tag } = await object.convert(...all); return { data, contentType, tag, unfinished: true }; } };
} };
const own = { test: () => "stays", async page(request, env) { return Response.json({ images: env.IMAGES ?? null, method: request.method, tag: request.headers.get("If-None-Match") }); } };
const sites = {
    vinext: vinext.withImages({ ...own, fetch: (request, env) => new URL(request.url).pathname.endsWith("/_next/image") ? source("vinext", request, env.ASSETS).then(counted) : own.page(request, env) }),
    hurried: vinext.withImages({ fetch: (request, env) => source("vinext", request, env.ASSETS) }, { patience: 50, objects: slow }),
    busy: vinext.withImages({ fetch: (request, env) => source("vinext", request, env.ASSETS) }, { objects: busy }),
    opennext: opennext.withImages({ ...own, async fetch(request, env) {
        if (!new URL(request.url).pathname.endsWith("/_next/image")) return own.page(request, env);
        const file = await source("opennext", request, env.ASSETS);
        if (!file.ok || file.headers.get("Content-Type") === "image/svg+xml") return file;
        const result = await env.IMAGES.input(file.body).transform({ width: 9, fit: "scale-down" }).output({ format: request.headers.get("Accept")?.includes("image/webp") ? "image/webp" : file.headers.get("Content-Type"), quality: 75 });
        // The stream itself, and not one with code in between
        if (result.image() !== file.body) seen.opennext++;
        return new Response(result.image(), { headers: { "Content-Type": result.contentType() } });
    } }, { effort: "balanced", quality: 60 }),
};
export default {
    fetch(request, own, context) {
        const env = { ...own, ASSETS: { fetch: asked => fetch(asked) } };
        const [, name] = new URL(request.url).pathname.split("/");
        if (name === "later") { Date.now = () => now() + 601_000; return new Response(); }
        return name === "asked" ? Response.json(asked) : name === "seen" ? Response.json(seen) : name === "test" ? new Response(sites.vinext.test() + sites.opennext.test()) : sites[name].fetch(request, env, context);
    },
};
