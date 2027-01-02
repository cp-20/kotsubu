// Small websites that answer /_next/image as vinext and OpenNext do, with pictures of Kotsubu
import { env } from "cloudflare:workers";
import * as opennext from "./dist/opennext.mjs";
import * as vinext from "./dist/vinext.mjs";

export { Images } from "./dist/cloudflare.mjs";
const asked = {};
async function source(name, request) {
    const url = new URL(request.url).searchParams.get("url");
    asked[name] = (asked[name] ?? 0) + 1;
    if (url === "secret.jpg" && !request.headers.get("Cookie")) return new Response("Who are you?", { status: 401 });
    if (request.method !== "GET" || request.headers.has("If-None-Match") || request.headers.has("Range")) return new Response("Only ask for the whole file.", { status: 500 });
    return url ? fetch(env.ORIGIN + url) : new Response('"url" parameter is required', { status: 400, headers: { "X-Why": "url" } });
}
const own = { test: () => "stays", async page(request, env) { return Response.json({ images: env.IMAGES ?? null, method: request.method, tag: request.headers.get("If-None-Match") }); } };
const sites = {
    vinext: vinext.withImages({ ...own, fetch: (request, env) => new URL(request.url).pathname.endsWith("/_next/image") ? source("vinext", request) : own.page(request, env) }),
    opennext: opennext.withImages({ ...own, async fetch(request, env) {
        if (!new URL(request.url).pathname.endsWith("/_next/image")) return own.page(request, env);
        const file = await source("opennext", request);
        if (!file.ok || file.headers.get("Content-Type") === "image/svg+xml") return file;
        const result = await env.IMAGES.input(file.body).transform({ width: 9, fit: "scale-down" }).output({ format: "image/webp", quality: 75 });
        return new Response(result.image(), { headers: { "Content-Type": result.contentType() } });
    } }, { effort: "balanced", quality: 60 }),
};
export default {
    fetch(request, env, context) {
        const [, name] = new URL(request.url).pathname.split("/");
        return name === "asked" ? Response.json(asked) : name === "test" ? new Response(sites.vinext.test() + sites.opennext.test()) : sites[name].fetch(request, env, context);
    },
};
