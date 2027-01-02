import { env, exports } from "cloudflare:workers";
import { cloudflare, Images as Objects, Pictures as Entry } from "./dist/cloudflare.mjs";
import { Kotsubu } from "./dist/worker.mjs";

const log = [], places = [], note = what => { log.push(what); }, pause = ms => new Promise(done => setTimeout(done, ms));
export class Images extends Objects {
    convert(...all) { note("convert"); places.push(["visitor", this.ctx.id.toString()]); return super.convert(...all); }
    /** With bytes, it's the second file of a picture that another object has just made. */
    alone(source, ...all) {
        note(source.getReader ? "alone" : "second");
        places.push(["second", this.ctx.id.toString()]);
        if (mode === "dies") this.ctx.abort("no memory left");
        // As if visitors had come until there was no time left
        return mode === "busy" ? undefined : super.alone(source, ...all);
    }
}

// Workers Cache as we have seen it on Cloudflare: what is called "no-store" stays nothing to keep, and the host and the headers don't count.
const stored = new Map, never = new Set;
let mode = "on";
export class Pictures extends Entry {
    async fetch(request) {
        note("ask");
        if (mode === "off") return super.fetch(request);
        if (mode === "stuck") await pause(5000);
        await pause(mode === "slow" ? 700 : mode === "later" ? 100 : 10);
        note("answer");
        if (mode === "broken") throw new Error("no");
        const { pathname } = new URL(request.url), found = stored.get(pathname), answer = (body, { status, headers }, says) => new Response(body, { status, headers: { ...Object.fromEntries(headers), "Cf-Cache-Status": says } });
        // As if it had been there for 1000 s already
        if (found && mode === "old") for (const [name, ago] of [["X-Kotsubu-Made", 1000], ["X-Kotsubu-Again", 1e6]]) if (found.headers.has(name)) found.headers.set(name, found.headers.get(name).replace(/^\d+/, time => time - ago));
        // Only a part of it comes, with an error after that, or without one.
        const half = found?.data.slice(0, found.data.byteLength / 2);
        if (found && mode === "torn") return answer(half, found, "HIT");
        if (found && mode === "cut") return answer(new ReadableStream({ start(to) { to.enqueue(new Uint8Array(half)); }, async pull(to) { await pause(5); to.error(new Error("gone")); } }), found, "HIT");
        if (found) return answer(found.data, found, "HIT");
        const made = await super.fetch(request), data = await made.arrayBuffer(), says = made.headers.get("Cache-Control");
        if (/no-store|private/.test(says)) never.add(pathname);
        else if (!never.has(pathname) && !/max-age=0/.test(says)) { note(`kept ${pathname} for ` + /max-age=(\d+)/.exec(says)[1]); stored.set(pathname, { data, status: made.status, headers: new Headers(made.headers) }); }
        return answer(data, made, never.has(pathname) ? "BYPASS" : "MISS");
    }
}
// Another data center has nothing in its own cache.
let elsewhere = false, aged = false;
const { default: own } = caches, match = own.match.bind(own);
own.match = async key => {
    const found = elsewhere ? undefined : await match(key), when = found?.headers.get("X-Kotsubu-Again");
    if (!when || !aged) return found;
    // As if ten minutes had passed
    const later = new Response(found.body, found);
    later.headers.set("X-Kotsubu-Again", when.replace(/^\d+/, time => time - 600_000));
    return later;
};

const servers = {};
export default {
    async fetch(request) {
        const url = new URL(request.url), [, what, file] = url.pathname.split("/"), get = name => url.searchParams.get(name);
        if (what === "log") return Response.json(log.splice(0));
        if (what === "places") return Response.json(places.splice(0));
        if (what === "set") { mode = get("mode") ?? mode; elsewhere = get("elsewhere") === "yes"; aged = get("aged") === "yes"; return new Response(); }
        // Somebody's own code, which runs before every picture
        if (what === "secret" && request.headers.get("Cookie") !== "friend=yes") return new Response(null, { status: 401 });
        const source = async () => { note("source"); const answer = await fetch(env.ORIGIN + file); note("source is here"); return get("says") ? new Response(answer.body, { headers: { "Content-Type": answer.headers.get("Content-Type"), "Cache-Control": get("says") } }) : answer; };
        // Each one is like a new copy of the Worker.
        return (servers[get("copy") ?? ""] ??= new Kotsubu(cloudflare(), { onError() {} })).fetch(request, { source, width: Number(get("w")), ...get("effort") && { effort: get("effort") } });
    },
};
