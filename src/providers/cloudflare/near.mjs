// Results for all data centers of a region. The cache of a data center comes first. The entrypoint Pictures is behind it, with Workers Cache in
// front of it, which also looks into a larger data center nearby. The Worker itself runs for each request, so whoever checks there who may see a picture still does.
import { exports } from "cloudflare:workers";
import { life, shared } from "../../serve/lifetime.mjs";
import { AGAIN, MADE, SOURCE } from "../../serve/notes.mjs";

// What an answer needs to get there, and how many bytes it has
const FROM = "X-Kotsubu-From", SIZE = "X-Kotsubu-Size", now = () => Math.floor(Date.now() / 1000);
/** A file that isn't the smallest one has a time from which somebody may look for a smaller one. It only stays there until then, because nobody can replace it. */
const brief = headers => headers.has(AGAIN) ? Math.ceil((parseInt(headers.get(AGAIN)) - Date.now()) / 1000) : Infinity;
// Without Workers Cache in front of it, as on your own computer, Pictures never has anything. So nobody asks it again.
let alone = false;
/** If others can have results from here */
export const ready = () => !alone && Boolean(exports.Pictures?.fetch) && Boolean(exports.Images?.getByName);

/** The name of the host doesn't count in Workers Cache, so it's a part of the path. */
const ask = (key, from) => { const { host, pathname } = new URL(key); return exports.Pictures.fetch(`https://kotsubu/${host}${pathname}`, from && { headers: { [FROM]: from } }); };

/** All of a file from there, or nothing. Nobody gets a part of it, also not the cache of this data center. */
export async function nearby(key) {
    const file = await ask(key), since = Number(file.headers.get(MADE)), says = JSON.parse(file.headers.get(SOURCE) ?? "{}").lifetime;
    if (!file.headers.has("Cf-Cache-Status")) alone = true;
    const age = Math.max(0, now() - since);
    if (!file.ok || !since || !says || life(says) <= age || brief(file.headers) <= 0) { await file.body?.cancel(); return; }
    const data = await file.arrayBuffer(), headers = new Headers;
    if (data.byteLength !== Number(file.headers.get(SIZE))) return;
    for (const name of ["Content-Type", "ETag", "Vary", "Accept-CH", "X-Content-Type-Options", AGAIN, MADE, SOURCE]) if (file.headers.has(name)) headers.set(name, file.headers.get(name));
    headers.set("Cache-Control", says);
    return new Response(data, { headers });
}

/** An object nearby keeps the file for a moment, because what runs behind Workers Cache can be another copy of this Worker, and only gets the address. */
export async function share(key, response, request) {
    const says = response.headers.get("Cache-Control") ?? "", most = Math.min(life(says), brief(response.headers));
    if (!shared(says) || !(most > 0)) return;
    const data = new Uint8Array(await response.arrayBuffer()), object = `${request.cf?.colo} results`, id = crypto.randomUUID();
    const headers = new Headers(response.headers);
    for (const [name, value] of [["Cache-Control", `public, max-age=${most}`], [SIZE, data.length]]) headers.set(name, value);
    await exports.Images.getByName(object).keep(id, data, Object.fromEntries(headers));
    // Somebody may have asked at the same time. Then both get the same answer, which is that there is nothing.
    for (let left = 2; left; left--) { const answer = await ask(key, `${id} ${object}`); await answer.arrayBuffer(); if (answer.ok) return; }
}

/** What Pictures answers if Workers Cache has nothing: a file that an object keeps right now, or that there is none */
export async function behind(request) {
    const [, id, object] = /^(\S+) (.+)$/.exec(request.headers.get(FROM) ?? "") ?? [], file = id && await exports.Images.getByName(object).kept(id);
    // Not "no-store": then a larger data center remembers that this address is nothing to keep, and wouldn't take the file later.
    return file ? new Response(file.data, { headers: file.headers }) : new Response(null, { status: 404, headers: { "Cache-Control": "max-age=0" } });
}
