// Results for all data centers of a region, as `cache` of serve(). The cache of a data center comes first. The entrypoint Pictures is behind it, with Workers Cache in
// front of it, which also looks into a larger data center nearby. The Worker itself runs for each request, so whoever checks there who may see a picture still does.
import { exports, waitUntil } from "cloudflare:workers";

// What an answer needs to get there, when its time has begun, how many bytes it has, and its own Cache-Control
const FROM = "X-Kotsubu-From", MADE = "X-Kotsubu-Made", SIZE = "X-Kotsubu-Size", SAYS = "X-Kotsubu-Says", now = () => Math.floor(Date.now() / 1000);
/** Most files of a data center nearby come within so many ms. After that, this one also begins to make the picture, and whoever is first has won. */
const PATIENCE = 40;
/** A file that isn't the smallest one has a time from which somebody may look for a smaller one. It only stays there until then, because nobody can replace it. */
const AGAIN = "X-Kotsubu-Again", brief = headers => headers.has(AGAIN) ? Math.ceil((parseInt(headers.get(AGAIN)) - Date.now()) / 1000) : Infinity;
// Without Workers Cache in front of it, as on your own computer, Pictures never has anything. So nobody asks it again.
let alone = false;
const ready = () => !alone && Boolean(exports.Pictures?.fetch) && Boolean(exports.Images?.getByName);

/** The name of the host doesn't count in Workers Cache, so it's a part of the path. */
const ask = (key, from) => { const { host, pathname } = new URL(key); return exports.Pictures.fetch(`https://kotsubu/${host}${pathname}`, from && { headers: { [FROM]: from } }); };

/** How long a shared cache may keep something */
const life = says => Number((/s-maxage\s*=\s*(\d+)/.exec(says) ?? /max-age\s*=\s*(\d+)/.exec(says))?.[1] ?? 0);
const changed = (says, how) => says.replace(/((?:s-maxage|max-age)\s*=\s*)(\d+)/g, (_, name, n) => name + how(Number(n)));

/** All of a file from there, or nothing. Nobody gets a part of it, also not the cache of this data center. */
async function whole(key) {
    const file = await ask(key), since = Number(file.headers.get(MADE)), says = file.headers.get(SAYS);
    if (!file.headers.has("Cf-Cache-Status")) alone = true;
    const age = Math.max(0, now() - since);
    if (!file.ok || !since || !says || life(says) <= age || brief(file.headers) <= 0) { await file.body?.cancel(); return; }
    const data = await file.arrayBuffer(), headers = new Headers;
    if (data.byteLength !== Number(file.headers.get(SIZE))) return;
    for (const name of ["Content-Type", "ETag", "Vary", "Accept-CH", "X-Content-Type-Options", AGAIN]) if (file.headers.has(name)) headers.set(name, file.headers.get(name));
    // The rest of its time, or it would live twice as long here.
    headers.set("Cache-Control", changed(says, n => Math.max(0, n - age)));
    return new Response(data, { headers });
}

async function nearby(key, begin) {
    let timer;
    try {
        return await Promise.race([whole(key), new Promise(done => { timer = setTimeout(() => begin().then(() => done(), () => done()), PATIENCE); })]);
    } catch {} finally { clearTimeout(timer); }
}

/** `place` says which object is near. It keeps a file for a moment, because what runs behind Workers Cache can be another copy of this Worker, and only gets the address. */
async function share(key, response, place) {
    const says = response.headers.get("Cache-Control") ?? "", most = Math.min(life(says), brief(response.headers));
    if (/no-store|no-cache|private/.test(says) || !(most > 0)) return;
    const data = new Uint8Array(await response.arrayBuffer()), object = `${place} results`, id = crypto.randomUUID();
    await exports.Images.getByName(object).keep(id, data, { ...Object.fromEntries(response.headers), "cache-control": `public, max-age=${most}`, [SAYS]: says, [MADE]: String(now()), [SIZE]: String(data.length) });
    // Somebody may have asked at the same time. Then both get the same answer, which is that there is nothing.
    for (let left = 2; left; left--) { const answer = await ask(key, `${id} ${object}`); await answer.arrayBuffer(); if (answer.ok) return; }
}

/** `place()` is the name of this data center. */
export const near = place => ({
    async match(key, begin) {
        const found = await caches.default.match(key);
        // Only who also says how to begin asks for a picture. Notes stay here.
        if (found || !begin || !ready()) return found;
        const file = await nearby(key, begin);
        if (file) waitUntil(caches.default.put(key, file.clone()).catch(() => {}));
        return file;
    },
    put: (key, response) => caches.default.put(key, response),
    // Only the last file, as Workers Cache keeps the first one that it gets. Problems only stay in one data center.
    async share(key, response) { if (ready()) await share(key, response, place()).catch(() => {}); },
});
/** If others can have results from here */
near.ready = ready;

/** What Pictures answers if Workers Cache has nothing: a file that an object keeps right now, or that there is none */
export async function behind(request) {
    const [, id, object] = /^(\S+) (.+)$/.exec(request.headers.get(FROM) ?? "") ?? [], file = id && await exports.Images.getByName(object).kept(id);
    // Not "no-store": then a larger data center remembers that this address is nothing to keep, and wouldn't take the file later.
    return file ? new Response(file.data, { headers: file.headers }) : new Response(null, { status: 404, headers: { "Cache-Control": "max-age=0" } });
}
