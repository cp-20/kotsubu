import { exports } from "cloudflare:workers";
import { cloudflare, Images as Objects, Pictures as Entry } from "./dist/cloudflare.mjs";
import { Disk } from "./dist/providers/cloudflare/disk.mjs";
import { Kotsubu } from "./dist/worker.mjs";
import photo from "./photo.mjs";

const log = [], now = Date.now.bind(Date);
let days = 0, place = "AAA", busy = false;
export class Images extends Objects {
    #disk;
    #rows = 0;
    convert(...all) { log.push("make"); return super.convert(...all); }
    read(...all) { log.push("read"); return super.read(...all); }
    write(...all) { log.push("write"); return super.write(...all); }
    // As if visitors had come until there was no time left
    better(...all) { return busy ? undefined : super.better(...all); }
    /** Calls of the storage one after another, with the rows that Cloudflare counts */
    async disk(steps) {
        const { sql } = this.ctx.storage, out = [], add = n => { this.#rows += n; };
        const counted = { exec(...all) { const cursor = sql.exec(...all); return { toArray() { const found = cursor.toArray(); add(cursor.rowsWritten); return found; }, get rowsWritten() { return cursor.rowsWritten; } }; } };
        for (const [what, ...all] of steps) {
            if (what === "new") { await this.ctx.storage.deleteAll(); this.#disk = undefined; }
            this.#disk ??= new Disk(counted);
            this.#rows = 0;
            if (what === "day") days += all[0];
            else if (what === "write") { const [id, name, size, limits] = all; out.push({ value: this.#disk.write(id, name, new Uint8Array(size), { a: "b" }, limits), rows: this.#rows }); continue; }
            else if (what === "read") { out.push({ value: this.#disk.read(...all)?.data.byteLength, rows: this.#rows }); continue; }
            else if (what === "sums") { out.push({ value: this.#disk.sums(), rows: this.#rows }); continue; }
            else if (what === "erase") this.#disk.erase(...all);
            out.push({ rows: this.#rows });
        }
        return out;
    }
}
Date.now = () => now() + days * 86_400_000;

// Workers Cache, for all data centers together
const near = new Map;
export class Pictures extends Entry {
    async fetch(request) {
        const { pathname } = new URL(request.url), found = near.get(pathname), answer = (body, status, headers, says) => new Response(body, { status, headers: { ...Object.fromEntries(headers), "Cf-Cache-Status": says } });
        if (found) return answer(found.data, 200, found.headers, "HIT");
        const made = await super.fetch(request), data = await made.arrayBuffer();
        if (made.ok) near.set(pathname, { data, headers: new Headers(made.headers) });
        return answer(data, made.status, made.headers, "MISS");
    }
}
// Each data center has a cache of its own, and it can lose everything.
const { default: own } = caches, match = own.match.bind(own), put = own.put.bind(own);
let lost = 0;
const name = key => `${key}?${place}${lost}`;
own.match = key => match(name(key));
own.put = (key, response) => put(name(key), response);

const pictures = new Kotsubu(cloudflare({ keep: true }));
export default {
    async fetch(request) {
        const { pathname, searchParams } = new URL(request.url);
        if (pathname === "/disk") return Response.json(await exports.Images.getByName("a disk").disk(await request.json()));
        if (pathname === "/log") return Response.json(log.splice(0));
        if (pathname === "/busy") { busy = !busy; return new Response(); }
        if (pathname === "/lose") { lost++; return new Response(); }
        if (pathname === "/elsewhere") { place = "BBB"; return new Response(); }
        // Nobody nearby has anything any more.
        if (pathname === "/alone") { near.clear(); return new Response(); }
        const bytes = Uint8Array.fromBase64(photo), from = new Request(request.url, { headers: { Accept: "image/avif" }, cf: { colo: place } });
        return pictures.fetch(from, { source: () => new Response(bytes, { headers: { "Content-Type": "image/jpeg", ETag: '"1"', "Content-Length": bytes.length } }), width: Number(searchParams.get("w")) });
    },
};
