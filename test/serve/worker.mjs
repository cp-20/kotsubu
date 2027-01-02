import { env, exports } from "cloudflare:workers";
import { convert } from "./dist/worker.mjs";
import { cloudflare, Images } from "./dist/cloudflare.mjs";
import { comes } from "./dist/engine/objects.mjs";
import { serve } from "./dist/serve.mjs";
import { app } from "./app.mjs";

export { Images };
// An object that ends in the middle of the first call for each picture, like one without memory, and one that never answers anything else
const seen = new Set, pause = ms => new Promise(done => setTimeout(done, ms));
export class Dying extends Images {
    convert(key, ...all) {
        if (!seen.has(key)) { seen.add(key); this.ctx.abort("no memory left"); }
        return super.convert(key, ...all);
    }
}
/** One that ends when nobody waits for it */
export class Tired extends Images { improve() { this.ctx.abort("no memory left"); } }
/** One that never makes second files, so that the sources stay */
let held = 0;
export class Idle extends Images { improve() { held++; } }
/** One that writes down when it hears of a picture, and when the picture comes */
const soon = [];
export class Early extends Images {
    soon() { soon.push("soon"); }
    convert(...all) { soon.push("convert"); return super.convert(...all); }
}
/** One that takes its time, and one that never answers */
export class Slow extends Images { async convert(...all) { await new Promise(done => setTimeout(done, 1800)); return super.convert(...all); } }
export class Stuck extends Images { convert() { return new Promise(done => setTimeout(done, 60_000)); } }
/** The first one that gets a picture starts after the time that its name says, or is silent after its start. All write down what happened. */
const events = [];
let objects = 0;
class Uneven extends Images {
    #name = objects++;
    async begins(ms, key, body, options, size, lasts, started, asked) {
        const first = !seen.has(key), note = what => events.push([this.#name, what]);
        seen.add(key);
        if (first) await pause(ms);
        const told = Object.assign(async () => { const wanted = await started(); note(wanted ? "wanted" : "not wanted"); return wanted; }, { [Symbol.dispose]() { note("disposed"); started[Symbol.dispose](); } });
        const made = await super.convert(key, body, options, size, lasts, started && told, asked);
        note(made ? "made" : "nothing");
        return made;
    }
    async improve() {}
}
export class Late extends Uneven { convert(...all) { return this.begins(3000, ...all); } }
export class Never extends Uneven { convert(...all) { return this.begins(60_000, ...all); } }
export class Quiet extends Uneven { async convert(key, ...all) { const first = !seen.has(key), made = await this.begins(0, key, ...all); if (first) await pause(1500); return made; } }
/** The first three that get a picture can't start, also if somebody asks again, like some right after an upload. */
const broken = new Set;
export class Broken extends Uneven { convert(key, ...all) { const id = this.ctx.id.toString(); if (broken.size < 3) broken.add(id); if (broken.has(id)) throw new Error("internal error"); return this.begins(0, key, ...all); } }
export class Often extends Uneven { convert(...all) { return this.begins(0, ...all); } }
export class Dead extends Images { convert() { this.ctx.abort("no memory left"); } fetch() { this.ctx.abort("no memory left"); } }
/** These can't convert anything, but one of them can still take the camera's data out. */
let stripped = 0;
export class Simple extends Images { convert() { throw new Error("no"); } fetch(request) { stripped++; return super.fetch(request); } }
export class Mute extends Images { convert() { throw new Error("no"); } fetch() { return new Promise(() => {}); } }

const usual = app({ ORIGIN: env.ORIGIN, convert, ...cloudflare() }), said = [], onError = error => said.push(String(error));
// What workerd would write to the log of a Worker
const alone = [];
addEventListener("unhandledrejection", ({ reason }) => alone.push(String(reason)));
const make = name => serve({ ...cloudflare({ objects: exports[name] }), onError });
let often;
// Only this one knows which objects have answered before.
let early;
const ending = name => name === "Often" ? often ??= make(name) : name === "Early" ? early ??= make(name) : make(name);
export default {
    fetch(request) {
        const [, name, file] = new URL(request.url).pathname.split("/"), width = Number(new URL(request.url).searchParams.get("w"));
        if (name === "stripped") return Response.json(stripped);
        if (name === "events") return Response.json(events.splice(0));
        if (name === "begins") return request.arrayBuffer().then(start => Response.json(!!comes(new Uint8Array(start), 5 << 20)));
        if (name === "held") return Response.json(held);
        if (name === "alone") return Response.json(alone.splice(0));
        if (name === "soon") return Response.json(soon.splice(0));
        if (name === "said") return Response.json(said.splice(0));
        return ["Early", "Dying", "Dead", "Idle", "Tired", "Slow", "Stuck", "Late", "Never", "Quiet", "Often", "Broken", "Simple", "Mute"].includes(name) ? ending(name)(request, { source: `${env.ORIGIN}${file}?for=${name}`, width, ...["Slow", "Stuck"].includes(name) && { patience: "auto" } }) : usual(request);
    },
};
