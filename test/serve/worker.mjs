import { env, exports } from "cloudflare:workers";
import { convert } from "./dist/worker.mjs";
import { cloudflare, Images } from "./dist/cloudflare.mjs";
import { serve } from "./dist/serve.mjs";
import { app } from "./app.mjs";

export { Images };
// An object that ends in the middle of the first call for each picture, like one without memory, and one that never answers anything else
const seen = new Set;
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
/** One that takes its time, and one that never answers */
export class Slow extends Images { async convert(...all) { await new Promise(done => setTimeout(done, 1800)); return super.convert(...all); } }
export class Stuck extends Images { convert() { return new Promise(done => setTimeout(done, 60_000)); } }
export class Dead extends Images { convert() { this.ctx.abort("no memory left"); } }

const usual = app({ ORIGIN: env.ORIGIN, convert, ...cloudflare() }), said = [], onError = error => said.push(String(error));
// What workerd would write to the log of a Worker
const alone = [];
addEventListener("unhandledrejection", ({ reason }) => alone.push(String(reason)));
const ending = name => serve({ ...cloudflare({ objects: exports[name] }), onError });
export default {
    fetch(request) {
        const [, name, file] = new URL(request.url).pathname.split("/"), width = Number(new URL(request.url).searchParams.get("w"));
        if (name === "held") return Response.json(held);
        if (name === "alone") return Response.json(alone.splice(0));
        if (name === "said") return Response.json(said.splice(0));
        return ["Dying", "Dead", "Idle", "Tired", "Slow", "Stuck"].includes(name) ? ending(name)(request, { source: env.ORIGIN + file, width, ...name.startsWith("S") && { patience: "auto" } }) : usual(request);
    },
};
