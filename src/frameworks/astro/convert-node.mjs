// What the service for Astro needs in Node.js: threads, so that many pictures can be made at the same time
import { patiently } from "../../engine/options.mjs";
import { threads } from "../../nodejs.mjs";
import { build } from "./shared.mjs";

let heavy;
export function convert(body, options) {
    heavy ??= threads();
    // Nobody waits for a website that is being built, so there is time for the smallest files.
    return heavy({ key: Symbol(), body, size: body.length, options: patiently({ ...build.now && { effort: "small" }, ...options }) });
}
