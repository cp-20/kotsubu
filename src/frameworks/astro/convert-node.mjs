// What the service and the endpoint for Astro need in Node.js: threads, so that many pictures can be made at the same time
import { Kotsubu } from "../../node.mjs";
import { node } from "../../providers/node/provider.mjs";
import { inside } from "../../serve/kotsubu.mjs";
import { build } from "./shared.mjs";

let own;
export async function convert(body, options) {
    own ??= inside(new Kotsubu(node()));
    // Nobody waits for a website that is being built, so there is time for the smallest files.
    return await own.provider.run({ task: "convert", key: crypto.randomUUID(), formats: own.formats, hurry: true, request: {}, options: { ...options, ...build.now && options._ && { effort: "small", _: undefined } }, open: async () => ({ body, size: body.length, once: true }) });
}
/** Answers with pictures for an endpoint */
export const answers = keep => inside(new Kotsubu(node({ ...typeof keep === "string" && { keep } }))).answer;
