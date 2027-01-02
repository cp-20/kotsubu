// Jobs, done right here
import { clean } from "../engine/clean.mjs";
import { nobodyChose } from "../engine/options.mjs";
import { KotsubuError } from "../errors.mjs";
import { opening, stepsOf } from "../engine/steps.mjs";
import { offered } from "./formats.mjs";
import { inLine } from "./line.mjs";

const lines = new WeakMap();
/** Large sources begin to become pictures while they come, and the others wait for each other. */
function converting(own) {
    if (!lines.has(own)) lines.set(own, inLine(own.functions.convert, { opens: opening(stepsOf(own.parts)) }));
    return lines.get(own);
}

export async function here({ task, options, formats, open }) {
    const { body, size } = await open();
    // Nobody can read it any more if this isn't possible.
    if (task === "clean") { const data = await clean(body); return data ? { data } : null; }
    const own = offered(formats);
    if (!own.functions[task]) throw new KotsubuError("UNSUPPORTED_FORMAT", `${task}() needs other formats, or the full kotsubu entry point.`);
    return await (task === "convert" ? converting(own)(body, options, size) : own.functions[task](body, options));
}

/** For a thread that has to answer others, too: without an effort that somebody has chosen, this is the fast one, and not the one for results that stay. */
export const quickly = job => here(job.task === "convert" && nobodyChose(job.options) ? { ...job, options: { ...job.options, effort: undefined, _: undefined } } : job);
