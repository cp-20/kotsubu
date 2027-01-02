// The Durable Object that makes pictures, and what connects data centers
import { DurableObject, WorkerEntrypoint, exports } from "cloudflare:workers";
import { clean } from "../../engine/clean.mjs";
import { opening, stepsOf } from "../../engine/steps.mjs";
import { KotsubuError } from "../../errors.mjs";
import { digest } from "../../serve/answer.mjs";
import { offered } from "../../serve/formats.mjs";
import { kept } from "../../serve/kept.mjs";
import { held, later, smallest } from "../../serve/later.mjs";
import { inLine } from "../../serve/line.mjs";
import { quiet } from "../../serve/quiet.mjs";
import { Disk } from "./disk.mjs";
import { behind } from "./near.mjs";
import { LATE } from "./provider.mjs";

// For all objects of this thread together. With a shorter rest, somebody who scrolls waits for second files between two pictures. With 2 s, there is still so much to do
// when the next page comes that more visitors wait, and fewer pictures get a second file in time. A Worker ends 30 s after its answer, and has to put the first file into the cache before that if there is no second one.
const { visit, spare } = quiet({ rest: 500, patience: 20_000 });
// Sources that wait for their second file, for all objects of this thread together, as they share its 128 MB. Whoever finds no room doesn't wait for it.
const MOST_LATER = 24 << 20, stock = new Set();
/** Who has the turn for a file that needs most of the memory of this thread, for all of its objects */
export const large = {};
// One that is still coming has the same bytes as its picture, which counts already.
large.besides = () => held([...stock].filter(one => one.size === undefined));
/** A name as a number that JavaScript and SQLite both have */
const place = async name => parseInt((await digest(new TextEncoder().encode(name))).slice(0, 13), 16);
/** What a visitor needs, and a name for the header ETag, which takes too long for a Worker */
const tagged = async ({ data, contentType, tag, unfinished, rough }) => ({ data, contentType, tag: tag ?? await digest(data), ...unfinished && { unfinished }, ...rough && { rough } });
/** Errors lose their properties on the way, so the code is a part of the result. */
const safely = async work => { try { return await work(); } catch (error) { return { code: error.code ?? "CODEC_ERROR", message: error.message }; } };

/** The second file, from the object with the name `where`. Nothing if that one has no time, or can't start. */
async function elsewhere(source, options, formats, where) {
    const made = await exports.Images.getByName(where).alone(source, options, formats, source.length).catch(() => {});
    if (made?.code) throw new KotsubuError(made.code, made.message);
    return made;
}

/** What an object does with the same formats */
function working(formats) {
    const { functions, parts } = offered(formats), { convert } = functions;
    /**
     * Large sources begin to become pictures while they come, but not GIF files: these take seconds of CPU time. With 20 of them at once, pieces of the others
     * waited so long for the thread that Cloudflare ended the object ("Requests queued for too long") for one in seven. It was also one in 120 if only the first one began early, and one in eight with 16 objects only for them.
     */
    const line = { opens: opening(stepsOf(parts.filter(part => part.reads !== "gif"))), large };
    const two = later({ first: convert, most: MOST_LATER, stock, second: (source, options, where) => elsewhere(source, options, formats, where) }), first = inLine(two.make, line);
    return {
        functions, two,
        make: kept((...picture) => safely(() => visit(async () => await tagged(await first(...picture))))),
        plain: inLine(convert, line),
        alone: inLine((source, options) => convert(source, smallest(options)), line),
    };
}

/** Export this class from the main module, and name it in the migrations of the Worker. */
export class Images extends DurableObject {
    #results = new Map();
    #working = new Map();
    #files;
    get #disk() { return this.#files ??= new Disk(this.ctx.storage.sql); }
    #with(formats) { if (!this.#working.has(formats)) this.#working.set(formats, working(formats)); return this.#working.get(formats); }
    /**
     * A file for a visitor. Until there is a second one, this object has the answer for all. `later` is the name of the object that makes that one, if somebody wants it.
     * Then the answer has a function `better`, which gives the smaller file: null if there is none, and nothing if there was no time for it. Cloudflare doesn't count a call of it as one more request.
     */
    async convert(key, body, options, formats, size, later, started, asked) {
        if (started) {
            // Whoever has asked wants to know that this object runs. After a while, another one may have the work, but until then, nobody has to wait for the answer.
            const wanted = started().catch(() => false).finally(() => started[Symbol.dispose]?.());
            if (Date.now() - asked > LATE / 2 && !await wanted) { body.cancel?.().catch(() => {}); return; }
        }
        return await safely(async () => {
            const { two, make } = this.#with(formats), before = two.find(key), better = () => safely(async () => { const made = await two.improve(key); return made && await tagged(made); });
            if (before) { body.cancel?.().catch(() => {}); const { rough, ...file } = await tagged(before); return { ...file, ...rough && { better } }; }
            const made = await make(key, body, { key, options, improve: later }, size);
            return made.data && two.find(key)?.rough ? { ...made, better } : made;
        });
    }
    /** The smallest file, as the second one or for a cache that only has the first one. Nobody reads the source before there is time for it, and without time, there is nothing. */
    async alone(body, options, formats, size) {
        let begun;
        try {
            return await safely(async () => { const made = await spare(() => { begun = true; return this.#with(formats).alone(body, options, size); }); return made && await tagged(made); });
        } finally { if (!begun) body.cancel?.().catch(() => {}); }
    }
    /** All that a function of the package gives, for somebody who isn't a visitor */
    async work(task, body, options, formats, size) {
        return await safely(() => visit(async () => { const { plain, functions } = this.#with(formats); return await (task === "convert" ? plain(body, options, size) : functions[task](body, options)); }));
    }
    /** The picture in this request without what the camera has written. As a method with a name, the log of Cloudflare would call it "canceled", also if everything has arrived. */
    async fetch({ body }) {
        const stripped = body && await visit(() => clean(body));
        return new Response(stripped, { status: stripped ? 200 : 415 });
    }
    /** There will be a picture soon. Nothing more than the start of this object has to happen. */
    soon() {}
    /** A result, for a moment, until Workers Cache has it */
    keep(id, data, headers) {
        this.#results.set(id, { data, headers });
        setTimeout(() => this.#results.delete(id), 10_000);
    }
    kept(id) { return this.#results.get(id); }
    /** Files that stay */
    async read(name) { return this.#disk.read(await place(name), name); }
    async write(name, data, headers, limits) { return this.#disk.write(await place(name), name, data, headers, limits); }
    async erase(name) { this.#disk.erase(await place(name)); }
}

/** Also export this class, and turn Workers Cache on for it. Then data centers near each other share their results. */
export class Pictures extends WorkerEntrypoint {
    fetch(request) { return behind(request); }
}
