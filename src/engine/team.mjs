// Threads for whole conversions, and for the cells of photos that other threads work on. This doesn't know which kind of threads they are: `start(on)` makes one. It has
// send(message, moved), hold(busy) and end(), and calls on.message() and on.gone().
import { KotsubuError } from "../errors.mjs";
import { Source, readInput } from "./input.mjs";
import { sending } from "./pieces.mjs";

/** More threads hardly make a photo of a phone faster, but each of them needs about 14 MB in Node.js. */
const MOST = 4;
/** So many cells wait in a thread. Then the next one is there when it's ready. */
const DEPTH = 3;

/**
 * Each of up to `count` threads works on one job at a time, and starts when somebody needs it. `late` jobs are those that nobody waits for: they take at most half of the
 * threads, and only those that no visitor needs, whose number is `visitors()`. With `grows`, threads also start for cells. They end after `rest` ms without any work.
 */
export function team(start, count, { visitors = () => 0, grows = false, rest } = {}) {
    const all = [], waiting = [], late = [], cells = [], most = Math.max(1, count >> 1);
    let resting = 0, last = 0, timer;
    const free = own => !own.job && !own.cells.size;
    function add() {
        // `asks` is how many of its own cells it waits for, and `cells` are those of others that it has. `sources` are its pictures that are still coming.
        const own = { asks: 0, cells: new Map(), sources: new Map() };
        own.thread = start({ message: answer => hear(own, answer), gone: error => gone(own, error) });
        all.push(own);
        return own;
    }
    function gone(own, error) {
        const at = all.indexOf(own);
        if (at < 0) return;
        all.splice(at, 1);
        for (const give of own.cells.values()) give();
        const ended = new KotsubuError("CODEC_ERROR", "The thread has ended.", { cause: error });
        for (const source of own.sources.values()) source.end({ error: ended });
        finish(own, job => job.reject(ended));
    }
    function finish(own, settle) {
        const { job } = own;
        own.job = undefined;
        if (job?.late) resting--;
        if (job) settle(job);
        next();
    }
    function hear(own, { cell, id, made, source, code, message, result }) {
        if (source) {
            const one = own.sources.get(source);
            if (result || code) one?.end({ result, error: code && new KotsubuError(code, message) });
            else one?.took();
        } else if (cell) {
            // One of its cells for the others, or for itself
            own.asks++;
            cells.push({ cell, give: made => { own.asks--; own.thread.send({ id, made }, made ? [made.buffer] : []); } });
            next();
        } else if (id) {
            own.cells.get(id)?.(made);
            own.cells.delete(id);
            next();
        } else finish(own, job => code ? job.reject(new KotsubuError(code, message)) : job.resolve(result));
    }
    function next() {
        while (waiting.length || late.length && resting < most && visitors() + resting < count) {
            const own = all.find(own => free(own) && !own.sources.size) ?? (all.length < count ? add() : all.find(free));
            if (!own) break;
            const { work, moved, ...job } = (waiting.length ? waiting : late).shift();
            own.job = job;
            if (job.late) resting++;
            // How many others could help right now
            const others = job.late || waiting.length ? 0 : all.filter(free).length + (grows ? count - all.length : 0);
            try { own.thread.send({ ...work, others }, moved); } catch (cause) { finish(own, job => job.reject(new KotsubuError("INVALID_OPTIONS", "Threads can't get these options.", { cause }))); }
        }
        while (cells.length) {
            // The one that waits for these cells can decode some, too. But it has to join them.
            const load = own => own.cells.size + (own.job ? 1 : 0), able = all.filter(own => (!own.job || own.asks) && load(own) < DEPTH);
            let own = able.reduce((a, b) => a && load(a) <= load(b) ? a : b, undefined);
            if (grows && all.length < count && (!own || load(own))) own = add();
            if (!own) break;
            const { cell, give } = cells.shift(), id = own.id = (own.id ?? 0) + 1;
            own.cells.set(id, give);
            own.thread.send({ id, cell }, [cell.file.buffer]);
        }
        for (const own of all) own.thread.hold(own.sources.size > 0 || !free(own) && !own.job?.late);
        clearTimeout(timer);
        if (rest && all.length && all.every(own => free(own) && !own.sources.size)) {
            timer = setTimeout(() => { for (const { thread } of all.splice(0)) thread.end(); }, rest);
            timer.unref?.();
        }
    }
    /** `work` is what the thread gets, and `moved` are the buffers in it that nobody else needs. `next` is for when there are fewer visitors. */
    const run = (work, { moved = [], late: later = false } = {}) => new Promise((resolve, reject) => { (later ? late : waiting).push({ work, moved, late: later, resolve, reject }); next(); });
    /** The same for a Source. It can take long to come, so its thread also works on other pictures meanwhile. */
    async function arriving(work, source) {
        const head = new Uint8Array(await source.next()), load = own => own.sources.size + (own.job ? 1 : 0);
        let own = all.reduce((a, b) => a && load(a) <= load(b) ? a : b, undefined);
        if (!own || load(own) && all.length < count) own = add();
        const id = ++last, { promise, resolve, reject } = Promise.withResolvers();
        const send = ({ piece }, moved) => own.thread.send({ source: id, piece }, moved);
        async function end({ result, error }) {
            if (!own.sources.delete(id)) return;
            next();
            try { await pieces.end(); } catch (broken) { error ??= broken; }
            if (error) reject(error); else resolve(result);
        }
        try { own.thread.send({ ...work, source: id, size: source.size, head }, [head.buffer]); } catch (cause) { source.stop(); throw new KotsubuError("INVALID_OPTIONS", "Threads can't get these options.", { cause }); }
        const pieces = sending(source, send, error => { send({}); end({ error }); });
        own.sources.set(id, { took: pieces.took, end });
        next();
        return promise;
    }
    return Object.assign(run, { next, arriving });
}

/** The functions of the package, which work in threads here. `cpus()` is how many the computer has. `opens` says which sources begin while they come, see readInput(). */
export function functions(start, cpus, rest, opens) {
    let own;
    const all = () => own ??= team(start, Math.max(1, Math.min(MOST, cpus() - 1)), { grows: true, rest });
    const run = operation => async (input, options) => {
        const bytes = await readInput(input, { opens: operation === "convert" ? opens : undefined });
        if (bytes instanceof Source) return all().arriving({ options }, bytes);
        const whole = bytes.length === bytes.buffer.byteLength, mine = !!(input.getReader || input.arrayBuffer);
        // Bytes of the caller stay there, and a part of a large buffer would take all of it along. slice() of a Buffer makes no copy.
        const own = mine || whole ? bytes : new Uint8Array(bytes);
        return all()({ operation, input: own, options }, { moved: mine || !whole ? [own.buffer] : [] });
    };
    return { convert: run("convert"), optimize: run("optimize"), metadata: run("metadata"), placeholder: run("placeholder"), warmUp: async options => { await all()({ operation: "warmUp", options }); } };
}
