// Threads for conversions. This doesn't know which kind of threads they are: `start(on)` makes one. It has
// send(message, moved), hold(busy) and end(), and calls on.message() and on.gone().
import { KotsubuError } from "../../errors.mjs";
import { Source, readInput } from "../../engine/input.mjs";
import { sending } from "./pieces.mjs";

/** If there is only one thread, a late job begins after so many ms without a visitor. Somebody who scrolls comes back sooner, and would wait for it. */
const ALONE = 2000;
/** Late jobs keep their sources in memory. After so many ms, there was no time for them. */
const PATIENCE = 60_000;
// A new thread needs about 120 ms of a CPU more for its first pictures than a warm one. So up to 32 pictures at once were ready later with 16 threads than with FEW. Each time
// that there has been more work than threads for STEP ms, there can be one more.
const FEW = 4, STEP = 200;

/**
 * Each of up to `count` threads works on one job at a time, and starts when somebody needs it. `late` jobs are those that nobody waits for: they take at most half of the
 * threads, and only those that no visitor needs, whose number is `visitors()`. They give nothing if there is no time for them. Threads end after `rest` ms without any work.
 */
export function team(start, count, { visitors = () => 0, rest } = {}) {
    const all = [], waiting = [], late = [], most = Math.max(1, count >> 1);
    let resting = 0, last = 0, left = -Infinity, timer, soon, since;
    // No picture waits behind a late job, which can take more than a second.
    const load = own => own.job?.late ? Infinity : own.sources.size + (own.job ? 1 : 0);
    /** Whether one more thread may start for somebody who waits. Those with late jobs don't count. */
    const more = () => all.length < count && all.length - resting < FEW + (since === undefined ? 0 : Math.floor((performance.now() - since) / STEP));
    function add() {
        // `job` is what it works on, and `sources` are its pictures that are still coming.
        const own = { job: undefined, sources: new Map() };
        own.thread = start({ message: answer => hear(own, answer), gone: error => gone(own, error) });
        all.push(own);
        return own;
    }
    function gone(own, error) {
        const at = all.indexOf(own);
        if (at < 0) return;
        all.splice(at, 1);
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
    function hear(own, { source, code, message, result }) {
        if (source) {
            const one = own.sources.get(source);
            if (result || code) one?.end({ result, error: code && new KotsubuError(code, message) });
            else one?.took();
        } else finish(own, job => code ? job.reject(new KotsubuError(code, message)) : job.resolve(result));
    }
    /** If a late job can begin. With one thread, somebody asks again when it may be time for that. */
    function calm() {
        if (!late.length || resting >= most || visitors() + resting >= count) return false;
        const wait = count > 1 ? 0 : left + ALONE - Date.now();
        clearTimeout(soon);
        if (wait > 0) (soon = setTimeout(next, wait)).unref?.();
        return wait <= 0;
    }
    function next() {
        while (late[0]?.since < Date.now() - PATIENCE) late.shift().resolve();
        while (waiting.length || calm()) {
            // A late job gets one of its own, and not one whose pictures are still coming.
            const own = all.find(own => !own.job && !own.sources.size) ?? ((waiting.length ? more() : all.length < count) ? add() : all.find(own => !own.job));
            if (!own) break;
            const { work, moved, ...job } = (waiting.length ? waiting : late).shift();
            own.job = job;
            if (job.late) resting++;
            try { own.thread.send(work, moved); } catch (cause) { finish(own, job => job.reject(new KotsubuError("INVALID_OPTIONS", "Threads can't get these options.", { cause }))); }
        }
        since = waiting.length || all.some(own => !own.job?.late && load(own) > 1) ? since ?? performance.now() : undefined;
        for (const own of all) own.thread.hold(own.sources.size > 0 || !!own.job && !own.job.late);
        clearTimeout(timer);
        if (rest && all.length && all.every(own => !own.job && !own.sources.size)) {
            timer = setTimeout(() => { for (const { thread } of all.splice(0)) thread.end(); }, rest);
            timer.unref?.();
        }
    }
    /** `work` is what the thread gets, and `moved` are the buffers in it that nobody else needs. */
    const run = (work, { moved = [], late: later = false } = {}) => new Promise((resolve, reject) => { (later ? late : waiting).push({ work, moved, late: later, since: Date.now(), resolve, reject }); next(); });
    /** The same for a Source. It can take long to come, so its thread also works on other pictures meanwhile, but not behind a late job, which can take more than a second. */
    async function arriving(work, source) {
        const head = new Uint8Array(await source.next());
        let own = all.reduce((a, b) => a && load(a) <= load(b) ? a : b, undefined);
        if (!own || load(own) && more()) own = add();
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
    return Object.assign(run, { arriving, /** There is one visitor less. */ next() { left = Date.now(); next(); } });
}

/** The functions of the package, which work in at most `most()` threads here. `opens` says which sources begin while they come, see readInput(). */
export function functions(start, most, rest, opens) {
    let own;
    const all = () => own ??= team(start, most(), { rest });
    const run = operation => async (input, options, formats) => {
        const bytes = await readInput(input, { opens: operation === "convert" ? opens : undefined });
        if (bytes instanceof Source) return all().arriving({ options, formats }, bytes);
        const whole = bytes.length === bytes.buffer.byteLength, mine = !!(input.getReader || input.arrayBuffer);
        // Bytes of the caller stay there, and a part of a large buffer would take all of it along. slice() of a Buffer makes no copy.
        const own = mine || whole ? bytes : new Uint8Array(bytes);
        return all()({ operation, input: own, options, formats }, { moved: mine || !whole ? [own.buffer] : [] });
    };
    return { convert: run("convert"), optimize: run("optimize"), metadata: run("metadata"), placeholder: run("placeholder"), warmUp: async options => { await all()({ operation: "warmUp", options }); } };
}
