// The Worker of streams.test.mjs: makes a stream of the kind in the path from the body, and reads it.
import { optimize } from "./dist/lite-worker.mjs";
import { arrival } from "./dist/engine/arriving.mjs";
import { readInput } from "./dist/engine/input.mjs";

const { follow, open } = arrival();
const type = "bytes", PART = 7000, pause = ms => new Promise(f => setTimeout(f, ms));
let reads = 0, arrives = false;
const { readAtLeast } = ReadableStreamBYOBReader.prototype;
ReadableStreamBYOBReader.prototype.readAtLeast = function (count, buffer) {
    reads++;
    // A stream that somebody made can look into the buffer, so nothing of another file may be there.
    if (!arrives && buffer.some(value => value)) throw new Error("The buffer isn't empty.");
    return readAtLeast.call(this, count, buffer);
};

// Gives a part of the file each time that somebody asks.
function parts(file, end, more) {
    let at = 0;
    return new ReadableStream({
        ...more,
        pull(c) {
            if (at >= file.length) return end(c);
            c.enqueue(file.slice(at, at += PART));
        },
    });
}
async function all(c, file, wait) {
    for (let i = 0; i < file.length; i += 50 * PART) {
        await wait?.();
        c.enqueue(file.slice(i, i + 50 * PART));
    }
    c.close();
}
const close = c => c.close(), fail = c => c.error(new Error("transport"));

const sources = {
    blob: file => new Blob([file]).stream(),
    response: file => new Response(file).body,
    transform: (_, request) => request.body.pipeThrough(new TransformStream()),
    tee(_, request) {
        const [one, other] = request.body.tee();
        other.cancel().catch(() => {});
        return one;
    },
    // The end doesn't answer a reader that waits with a buffer, although the rules ask for it.
    made: file => parts(file, close, { type }),
    "made-start": file => new ReadableStream({ type, start: c => all(c, file) }),
    "made-later": file => new ReadableStream({ type, start: c => { all(c, file, () => pause(1)); } }),
    "made-chunks": file => parts(file, close, { type, autoAllocateChunkSize: 1000 }),
    // Writes into the buffer of the reader.
    "made-fills"(file) {
        let at = 0;
        return new ReadableStream({ type, pull(c) {
            const { view } = c.byobRequest, n = Math.min(PART, view.byteLength, file.length - at);
            if (!n) c.close();
            else new Uint8Array(view.buffer, view.byteOffset, n).set(file.subarray(at, at += n));
            c.byobRequest.respond(n);
        } });
    },
    "made-fails": file => parts(file, fail, { type }),
    ordinary: file => parts(file, close),
    fails: file => parts(file, fail),
    // Knows nothing of other readers.
    foreign(file) {
        const reader = parts(file, close).getReader();
        return { locked: false, getReader: () => ({ read: () => reader.read(), cancel: async () => {}, releaseLock() {} }) };
    },
    empty: () => new Blob([]).stream(),
    words: () => new ReadableStream({ start(c) { c.enqueue("words"); } }),
    nothing: () => ({ locked: false, getReader: () => ({}) }),
    async cancelled(_, request) {
        await request.body.cancel();
        return request.body;
    },
    async used(file) {
        const stream = new Blob([file]).stream();
        await readInput(stream);
        return stream;
    },
    locked(file) {
        const stream = new Blob([file]).stream();
        stream.getReader();
        return stream;
    },
};

const about = async data => ({ bytes: data.length, digest: new Uint8Array(await crypto.subtle.digest("SHA-256", data)).toHex() });

// Several files, whose bytes are only looked at when all of them are there
async function several(order, request) {
    const whole = new Uint8Array(await request.arrayBuffer()), files = [];
    let at = 0;
    for (const n of request.headers.get("sizes").split(",").map(Number)) files.push(whole.slice(at, at += n));
    const load = file => readInput(sources["made-later"](file)), all = [];
    if (order === "together") all.push(...await Promise.all(files.map(load)));
    else for (const file of files) all.push(await load(file));
    return Promise.all(all.map(about));
}

// Take a stream piece by piece. `until`: after so many bytes, somebody needs all of them at once.
async function collected(stream, { size, until = Infinity }) {
    let heads = 0;
    const input = await readInput(stream, { size, opens: (head, sure) => sure >= 1 << 20 && (heads++, head.length > 0) && open });
    if (input instanceof Uint8Array) return { data: input, pieces: 0 };
    const pieces = [], all = () => { const data = new Uint8Array(pieces.reduce((n, p) => n + p.length, 0)); let at = 0; for (const p of pieces) { data.set(p, at); at += p.length; } return data; };
    let ends = 0;
    const result = await follow(input, {
        take(bytes, ended) {
            if (input.used >= until) return { again: (pieces.push(bytes.slice()), all()) };
            if (ended) return { data: all() };
            pieces.push(bytes.slice());
        },
        end() { ends++; },
    });
    if (heads !== 1 || ends !== 1) throw new Error("Only once");
    return { data: result.again ? await input.all(result.again) : result.data, pieces: pieces.length, head: pieces[0].length };
}

async function read(name, request) {
    const count = { given: 0, cancelled: false };
    let stream;
    if (name === "request") stream = request.body;
    else if (name === "endless") stream = new ReadableStream({
        type,
        pull(c) {
            c.enqueue(new Uint8Array(1 << 16));
            count.given += 1 << 16;
        },
        cancel() { count.cancelled = true; },
    });
    else {
        // Some use the body itself.
        const own = ["tee", "transform", "cancelled"].includes(name);
        stream = await sources[name](own ? undefined : new Uint8Array(await request.arrayBuffer()), request);
    }
    reads = 0;
    const how = JSON.parse(request.headers.get("how") ?? "null");
    arrives = !!how;
    try {
        if (how) {
            const { data, pieces, head } = await collected(stream, how);
            return { ...await about(data), locked: stream.locked, pieces, head };
        }
        const data = await readInput(stream);
        return { ...await about(data), locked: stream.locked, reads };
    } catch (error) {
        return { error: error.code ?? error.message, locked: stream.locked, ...(name === "endless" ? count : {}) };
    }
}

export default {
    async fetch(request) {
        const [, what, name] = new URL(request.url).pathname.split("/");
        if (what === "read") return Response.json(await read(name, request));
        if (what !== "optimize") return Response.json(await several(what, request));
        const { data, action } = await optimize(request.body, JSON.parse(request.headers.get("options")));
        return new Response(data, { headers: { action } });
    },
};
