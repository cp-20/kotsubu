// Run the same batch in Node.js and in one workerd isolate with both entries.
import * as full from "kotsubu";
import * as lite from "kotsubu/lite";

await Promise.all([full.warmUp(), lite.warmUp()]);

async function result(promise) {
    try {
        const value = await promise;
        return value.data ? { ...value, data: Array.from(value.data) } : value;
    } catch (error) {
        if (!(error instanceof full.KotsubuError)) throw error;
        return error.code;
    }
}

function chunks(bytes) {
    return new ReadableStream({
        start(c) {
            c.enqueue(bytes.subarray(0, 0));
            c.enqueue(bytes.subarray(0, 1));
            c.enqueue(bytes.subarray(1));
            c.close();
        },
    });
}

async function disconnected(api, bytes) {
    const cause = new Error("disconnected");
    const stream = new ReadableStream({
        start(c) { c.enqueue(bytes); },
        pull(c) { c.error(cause); },
    }, { highWaterMark: 0 });
    try {
        await api.optimize(stream);
    } catch (error) {
        if (error === cause && !stream.locked) return "disconnected";
        throw error;
    }
    throw new Error("Transport failure was ignored");
}

export default {
    async fetch(request) {
        const buffer = await request.arrayBuffer(), bytes = new Uint8Array(buffer);
        const resized = new ArrayBuffer(bytes.length + 3, { maxByteLength: bytes.length + 7 });
        const view = new Uint8Array(resized, 3, bytes.length);
        view.set(bytes);
        resized.resize(resized.maxByteLength);
        const bounds = { width: 23, height: 19 };
        const calls = [full, lite].flatMap(api => [
            api.metadata(buffer, bounds),
            api.convert(bytes, { ...bounds, format: "baseline-jpeg" }),
            api.optimize(new Blob([buffer]).stream(), bounds),
            api.convert(bytes, { ...bounds, format: "avif" }),
            api.metadata(bytes, { quality: 99 }),
            api.metadata(view, bounds),
            api.optimize(chunks(view), bounds),
            api.placeholder(bytes, { width: 90, height: 30, fit: "cover" }),
            api.placeholder(chunks(view)),
            disconnected(api, bytes),
        ]);
        return Response.json(await Promise.all(calls.map(result)));
    },
};
