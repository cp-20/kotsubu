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

export default {
    async fetch(request) {
        const buffer = await request.arrayBuffer(), bytes = new Uint8Array(buffer);
        const bounds = { width: 23, height: 19 };
        const calls = [full, lite].flatMap(api => [
            api.metadata(buffer, bounds),
            api.convert(bytes, { ...bounds, format: "baseline-jpeg" }),
            api.optimize(new Blob([buffer]).stream(), bounds),
            api.convert(bytes, { ...bounds, format: "avif" }),
            api.metadata(bytes, { quality: 99 }),
        ]);
        return Response.json(await Promise.all(calls.map(result)));
    },
};
