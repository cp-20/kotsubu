// What the threads of team.mjs do. `send` answers, and the function that this returns takes what comes.
import { createPlaceholder } from "./placeholder.mjs";
import { counted } from "./input.mjs";
import { receiving } from "./pieces.mjs";
import { sharing } from "./share.mjs";

/** `make` makes instances of the module for HEIC files, and `create` an API that can share its photos. `opens` makes
 * a Source, see opening() in steps.mjs. */
export function works(send, make, create, opens) {
    const waiting = new Map(), sources = new Map();
    let last = 0, others = 0;
    const { decode, share } = sharing(make, cell => new Promise(ready => {
        waiting.set(++last, ready);
        send({ id: last, cell }, [cell.file.buffer]);
    }));
    const kotsubu = create((...photo) => others ? share(...photo) : undefined), api = { ...kotsubu, placeholder: createPlaceholder(kotsubu) };
    /** A picture whose source is still coming, next to all other work */
    async function arriving(source, { head, size, options }) {
        const from = receiving(() => send({ source }));
        sources.set(source, from);
        try {
            // Nobody else in this thread needs the memory of a large file that has to be here as a whole, so `turn` doesn't wait.
            return await counted(() => api.convert(opens(head, Math.max(size, head.length))(from, false, head, { size, turn() {} }), options));
        } finally {
            sources.delete(source);
        }
    }
    return async ({ id, cell, made, operation = "convert", input, options, others: free, source, head, size, piece }) => {
        // Without `head`, this is for a source that has begun before. Nobody may need it any more.
        if (source && !head) return sources.get(source)?.put(piece);
        if (cell) {
            try { made = await decode(cell); } catch { /* The thread with the photo does it in the usual way. */ }
            return send({ id, made }, made ? [made.buffer] : []);
        }
        if (id) {
            waiting.get(id)(made);
            waiting.delete(id);
            return;
        }
        if (!source) others = free;
        try {
            const result = await (source ? arriving(source, { head, size, options }) : api[operation](...operation === "warmUp" ? [options] : [input, options])), { data } = result ?? {};
            // Its memory may be larger than the file, and then others could use it.
            if (data && data.byteLength !== data.buffer.byteLength) result.data = data.slice();
            send({ source, result }, data ? [result.data.buffer] : []);
        } catch (error) {
            send({ source, code: error.code ?? "CODEC_ERROR", message: error.message });
        }
    };
}
