// What the threads of team.mjs do. `send` answers, and the function that this returns takes what comes.
import { createPlaceholder } from "../../engine/placeholder.mjs";
import { counted } from "../../engine/input.mjs";
import { receiving } from "./pieces.mjs";

/** `kotsubu` is what createAPI() gives. `opens` makes a Source, see opening() in steps.mjs. */
export function works(send, kotsubu, opens) {
    const sources = new Map(), api = { ...kotsubu, placeholder: createPlaceholder(kotsubu) };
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
    return async ({ operation = "convert", input, options, source, head, size, piece }) => {
        // Without `head`, this is for a source that has begun before. Nobody may need it any more.
        if (source && !head) return sources.get(source)?.put(piece);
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
