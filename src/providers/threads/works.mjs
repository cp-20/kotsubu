// What the threads of team.mjs do. `send` answers, and the function that this returns takes what comes.
import { createPlaceholder } from "../../engine/placeholder.mjs";
import { counted, gone } from "../../engine/input.mjs";
import { opening, stepsOf } from "../../engine/steps.mjs";
import { named } from "../../serve/formats.mjs";
import { receiving } from "./pieces.mjs";

/**
 * `create` makes the functions for some of `parts`. Each work says by a name which ones it means, or nothing for all of them. What the returned function gets belongs to it, and its
 * memory goes as soon as there is a result: the garbage collector of a thread would come much later. Without a thread, `moved` has the buffers for which that is so.
 */
export function works(send, create, parts) {
    const sources = new Map(), opens = opening(stepsOf(parts)), made = new Map();
    function apiOf(formats) {
        if (!made.has(formats)) { const kotsubu = create(formats === undefined ? parts : named(formats, parts)); made.set(formats, { ...kotsubu, placeholder: createPlaceholder(kotsubu) }); }
        return made.get(formats);
    }
    /** A picture whose source is still coming, next to all other work */
    async function arriving(source, { head, size, options, formats }) {
        // Nobody else in this thread needs the memory of a large file that has to be here as a whole, so `turn` doesn't wait.
        const from = receiving(() => send({ source })), picture = opens(head, Math.max(size, head.length))(from, false, head, { size, turn() {} });
        sources.set(source, from);
        try {
            return await counted(() => apiOf(formats).convert(picture, options));
        } finally {
            picture.drop();
            sources.delete(source);
        }
    }
    return async ({ operation = "convert", input, options, formats, source, head, size, piece }, moved) => {
        // Without `head`, this is for a source that has begun before. Nobody may need it any more.
        if (source && !head) return sources.get(source)?.put(piece);
        let stays = !!moved && !moved.includes(input?.buffer);
        try {
            const result = await (source ? arriving(source, { head, size, options, formats }) : apiOf(formats)[operation](...operation === "warmUp" ? [options] : [input, options])), { data } = result ?? {};
            // Its memory may be larger than the file, and then others could use it.
            if (data && data.byteLength !== data.buffer.byteLength) result.data = data.slice();
            // The result can be the source itself.
            stays ||= !!data && result.data.buffer === input?.buffer;
            send({ source, result }, data ? [result.data.buffer] : []);
        } catch (error) {
            send({ source, code: error.code ?? "CODEC_ERROR", message: error.message });
        }
        if (!stays) gone(input);
    };
}
