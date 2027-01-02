// What the threads of team.mjs do. `send` answers, and the function that this returns takes what comes.
import { createPlaceholder } from "./placeholder.mjs";
import { sharing } from "./share.mjs";

/** `make` makes instances of the module for HEIC files, and `create` an API that can share its photos. */
export function works(send, make, create) {
    const waiting = new Map();
    let last = 0, others = 0;
    const { decode, share } = sharing(make, cell => new Promise(ready => {
        waiting.set(++last, ready);
        send({ id: last, cell }, [cell.file.buffer]);
    }));
    const kotsubu = create((...photo) => others ? share(...photo) : undefined), api = { ...kotsubu, placeholder: createPlaceholder(kotsubu) };
    return async ({ id, cell, made, operation = "convert", input, options, others: free }) => {
        if (cell) {
            try { made = await decode(cell); } catch { /* The thread with the photo does it in the usual way. */ }
            return send({ id, made }, made ? [made.buffer] : []);
        }
        if (id) {
            waiting.get(id)(made);
            waiting.delete(id);
            return;
        }
        others = free;
        try {
            const result = await api[operation](...operation === "warmUp" ? [options] : [input, options]), { data } = result ?? {};
            // Its memory may be larger than the file, and then others could use it.
            if (data && data.byteLength !== data.buffer.byteLength) result.data = data.slice();
            send({ result }, data ? [result.data.buffer] : []);
        } catch (error) {
            send({ code: error.code ?? "CODEC_ERROR", message: error.message });
        }
    };
}
