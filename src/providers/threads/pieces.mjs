// A source that is still coming, for a conversion in another thread: its bytes go there as they come.

/** So many pieces may wait in a busy thread. Then nobody reads more of the source. */
const AHEAD = 8;

/** The side that has the source. `send` takes a message and the buffers that go along, and `broken` an error of the source. */
export function sending(source, send, broken) {
    let room = AHEAD, ready, over = false;
    const all = (async () => {
        try {
            for (;;) {
                while (!room && !over) await new Promise(go => { ready = go; });
                if (over && !source.keeps) return;
                const bytes = await source.next();
                if (!over) {
                    // The bytes can be a part of a larger buffer, which somebody else needs.
                    const piece = new Uint8Array(bytes ?? 0);
                    room--;
                    send({ piece }, [piece.buffer]);
                }
                if (!bytes) return;
            }
        } catch (error) {
            if (over && !source.keeps) return;
            broken(error);
            throw error;
        }
    })();
    all.catch(() => {});
    return {
        took() { room++; ready?.(); },
        /** The thread has a result, or nobody wants it any more. Who keeps the source needs all of it. */
        end() {
            over = true;
            ready?.();
            if (!source.keeps) source.stop();
            return all;
        },
    };
}

/** The side that needs it, as a reader. A piece without any bytes is the end, and no piece at all means that the source has failed. */
export function receiving(took) {
    const pieces = [];
    let wake;
    return {
        put(piece) { pieces.push(piece); wake?.(); },
        async read() {
            while (!pieces.length) await new Promise(go => { wake = go; });
            const value = pieces.shift();
            if (!value) throw new Error("The source has failed.");
            took();
            return { value, done: !value.length };
        },
        async cancel() {},
        releaseLock() {},
    };
}
