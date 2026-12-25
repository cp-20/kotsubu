import { result } from "./core.mjs";
import { choose } from "./choose.mjs";

// At most one request in this isolate can decode while it receives data.
// Others use the contiguous path and never wait for its network.
export async function beginFlow(pool, kind, p) {
    if (p.format !== "webp" || !["jpeg", "png", "gif"].includes(kind)) return;
    const taken = await pool.take();
    if (!taken) return;
    let handle, total = 0, closed = false, done = false;
    // The pool lets go of an instance after a trap.
    function run(work) {
        try {
            return pool.resume(taken, work);
        } catch {}
    }
    function close() {
        if (closed) return;
        closed = done = true;
        // The end of the handle. Without a drop, the instance is lost anyway.
        if (handle) run(v => v._flow_drop(handle));
        pool.release(taken);
    }
    function push(chunk) {
        if (done) return -1;
        const progress = run(v => {
            // Room for so many bytes until the next call. The memory may have grown.
            const ptr = v._flow_reserve(handle, chunk.length);
            if (!ptr) return -1;
            v.HEAPU8.set(chunk, ptr);
            return v._flow_push(handle, chunk.length);
        }) ?? -1;
        if (progress < 0) done = true;
        else total += chunk.length;
        return progress;
    }
    function finish(bytes) {
        if (done || total !== bytes.length) return;
        done = true;
        const out = run(v => result(v, v._flow_finish(handle), 0));
        const original = { data: bytes, kind, path: "source" };
        if (out?.status === 204) return original;
        if (out?.data) return choose(original, out);
    }
    handle = run(v => v._flow_new(p.width, p.height, p.quality));
    if (handle) return { push, finish, close };
    close();
}
