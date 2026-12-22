import { effort, result } from "./core.mjs";
import { choose } from "./choose.mjs";

// Reserve at most one suspended decoder in this isolate. Busy requests
// use the contiguous path and never wait for another request's network.
export async function beginFlow(pool, kind, p) {
    if (p.format !== "webp" || !["jpeg", "png", "gif"].includes(kind) || !pool.core.hold())
        return;
    let v, handle, total = 0, closed = false, trapped = false, done = false;
    function close() {
        if (closed) return;
        closed = true;
        try {
            if (!trapped && handle && pool.core.current(v)) v._flow_drop(handle);
        } catch {
            trapped = true;
        } finally {
            pool.core.release();
            pool.done(trapped);
        }
    }
    function push(chunk) {
        if (done || closed || trapped || !pool.core.current(v)) return -1;
        try {
            const ptr = v._flow_reserve(handle, chunk.length);
            if (ptr) {
                // reserve or another conversion may have grown the heap.
                v.HEAPU8.set(chunk, ptr);
                const progress = v._flow_push(handle, chunk.length);
                if (progress >= 0) {
                    total += chunk.length;
                    return progress;
                }
            }
        } catch {
            trapped = true;
        }
        done = true;
        return -1;
    }
    function finish(bytes) {
        if (closed || done || trapped || total !== bytes.length || !pool.core.current(v)) return;
        done = true;
        let ptr;
        try {
            ptr = v._malloc(40);
            if (!ptr) return;
            const status = v._flow_finish(handle, effort(bytes, kind, p), ptr);
            const original = { data: bytes, kind, path: "source" };
            if (status === 204) return original;
            const out = result(v, ptr, 0, status);
            if (out.data) return choose(original, out);
        } catch {
            trapped = true;
        } finally {
            if (ptr && !trapped) v._free(ptr);
        }
    }
    try {
        v = await pool.core.get();
        handle = v._flow_new(p.width, p.height, p.quality);
        if (handle) return { push, finish, close };
    } catch {
        trapped = true;
    }
    close();
}
