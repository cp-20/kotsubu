export function instantiate(create, wasm) {
    return create({
        instantiateWasm(imports, receive) {
            const instance = new WebAssembly.Instance(wasm, imports);
            receive(instance, wasm);
            return instance.exports;
        },
        print() {},
        printErr() {},
    });
}

// Keep the common module warm, and let go of a large memory after use. Wasm
// linear memory never shrinks while its instance is live.
const limits = { core: 16 << 20, rare: 8 << 20 };

// A stream without new data for this many milliseconds. Its request may
// have ended without closing it, like when a client disconnects.
const abandoned = 30000;

// A Worker request that reaches its CPU limit ends at once, usually inside a
// codec. No exception handler runs, and the isolate serves the next request
// with the same instances. So `running` tells whether a codec has returned.
// If it has not, its memory is in an unknown state, as after a trap.
export function modules(factories) {
    let active = {}, running = false, stream;

    function reset() {
        active = {};
        running = false;
        stream = undefined;
    }
    // Whether an instance ever needed more memory than it can have
    function exhausted(instance) {
        return !!(instance._exhausted ?? instance.exhausted)();
    }
    function small(name, instance) {
        return bytes(instance) <= (limits[name] ?? 0) && !exhausted(instance);
    }
    // Keep an instance unless its memory has become large.
    function trim(name) {
        if (active[name] && !small(name, active[name])) delete active[name];
    }
    function run(work) {
        running = true;
        const value = work();
        running = false;
        return value;
    }
    function bytes(instance) {
        return instance.HEAPU8?.byteLength ?? instance.memory.buffer.byteLength;
    }
    return {
        has: name => name in factories,
        // Call `work` with instances of these modules. It may not wait for
        // anything, nor keep them.
        async use(names, work) {
            const found = {};
            // Other requests can run while a module is loaded. But nobody
            // waits for an instance from another request. That one would
            // never be finished if its request reaches the limit before.
            do {
                if (running) reset();
                for (const name of names) found[name] = active[name] ??= await factories[name]();
            } while (running || names.some(name => active[name] !== found[name]));
            return run(() => work(found));
        },
        // The modules which ran out of memory. Decoders report that in many
        // ways, like a damaged file or a trap. Ask for it before done().
        exhausted: () => Object.keys(active).filter(name => exhausted(active[name])),
        trim,
        done() {
            if (running) reset();
            Object.keys(active).forEach(trim);
        },

        // A stream takes an instance of the common module out of the pool, so
        // that other conversions still begin with an empty memory. Only one
        // stream at a time can have it.
        async take() {
            if (running) reset();
            if (stream && Date.now() - stream.used < abandoned) return;
            const taken = stream = { core: active.core, used: Date.now() };
            delete active.core;
            try {
                taken.core ??= await factories.core();
                return taken;
            } catch {
                if (stream === taken) stream = undefined;
            }
        },
        // Continue with it. Returns undefined if that isn't possible.
        resume(taken, work) {
            if (running || stream !== taken) return;
            taken.used = Date.now();
            return run(() => work(taken.core));
        },
        // Give it back after everything in it is freed.
        release(taken) {
            if (running) reset();
            if (stream !== taken) return;
            stream = undefined;
            if (small("core", taken.core)) active.core ??= taken.core;
        },
    };
}
