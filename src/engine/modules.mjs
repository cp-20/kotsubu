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
// linear memory never shrinks while its instance is live. A new instance costs
// more than what it needs itself: 20 MiB of new pages take 9 ms.
const limits = { core: 32 << 20 };

// The modules for AVIF and HEIC can take 64 MiB and 48 MiB while they work, and
// an isolate has 128 MB for everything. So less of the common module stays
// next to them.
const besides = 16 << 20;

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
        return !!instance._exhausted();
    }
    function small(name, instance, most = limits[name] ?? 0) {
        return instance.HEAPU8.byteLength <= most && !exhausted(instance);
    }
    // Keep an instance unless its memory has become large.
    function trim(name, most) {
        if (active[name] && !small(name, active[name], most)) delete active[name];
    }
    function run(work) {
        running = true;
        const value = work();
        running = false;
        return value;
    }
    const pool = {
        has: name => name in factories,
        // Call `work` with instances of these modules. It may not wait for
        // anything, nor keep them.
        async use(names, work, refused) {
            const found = {};
            // Worker requests never wait for another request that might
            // hit its CPU limit. In Node.js one caller installs an instance
            // for all who waited. Check again after each round of loads.
            do {
                if (running) reset();
                for (const name of names) {
                    if (!active[name]) {
                        const loaded = await factories[name]();
                        if (loaded) active[name] ??= loaded;
                    }
                    found[name] = active[name];
                }
                // This can take the instance that was just found. Then get another one.
                if (names.some(name => name !== "core")) trim("core", besides);
            } while (running || names.some(name => !found[name] || active[name] !== found[name]));
            try {
                return run(() => work(found));
            } finally {
                // A later request can run before the caller resumes. Record
                // memory failures here, even when the codec threw an error.
                for (const name in found) if (exhausted(found[name])) {
                    refused?.add(name);
                    delete active[name];
                }
            }
        },
        // The system provides linear memory page by page, when something first
        // writes there. A conversion loses 1 ms for 3 MiB of new pages. So
        // write to as many as common conversions need while nobody waits.
        touch: () => pool.use(["core"], ({ core }) => {
            const size = (8 << 20) - core.HEAPU8.byteLength, start = size > 0 && core._malloc(size);
            if (!start) return;
            core.HEAPU8.fill(0, start, start + size);
            core._free(start);
        }),
        done() {
            if (running) reset();
            for (const name in active) trim(name);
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
                taken.core ??= await factories.core(true);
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
    return pool;
}
