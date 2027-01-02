// Keep the common module warm, and let go of a large memory after use. Wasm
// linear memory never shrinks while its instance is live. A new instance costs
// more than what it needs itself: 20 MiB of new pages take 9 ms. The modules that write and read
// AVIF and HEIC files usually need less than 16 MiB.
const limits = { core: 32 << 20, avif: 16 << 20, avifRead: 16 << 20, heic: 16 << 20 };
// After a file above 8 MiB, the next one is often as large. A new instance would then be there while the old one still is.
const afterLarge = 48 << 20;

// The modules for AVIF and HEIC can take 64 MiB while they work, and
// an isolate has 128 MB for everything. So less of the common module stays
// next to them.
const besides = 16 << 20;

// A Worker request that reaches its CPU limit ends at once, usually inside a
// codec. No exception handler runs, and the isolate serves the next request
// with the same instances. So `running` tells whether a codec has returned.
// If it has not, its memory is in an unknown state, as after a trap.
export function modules(factories) {
    let active = {}, running = false;

    function reset() {
        active = {};
        running = false;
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
        // Call `work` with instances of these modules. It may not wait for
        // anything, nor keep them. `refused` gets the names of those that had too little memory. With `again.keeps`, the common module
        // stays for another attempt if `work` has returned, because its blocks are free then. A new instance next to it could be too
        // much for a Worker, which only has 128 MB: the memory of the old one stays until the garbage collector finds it. `again.large` says that
        // the source is large, and then the common module also stays next to others.
        async use(names, work, refused, again = {}) {
            const found = {};
            let returned = false;
            // In Workers, a factory makes an instance at once, so no request waits
            // for another one that might hit its CPU limit. In Node.js, all wait
            // while a module compiles. A promise only tells when to ask again,
            // and its value doesn't count.
            do {
                if (running) reset();
                for (const name of names) {
                    if (!active[name]) {
                        const made = factories[name]();
                        if (made instanceof Promise) await made;
                        else active[name] = made;
                    }
                    found[name] = active[name];
                }
                // This can take the instance that was just found. Then get another one.
                if (names.some(name => name !== "core")) trim("core", again.large ? afterLarge : besides);
                // The other way round, for a conversion that has written an AVIF file and needs the common module again
                else for (const name in active) if (name !== "core") trim(name);
                // All three modules for AVIF and HEIC would be too much. So the one for HEIC doesn't wait while another one works, and they don't wait for it.
                if (names.some(name => name !== "core"))
                    for (const name in active) if (name !== "core" && !names.includes(name) && (name === "heic") !== names.includes("heic")) delete active[name];
            } while (running || names.some(name => !found[name] || active[name] !== found[name]));
            if (found.core && again.first !== found.core) again.first = undefined;
            try {
                const value = run(() => work(found));
                returned = true;
                return value;
            } finally {
                // A later request can run before the caller resumes. Record
                // memory failures here, even when the codec threw an error.
                for (const name in found) if (exhausted(found[name])) {
                    refused?.add(name);
                    if (again.keeps && returned && name === "core") {
                        again.first = found.core;
                        found.core._try_again();
                    } else delete active[name];
                }
            }
        },
        // Lend instances to somebody who waits for something while they work, such as the rest of a source. Nobody else gets them until then. If that
        // never happens, because a request has ended, they just go.
        async hold(names, work) {
            const found = {};
            do {
                if (running) reset();
                for (const name of names) if (!active[name]) {
                    const made = factories[name]();
                    if (made instanceof Promise) await made;
                    else active[name] = made;
                }
            } while (running || names.some(name => !active[name]));
            for (const name of names) {
                found[name] = active[name];
                delete active[name];
            }
            const value = await work(found);
            // There can be another one meanwhile.
            for (const name of names) if (!active[name] && small(name, found[name])) active[name] = found[name];
            return value;
        },
        // `used` is an instance that once had too little memory. It doesn't stay.
        done(used, large) {
            if (running) reset();
            if (used && active.core === used) delete active.core;
            for (const name in active) trim(name, large && name === "core" ? afterLarge : undefined);
        },
    };
    return pool;
}
