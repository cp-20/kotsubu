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

// So many sources can be read at the same time while they come. An instance for one of them needs about 4 MiB, so next to another one, this only saves memory for
// files with more than so many bytes. Smaller ones only hold an instance if nobody else converts anything. What hasn't moved for so many ms doesn't count any more.
const MOST_HELD = 4, HELD_BYTES = 8 << 20, WORTH_BYTES = 5 << 20, PATIENCE = 10_000;

// A Worker request that reaches its CPU limit ends at once, usually inside a
// codec. No exception handler runs, and the isolate serves the next request
// with the same instances. So `running` tells whether a codec has returned.
// If it has not, its memory is in an unknown state, as after a trap.
export function modules(factories) {
    let active = {}, running = false;
    // Instances that somebody holds, and those that somebody has held: sources often come together, and a new one each time would leave its memory to the garbage collector.
    const held = new Set(), spare = [];
    let lastHeld = 0;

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
            if (spare.length && Date.now() - lastHeld > PATIENCE) spare.length = 0;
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
        // never happens, because a request has ended, they just go. There are only a few at a time, and nothing for all others. `work` also gets a function
        // that it has to call when something has come. `size` is what the source has, or 0, and `others` whether somebody else converts something. With `waits`, it waits for
        // its place. Of those that are `alone`, there is only one. It can need as much memory as other conversions.
        async hold(names, work, { size = 0, others, waits, alone } = {}) {
            const one = { alone }, found = {}, most = alone ? undefined : HELD_BYTES;
            for (;; await new Promise(again => setTimeout(again, 20))) {
                one.moved = Date.now();
                for (const other of held) if (other.moved < one.moved - PATIENCE) held.delete(other);
                // Who doesn't say a size can have a large one.
                if (!(!size || size > WORTH_BYTES ? held.size >= MOST_HELD : held.size || others) && !(alone && [...held].some(other => other.alone))) break;
                // This can be another request, and nobody can wait for a promise of that one.
                if (!waits) return;
            }
            held.add(one);
            try {
                for (const name of names) {
                    if (running) reset();
                    const other = spare.findIndex(([of]) => of === name);
                    // One that has become large stays for a source that needs it.
                    if (active[name] && small(name, active[name], most)) {
                        found[name] = active[name];
                        delete active[name];
                    }
                    else if (other >= 0) found[name] = spare.splice(other, 1)[0][1];
                    else while (!found[name]) {
                        const made = factories[name]();
                        if (made instanceof Promise) await made;
                        else found[name] = made;
                    }
                }
                const value = await work(found, () => { one.moved = Date.now(); });
                lastHeld = Date.now();
                // There can be another one meanwhile.
                for (const name of names) if (small(name, found[name], most)) {
                    if (!active[name]) active[name] = found[name];
                    else if (spare.length < MOST_HELD && small(name, found[name], HELD_BYTES)) spare.push([name, found[name]]);
                }
                return value;
            } finally {
                held.delete(one);
            }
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
