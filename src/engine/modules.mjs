// Keep the common module warm. Instantiate uncommon codecs on demand
// and let go of a large memory after use. Wasm linear memory never
// shrinks while its instance is live.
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

function slot(create, maxBytes) {
    let pending, active;
    let held = false;
    function clear() {
        pending = active = undefined;
    }
    function bytes() {
        return active?.HEAPU8?.byteLength ?? active?.memory?.buffer.byteLength ?? 0;
    }
    return {
        async get() {
            if (active) return active;
            pending ??= Promise.resolve(create()).then(x => active = x);
            try {
                return await pending;
            } catch (error) {
                clear();
                throw error;
            }
        },
        bytes,
        clear,
        // A suspended stream still owns allocations. Avoid creating a
        // second instance just because another request completed a trim.
        hold() {
            if (held) return false;
            held = true;
            return true;
        },
        release() { held = false; },
        current(instance) { return active === instance; },
        trim() {
            if (active && !held && (!maxBytes || bytes() > maxBytes)) clear();
        },
    };
}

export function modules(factories) {
    const slots = Object.entries(factories).map(([name, factory]) => [
        name, slot(factory, name === "core" ? 16 << 20 : name === "rare" ? 8 << 20 : 0)
    ]);
    return {
        ...Object.fromEntries(slots),
        done(failed) {
            for (const [, value] of slots) {
                if (failed) value.clear();
                else value.trim();
            }
        },
    };
}
