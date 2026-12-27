// An instance of the common module. This doesn't wait for anything, so of many calls that
// need one at the same time, only the first makes it. In Workers, waiting for another
// request's promise would be no way out: that request can end at its CPU limit.
export function raster(wasm) {
    const { exports } = new WebAssembly.Instance(wasm, {});
    exports._initialize();
    let bytes, words;
    // The views lose their memory when it grows.
    function look() {
        if (bytes?.length) return;
        bytes = new Uint8Array(exports.memory.buffer);
        words = new Uint32Array(exports.memory.buffer);
    }
    const module = {
        get HEAPU8() {
            look();
            return bytes;
        },
        get HEAPU32() {
            look();
            return words;
        },
    };
    // The same names as in the modules with Emscripten's JavaScript
    for (const name in exports) module["_" + name] = exports[name];
    return module;
}
