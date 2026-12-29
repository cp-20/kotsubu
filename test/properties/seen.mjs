// Which ways did the C code go? For modules of coverage.mjs: SEEN=FOLDER node --import .../seen.mjs PROGRAM. At its end, the program writes what its instances have counted
// into this folder. That works for every program that uses the module of the package.
import { mkdirSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { threadId } from "node:worker_threads";

const folder = process.env.SEEN, { Instance } = WebAssembly, instances = [], me = `${process.pid}-${threadId}`;
let count = 0, ways;

function save(exports) {
    if (exports.ways) {
        const more = new BigUint64Array(exports.ways.buffer);
        if (ways) more.forEach((n, at) => ways[at] += n); else ways = more.slice();
        return;
    }
    const size = exports.seen_size(), place = exports.memory.buffer.byteLength;
    exports.memory.grow(Math.ceil(size / 65536) + 1);
    if (exports.seen_write(place)) throw new Error("nothing could be written");
    mkdirSync(folder, { recursive: true });
    writeFileSync(join(folder, `${me}-${count++}.profraw`), new Uint8Array(exports.memory.buffer, place, size));
}

WebAssembly.Instance = function (wasm, imports) {
    const instance = new Instance(wasm, imports), { exports } = instance;
    if (exports.seen_write || exports.ways) instances.push(exports);
    // Nobody uses the older ones any more, and they need much memory.
    if (instances.length > 4) save(instances.shift());
    return instance;
};
WebAssembly.Instance.prototype = Instance.prototype;

process.on("exit", () => {
    instances.forEach(save);
    if (ways) { mkdirSync(folder, { recursive: true }); writeFileSync(join(folder, `${me}.ways`), new Uint8Array(ways.buffer)); }
});
