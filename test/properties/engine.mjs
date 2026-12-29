// The module of the package, without waiting for anything: engineOf(FOLDER) for a copy of dist/. If the folder has raster.mjs, this is a version with the
// sanitizers, which stops at a wrong access or at undefined behavior (SANITIZE=1 in native/compact.sh).
import { existsSync, readFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { pathToFileURL } from "node:url";
import { chosen } from "../../src/engine/options.mjs";

export async function engineOf(folder = resolve(import.meta.dirname, "../../dist")) {
    const script = [join(folder, "raster.mjs"), join(folder, "wasm/raster.mjs")].find(existsSync), wasm = new WebAssembly.Module(readFileSync(script?.replace(/mjs$/, "wasm") ?? join(folder, "wasm/raster.wasm")));
    const engine = existsSync(join(folder, "engine")) ? join(folder, "engine") : resolve(import.meta.dirname, "../../src/engine");
    const [{ convert, convertSvg, DRAW, CLEAN }, { instantiate }, { createOptimizer }] = await Promise.all(["core", "instance", "optimizer"].map(name => import(pathToFileURL(join(engine, name + ".mjs")))));
    let report = [], count = 0, v;
    // Some conversions of before: { file, options, data, turn }
    const kept = [];
    // With fresh(), all conversions since the last time
    let own = null;
    async function start() {
        if (!script) return instantiate(wasm);
        const { default: create } = await import(pathToFileURL(script));
        return create({
            instantiateWasm(imports, receive) { const instance = new WebAssembly.Instance(wasm, imports); receive(instance, wasm); return instance.exports; },
            print: line => report.push(line), printErr: line => report.push(line),
        });
    }
    const converted = (v, file, how, drawn) => drawn ? convertSvg(v, file, how, DRAW | CLEAN) : convert(v, file, "", how);
    v = await start();
    return {
        /** { data, width, height, frames, kind }, or an error with its status. The next conversions use the same memory, as in the package. With `drawn` in the options, the file is an SVG file, and the result
         *  has a cleaned one, too: `vector`. */
        convert(file, options = {}) {
            const { format = "webp", quality = 90, width = 0, height = 0, careful = 0 } = options;
            count++;
            if (!v) throw new Error("the module has stopped");
            let result;
            const how = { format, quality, width, height, careful, ways: chosen(options) };
            try { result = converted(v, file, how, options.drawn); } catch (error) {
                v = undefined; // nobody uses an instance after an exception
                throw new Error(`the module stops: ${report.find(line => /ERROR|error/.test(line)) ?? error.message}`);
            }
            if (report.length) throw new Error(`the module says: ${report[0]}`);
            if (result.status) throw new Error(`status ${result.status}`);
            if (count % 16 === 0) kept.push({ file, options, data: result.data, turn: count }), kept.length > 32 && kept.shift();
            own?.push({ file, options, data: result.data, turn: count });
            return result;
        },
        /** The file that optimize() gives. */
        async optimize(file, options = {}) {
            const { format = "webp", quality = 90, width = 0, height = 0 } = options, kind = file[0] === 0x47 ? "gif" : file[0] === 0x52 ? "webp" : "png";
            count++;
            const run = createOptimizer({ use: async (names, work) => work({ core: v }), done() {} }), { status, data } = await run(file, kind, { format, quality, width, height, careful: 0, ways: chosen(options) }, "optimize");
            if (status) throw new Error(`status ${status}`);
            return data;
        },
        /** Do an old conversion again, after others have used the same memory. It has to give the same bytes: nothing of another picture may be left. */
        repeat(number) {
            const old = kept[number % kept.length];
            if (!old) return;
            const { data } = this.convert(old.file, old.options);
            if (!Buffer.from(data).equals(old.data)) throw new Error(`conversion ${old.turn} gives other bytes after others: ${data.length} instead of ${old.data.length}, with ${JSON.stringify(old.options)} for ${Buffer.from(old.file).toString("base64").slice(0, 2000)}`);
        },
        /** The bytes that a new instance gives */
        async first(file, options = {}) {
            const { format = "webp", quality = 90, width = 0, height = 0, careful = 0 } = options, { status, data } = converted(await start(), file, { format, quality, width, height, careful, ways: chosen(options) }, options.drawn);
            if (status) throw new Error(`status ${status} in a new instance`);
            return data;
        },
        /** Whether all conversions since the last call have the bytes that a new instance gives. repeat() only compares one that came after others with
         *  another one like that, so it cannot see what is wrong in all of them but the first. */
        async fresh() {
            for (const { file, options, data, turn } of own ?? []) {
                const first = await this.first(file, options);
                if (!Buffer.from(first).equals(data)) {
                    own = [];
                    throw new Error(`conversion ${turn} gives other bytes than in a new instance: ${data.length} instead of ${first.length}, with ${JSON.stringify(options)} for ${Buffer.from(file).toString("base64").slice(0, 4000)}`);
                }
            }
            own = [];
        },
        /** After an exception, or something that the sanitizers have said, begin again. */
        async again() { if (!v || report.length) report = [], v = await start(); },
        get count() { return count; },
    };
}
