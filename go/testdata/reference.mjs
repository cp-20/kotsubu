// node go/testdata/reference.mjs [--rules] [--pictures] [--random=COUNT] [--seed=N] [--part=I/N] [--every=N] [--npm]: what the JavaScript package makes of many
// files, with the modules of the Go package. reference_test.go reads this from the standard output and compares. For each file: the length of
// a line of JSON, that line, the length of the file, and the file. With --npm, this comes from the modules of the npm package, which are
// compiled in another way. It has to be the same.
import { createHash } from "node:crypto";
import { readFileSync, readdirSync, writeSync } from "node:fs";
import { createAPI } from "../../src/api.mjs";
import { instantiate } from "../../src/engine/instance.mjs";
import { joined } from "../../src/engine/links.mjs";
import { identify } from "../../src/engine/policy.mjs";
import { own } from "../../native/test/wide.mjs";

const option = (name, usual) => process.argv.find(a => a.startsWith(`--${name}=`))?.slice(name.length + 3) ?? usual;
const seed = option("seed", "1"), [part, parts] = option("part", "1/1").split("/").map(Number);
const load = path => new WebAssembly.Module(readFileSync(new URL(path, import.meta.url)));
function modules() {
    if (!process.argv.includes("--npm")) return [load("../raster.wasm"), load("../avif.wasm")].map(module => () => instantiate(module));
    const folder = "../../dist/wasm/", parts = readdirSync(new URL(folder, import.meta.url)).filter(name => /^(read|write)-.*wasm$/.test(name)), avif = load(folder + "avif-write.wasm");
    return [joined(load(folder + "core.wasm"), parts.map(name => load(folder + name))), () => instantiate(avif)];
}
const [core, avif] = modules(), api = createAPI({ avif, core });

function write(bytes) {
    const length = Buffer.alloc(4);
    length.writeUInt32LE(bytes.length);
    for (let rest of [length, bytes]) while (rest.length) {
        try { rest = rest.subarray(writeSync(1, rest)); } catch (error) { if (error.code !== "EAGAIN") throw error; }
    }
}

/** The options are those of wide.mjs, or with `plain`, those of callers. */
async function add(name, file, operation, options) {
    const bytes = new Uint8Array(file), { plain, ...asked } = options;
    let result;
    try {
        const { data, ...rest } = await api[operation](bytes, plain || operation === "metadata" ? asked : own(asked));
        result = { ...rest, ...data && { size: data.length, sha256: createHash("sha256").update(data).digest("hex") } };
    } catch (error) {
        if (!error.code) throw error;
        result = { code: error.code };
    }
    // JSON has no Infinity.
    write(Buffer.from(JSON.stringify({ name, operation, options: options.cpuMs === Infinity ? { ...options, cpuMs: -1e9 } : options, kind: identify(bytes), result })));
    write(bytes);
}

if (process.argv.includes("--rules")) {
    const { rules } = await import("./rules.mjs");
    for (const rule of rules) await add(...rule);
}

// The size of a result doesn't depend on the other options.
const boundsOf = ({ width, height, fit, position, dpr }) => ({ ...width && { width }, ...height && { height }, ...fit && { fit }, ...position && { position }, ...dpr && { dpr } });

if (process.argv.includes("--pictures")) {
    const { present, scope } = await import("../../bench/pictures.mjs"), log = console.log;
    console.log = console.error;
    const { there } = present(scope().chosen);
    console.log = log;
    for (const [i, { id, path }] of there.entries()) {
        const file = readFileSync(path);
        await add(id, file, "convert", { width: 360, height: 360, quality: 80 });
        await add(id, file, "convert", { width: 1000, height: 1000, quality: 80, format: ["webp", "png", "jpeg", "baseline-jpeg", "avif"][i % 5] });
        await add(id, file, "optimize", {});
        await add(id, file, "metadata", { width: 500 });
    }
}

const count = Number(option("random", 0));
if (count) {
    const [{ ownChance }, { fileFor, optionsFor, widthOf, damaged }, { engineOf }] = await Promise.all(["native/test/readers/sources.mjs", "test/properties/inputs.mjs", "test/properties/engine.mjs"].map(path => import("../../" + path)));
    // Only for the files that a library in C has to write. Without it, there are fewer kinds of JPEG files.
    const library = await import("../../native/test/readers/libjpeg.mjs").catch(() => {}), tools = { maker: await engineOf(), library };
    const wrong = [{ quality: 101 }, { quality: -2 }, { width: 8193 }, { height: -5 }, { format: "gif" }, { format: "avif", lossless: true }, { effort: "large" }, { colors: "none" }, { format: "jpeg", lossless: true }, { format: "png", lossless: false }];
    for (let i = part - 1; i < count; i += parts) {
        const random = ownChance(`go ${seed}`, i), { one, often, some } = random;
        let source;
        try {
            source = fileFor(random, tools);
        } catch (error) {
            if (library) throw error;
            continue;
        }
        const file = often(20) ? damaged(random, source, source.file).file : often(2) ? source.file.subarray(0, some(40)) : source.file;
        const operation = one(["convert", "convert", "optimize", "metadata"]), options = optionsFor(random, undefined, widthOf(source.file, source.kind));
        if (operation === "optimize" && often(source.kind === "svg" ? 40 : 5)) options.format = "svg", delete options.lossless;
        if (often(15)) {
            options.format = "auto";
            if (often(80)) options.accept = one(["image/webp", "image/avif,image/webp,*/*;q=0.8", "*/*", "image/png;q=0", "image/jpeg;q=0", "image/webp,image/jpeg;q=0", "image/png;q=0,image/jpeg;q=0"]);
        }
        else if (often(10) && !("lossless" in options)) options.format = "avif";
        if (often(15)) options.quality = "auto";
        if (often(20)) options.dpr = one([1, 1.25, 1.5, 2, 2.625, 3, 4, 5]);
        if (often(25)) {
            options.fit = one(["cover", "cover", "cover", "inside", "fill"]);
            if (often(90)) options.height = 1 + some(300), options.width ??= 1 + some(300);
            if (often(60)) options.position = one([{ x: 0 }, { y: 1 }, { x: 0.25, y: 0.3 }, { x: some(1000) / 999, y: some(1000) / 999 }, { x: 1.1 }]);
        }
        if (often(["gif", "webp", "png"].includes(source.kind) ? 25 : 2)) options.frame = one([0, 0, 1, 2, 5, 1000]);
        if (often(15)) options.cpuMs = one([0.1, 1, 5, 9.9, 10, 20, 50, 1000, Infinity]);
        if (often(3)) Object.assign(options, one(wrong));
        await add(`${source.kind} ${source.name}, number ${i} of seed ${seed}`, file, operation, operation === "metadata" ? often(98) ? boundsOf(options) : options : options);
    }
}
