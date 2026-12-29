// Which code does no random test reach? This counts how often each condition in native/ is true and false while the properties are searched, and the same for each branch in the module of the package.
//     node test/properties/coverage.mjs build                              both modules, in build/coverage/{code,ways}
//     node test/properties/coverage.mjs run OUT [--seconds 60] [--seed 1] [--jobs N] [--shard 1/4] [--only NAME,...] [--code | --ways]
//     node test/properties/coverage.mjs also OUT NAME -- COMMAND...        the same for a command that uses dist/. Its module is replaced meanwhile
//     node test/properties/coverage.mjs report OUT... [--rare 1e-4] [--file NAME,...] [--counts]
// OUT gets NAME.code.json and NAME.ways.json for each property. The report adds all of these. A way is rare if fewer conversions than one of 10,000 go there.
import { execFile, execFileSync, spawnSync } from "node:child_process";
import { copyFileSync, cpSync, existsSync, mkdirSync, readdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { availableParallelism } from "node:os";
import { dirname, join, resolve } from "node:path";
import { parseArgs } from "node:util";

const root = resolve(import.meta.dirname, "../.."), here = join(root, "build/coverage"), split = process.argv.indexOf("--");
const { positionals: [what, ...places], values } = parseArgs({ args: process.argv.slice(2, split < 0 ? undefined : split), allowPositionals: true, options: { seconds: { type: "string", default: "60" }, seed: { type: "string", default: "1" },
    jobs: { type: "string", default: String(availableParallelism()) }, shard: { type: "string", default: "1/1" }, only: { type: "string" }, code: { type: "boolean" }, ways: { type: "boolean" }, rare: { type: "string", default: "1e-4" },
    file: { type: "string" }, counts: { type: "boolean" } } });
const keepList = out => { mkdirSync(out, { recursive: true }); if (kinds.includes("ways")) copyFileSync(join(here, "ways/list.json"), join(out, "list.json")); };
const kinds = ["code", "ways"].filter(kind => values[kind] || !values.code && !values.ways), hook = `--import=${join(import.meta.dirname, "seen.mjs")}`;
const tool = name => { const emcc = execFileSync("bash", ["-c", 'readlink -f "$(command -v emcc)"'], { encoding: "utf8" }).trim(); return join(dirname(emcc), "../bin", name); };

function build() {
    const env = { ...process.env, BUILD_DIR: process.env.BUILD_DIR ?? join(root, "build/native"), PATH: `${dirname(tool("wasm-dis"))}:${process.env.PATH}` }, sh = (command, args, more) => execFileSync(command, args, { stdio: "inherit", env: { ...env, ...more } });
    for (const kind of kinds) {
        const folder = join(here, kind), wasm = join(folder, "wasm");
        mkdirSync(wasm, { recursive: true });
        cpSync(join(root, "src/engine"), join(folder, "engine"), { recursive: true });
        if (kind === "code") sh("bash", ["native/compact.sh"], { COVERAGE: "1", OUT_DIR: wasm }); else {
            sh("bash", ["native/compact.sh"], { EMCC_CFLAGS: "--profiling-funcs", OUT_DIR: join(folder, "plain") });
            sh("node", [join(import.meta.dirname, "ways.mjs"), join(folder, "plain/raster.wasm"), join(wasm, "raster.wasm"), join(folder, "list.json")]);
        }
    }
}

/** What a run has left in a folder, as numbers of the conditions in the C code or of the branches in the module */
function collect(kind, folder, target, more) {
    const files = readdirSync(folder).map(name => join(folder, name)), result = { ...more };
    if (kind === "ways") {
        const sum = new Float64Array(new Uint8Array(readFileSync(files[0])).buffer.byteLength / 8);
        for (const file of files) new BigUint64Array(new Uint8Array(readFileSync(file)).buffer).forEach((n, i) => sum[i] += Number(n));
        result.counts = [...sum];
    } else {
        const all = join(folder, "all.profdata");
        execFileSync(tool("llvm-profdata"), ["merge", "-o", all, ...files]);
        const { data: [{ files: seen, functions }] } = JSON.parse(execFileSync(tool("llvm-cov"), ["export", join(here, "code/wasm/raster.wasm"), `-instr-profile=${all}`], { encoding: "utf8", maxBuffer: 2 ** 31 - 1, stdio: ["ignore", "pipe", "inherit"] }));
        const nameOf = file => file.replace(/^.*\/native\//, "");
        result.files = Object.fromEntries(seen.map(({ filename, branches }) => [nameOf(filename), branches.map(([line, column, line2, column2, yes, no]) => [line, column, line2, column2, yes, no])]));
        // Where each function begins and ends. One in a header is there for each file that uses it.
        result.functions = {};
        for (const { name, count, regions: [[line, , end]], filenames: [file] } of functions) {
            const list = result.functions[nameOf(file)] ??= {}, short = name.replace(/^.*[:;]/, "");
            (list[short] ??= [line, end, 0])[2] += count;
        }
    }
    writeFileSync(target, JSON.stringify(result));
    rmSync(folder, { recursive: true });
}

async function run([out]) {
    const { properties } = await import("./properties.mjs"), [part, parts] = values.shard.split("/").map(Number);
    const jobs = Object.keys(properties).filter(name => !values.only || values.only.split(",").includes(name)).flatMap(name => kinds.map(kind => ({ name, kind }))).filter((_, i) => i % parts === part - 1);
    keepList(out);
    await Promise.all(Array.from({ length: +values.jobs }, async () => {
        for (let job; job = jobs.shift();) {
            const { name, kind } = job, folder = resolve(out, `${name}.${kind}.seen`);
            const text = await new Promise(done => execFile("node", [hook, join(import.meta.dirname, "run.mjs"), "--dist", join(here, kind), "--only", name, "--seconds", values.seconds, "--seed", values.seed], { env: { ...process.env, SEEN: folder }, maxBuffer: 2 ** 28 }, (_, text, errors) => done(text + errors)));
            console.log(`${name}, ${kind}: ${text.trim().slice(-600)}`);
            const [, examples, conversions] = text.match(/(\d+) examples and (\d+) conversions/) ?? [];
            if (existsSync(folder)) collect(kind, folder, join(out, `${name}.${kind}.json`), { examples: +examples, conversions: +conversions });
        }
    }));
}

function also([out, name]) {
    const [command, ...args] = process.argv.slice(split + 1), wasm = join(root, "dist/wasm/raster.wasm"), right = readFileSync(wasm);
    keepList(out);
    for (const kind of kinds) try {
        const folder = resolve(out, `${name}.${kind}.seen`);
        copyFileSync(join(here, kind, "wasm/raster.wasm"), wasm);
        const { status, stdout, stderr } = spawnSync(command, args, { env: { ...process.env, SEEN: folder, NODE_OPTIONS: `${process.env.NODE_OPTIONS ?? ""} ${hook}` }, encoding: "utf8", maxBuffer: 2 ** 30 });
        console.log(`${name}, ${kind}: exit ${status}. ${(stdout + stderr).trim().slice(-500)}`);
        if (existsSync(folder)) collect(kind, folder, join(out, `${name}.${kind}.json`), {});
    } finally { writeFileSync(wasm, right); }
}

if (what === "build") build();
else if (what === "run") await run(places);
else if (what === "also") also(places);
else if (what === "report") (await import("./coverage-report.mjs")).report(places, values);
else throw new Error("build, run, also or report");
