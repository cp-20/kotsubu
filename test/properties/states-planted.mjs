// Can states.mjs find anything? Plant mistakes in a copy of the C code, build the module, and search: node test/properties/states-planted.mjs [--seconds 60] [--jobs 2] [--shard 1/4] [WORDS...]
import { execFile } from "node:child_process";
import { cpSync, mkdirSync, readFileSync, rmSync, symlinkSync, writeFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { parseArgs } from "node:util";
import mistakes from "./states-mistakes.mjs";

const { values, positionals: words } = parseArgs({ allowPositionals: true, options: { seconds: { type: "string", default: "60" }, jobs: { type: "string", default: "2" }, shard: { type: "string", default: "1/1" }, seed: { type: "string", default: "1" } } });
const root = resolve(import.meta.dirname, "../.."), [part, parts] = values.shard.split("/").map(Number), run = (command, args, options) => new Promise(done => execFile(command, args, { maxBuffer: 2 ** 26, ...options }, (error, out, errors) => done({ code: error ? error.code ?? 1 : 0, text: out + errors })));
let bad = 0;
for (const [i, [what, mode, kind, file, before, after]] of mistakes.entries()) {
    if (i % parts !== part - 1 || words.length && !words.some(word => `${what} ${mode} ${file}`.includes(word))) continue;
    // A whole copy, so that states.sh and states.mjs find everything where it usually is
    const copy = join(root, "build/states/planted", String(i)), source = join(copy, "native", file);
    rmSync(copy, { recursive: true, force: true }), mkdirSync(join(copy, "build"), { recursive: true });
    for (const name of ["native", "src", "test", "dist"]) cpSync(join(root, name), join(copy, name), { recursive: true, filter: path => !path.includes("/.lake") });
    for (const name of ["node_modules", "package.json"]) symlinkSync(join(root, name), join(copy, name));
    const text = readFileSync(source, "utf8");
    if (text.split(before).length !== 2) { console.log(`${what}: the code has changed`), bad++; continue; }
    writeFileSync(source, text.replace(before, () => after));
    const env = { ...process.env, BUILD_DIR: process.env.BUILD_DIR ?? join(root, "build/native") };
    const built = mode === "again" ? await run("bash", ["-c", 'OUT_DIR=$PWD/dist/wasm node native/parts.mjs && bash test/properties/states.sh none'], { cwd: copy, env }) : await run("bash", ["test/properties/states.sh", mode], { cwd: copy, env });
    if (built.code) { console.log(`${what}: no module: ${built.text.split("\n").filter(line => /error/i.test(line)).join(" ").slice(0, 600)}`), bad++; continue; }
    const { code, text: found } = await run(process.execPath, ["test/properties/states.mjs", mode, "--seconds", values.seconds, "--jobs", values.jobs, "--seed", values.seed, ...kind ? ["--only", kind] : []], { cwd: copy, env });
    const first = found.split("\n").filter(line => /example \d+/.test(line) && !/slowest|no file/.test(line));
    if (!code || !first.length) bad++;
    console.log(`${first.length ? "found" : "NOT FOUND"}: ${what} (${mode} ${kind}): ${first[0]?.slice(0, 260) ?? found.slice(-300)}`);
    rmSync(copy, { recursive: true, force: true });
}
process.exitCode = bad ? 1 : 0;
