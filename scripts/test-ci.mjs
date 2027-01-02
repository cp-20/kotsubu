// Check HEAD before pushing. Each job gets a fresh checkout, HOME and
// toolchain. Only the build and the pictures pass between jobs, as in CI.
// node scripts/test-ci.mjs [--archive built.tar.zst] [package|codecs|simd|formats-1|module|site-astro|...|all] or, for proofs.yml, [compiled|definitions|memory-1|planted-1|planted-programs|planted-compiled|...|proofs]
import { execFileSync, spawnSync } from "node:child_process";
import { copyFileSync, mkdirSync, mkdtempSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join, resolve } from "node:path";
import { parseArgs } from "node:util";

const parts = ["codecs", 1, 2, 3];
const fileJob = part => part === "codecs" ? part : "formats-" + part;
// setup-node switches Node versions after packing, without another npm ci.
const minimum = `(
    cd "$TMPDIR"
    name=node-v22.19.0-linux-x64.tar.xz
    curl -fsSL --retry 3 "https://nodejs.org/dist/v22.19.0/$name" -o "$name"
    echo "c0649af18e6a24f6fe5535a3e86b341dd49a8e71117c8b68bde973ef834f16f2  $name" | sha256sum -c -
    tar -xf "$name"
)
export PATH="$TMPDIR/node-v22.19.0-linux-x64/bin:$PATH"
node --version
npm test`;
const jobs = {
    package: ["", "npm run check", "npm run bench:check", "npm run bench -- --smoke",
        "mkdir artifacts", "npm pack --pack-destination artifacts", "(cd artifacts && sha256sum ./*.tgz > SHA256SUMS && sha256sum --check SHA256SUMS)", minimum],
    simd: ["emscripten", "bash scripts/test-native.sh simd"],
};
for (const part of parts) jobs[fileJob(part)] = [part === "codecs" ? "emscripten" : "emscripten lean", "bash scripts/ci-files.sh " + part];
jobs.module = ["emscripten lean", "bash scripts/ci-files.sh module"];
for (const site of ["astro-oldest", "astro", "vinext", "opennext", "cards"]) jobs["site-" + site] = ["", "npm run test:sites -- " + site];
const tests = Object.keys(jobs);
jobs.compiled = ["emscripten lean", "bash scripts/test-native.sh proofs"];
jobs.definitions = ["lean", "(cd native/proofs && lake build)"];
for (let i = 1; i <= 8; i++) jobs["memory-" + i] = ["cbmc z3", "bash scripts/test-memory.sh --shard " + i + "/8"];
for (let i = 1; i <= 3; i++) jobs["planted-" + i] = ["cbmc z3", "bash scripts/test-planted.sh " + i + "/3"];
jobs["planted-programs"] = ["cbmc lean", "bash scripts/test-planted.sh programs"];
jobs["planted-compiled"] = ["emscripten z3", "bash scripts/test-planted.sh compiled"];

const { positionals, values } = parseArgs({ allowPositionals: true, options: { archive: { type: "string" } } });
const groups = { all: tests, proofs: Object.keys(jobs).filter(name => !tests.includes(name)) };
const names = new Set((positionals.length ? positionals : ["package"]).flatMap(name => groups[name] ?? name));
for (const name of names) if (!Object.hasOwn(jobs, name)) throw new Error("Unknown job: " + name);
if (names.has("module")) for (const part of parts) names.add(fileJob(part));
const root = resolve(import.meta.dirname, "..");
const tmp = mkdtempSync(join(tmpdir(), "kotsubu-ci-"));
const archive = values.archive ? resolve(values.archive) : join(tmp, "built.tar.zst");
const source = join(tmp, "source.git");
try {
    execFileSync("git", ["clone", "--bare", "--no-local", "--depth=1", "-q", root, source], { stdio: "inherit" });
    if (!values.archive) run("build", "emscripten", "npm run build",
        "BUILD_DIR=$PWD/build/native bash scripts/one-cpu.sh bash native/test/references.sh", "node scripts/ci-artifact.mjs");
    for (const name of Object.keys(jobs)) if (names.has(name)) run(name, ...jobs[name]);
} finally {
    rmSync(tmp, { recursive: true, force: true });
}

function run(name, tools, ...commands) {
    console.log("== " + name);
    console.time(name);
    const folder = join(tmp, name), cwd = join(folder, "checkout");
    const env = { HOME: join(folder, "home"), TMPDIR: join(folder, "tmp"), PATH: dirname(process.execPath) + ":/usr/bin:/bin",
        CI: "1", LANG: "C.UTF-8", WRANGLER_SEND_METRICS: "false" };
    mkdirSync(env.HOME, { recursive: true });
    mkdirSync(env.TMPDIR);
    execFileSync("git", ["clone", "--no-local", "--depth=1", "-q", source, cwd], { env, stdio: "inherit" });
    const steps = ["git log -1 --oneline", "npm ci --ignore-scripts"];
    if (tools) steps.push("bash scripts/toolchain.sh " + tools, "source build/tools/env.sh");
    if (name !== "build") {
        mkdirSync(join(cwd, "build"), { recursive: true });
        copyFileSync(archive, join(cwd, "build/built.tar.zst"));
        if (name === "module") for (const part of parts) {
            const file = "files-" + part + ".tar.zst";
            copyFileSync(join(tmp, file), join(cwd, "build", file));
        }
        steps.push("tar --zstd -xf build/built.tar.zst", "rm build/built.tar.zst", "node scripts/assemble.mjs --check");
    }
    const result = spawnSync("bash", ["-eo", "pipefail", "-c", [...steps, ...commands].join("\n")], { cwd, env, stdio: "inherit" });
    if (result.error) throw result.error;
    if (result.status !== 0) throw new Error(name + " failed (" + (result.signal ?? result.status) + ")");
    if (name === "build") copyFileSync(join(cwd, "built.tar.zst"), archive);
    for (const part of parts) if (name === fileJob(part)) {
        const file = "files-" + part + ".tar.zst";
        copyFileSync(join(cwd, "build", file), join(tmp, file));
    }
    rmSync(folder, { recursive: true });
    console.timeEnd(name);
}
