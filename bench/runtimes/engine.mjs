// ENGINE bench/runtimes/engine.mjs MODULE JOBS ROUNDS SKIPPED OUT.json, for Node.js, Bun and the shell of SpiderMonkey. It does what src/engine does, and nothing more. All other hosts write the same file.
const node = globalThis.process?.getBuiltinModule?.("node:fs"), args = node ? process.argv.slice(2) : scriptArgs, [path, list, rounds, skipped, out] = args;
const bytesOf = file => node ? new Uint8Array(node.readFileSync(file)) : os.file.readFile(file, "binary"), textOf = file => node ? node.readFileSync(file, "utf8") : os.file.readFile(file);
const jobs = textOf(list).trim().split("\n").map(line => { const [name, file, svg, ...rest] = line.split("\t"); return { name, input: bytesOf(file), svg: svg === "1", rest: rest.map(Number), times: [] }; });
const code = bytesOf(path), now = () => performance.now();
let t = now();
const wasm = new WebAssembly.Module(code), compile = now() - t;
let instances = 0, v, bytes, words;
function fresh() { v = new WebAssembly.Instance(wasm, {}).exports, v._initialize(), instances++, bytes = undefined; }
t = now(), fresh();
const instance = now() - t;
const look = () => { if (!bytes?.length) bytes = new Uint8Array(v.memory.buffer), words = new Uint32Array(v.memory.buffer); };
function convert({ input, svg, rest: [w, h, quality, format] }) {
    const at = v.malloc(input.length);
    if (!at) return { status: 413 };
    look(), bytes.set(input, at);
    const r = (svg ? v.svg_convert(at, input.length, w, h, quality, format, 1) : v.proxy_convert(at, input.length, w, h, quality, format, 0, 0, 1, 0, 0)) >>> 2;
    look();
    const status = words[r], width = words[r + 1], height = words[r + 2], frames = words[r + 5];
    if (status) { v.free_output(); return { status }; }
    const data = new Uint8Array(words[r + 9]);
    let to = 0;
    for (let piece = words[r + 7] >>> 2; piece; piece = words[piece] >>> 2) { const start = words[piece + 1], length = words[piece + 2]; data.set(bytes.subarray(start, start + length), to), to += length; }
    v.free_output();
    return { status, width, height, frames, data };
}
// FNV-1a with 64 bits, as in c/common.h. The factor is 2 ** 40 + 435.
function hashOf(data) {
    let low = 0x84222325, high = 0xcbf29ce4;
    for (const byte of data) { low = (low ^ byte) >>> 0; const n = low * 435; high = (high * 435 + Math.floor(n / 2 ** 32) + (low << 8 >>> 0)) % 2 ** 32, low = n % 2 ** 32; }
    return high.toString(16).padStart(8, "0") + low.toString(16).padStart(8, "0");
}
for (let round = 0; round < rounds; round++) for (const job of jobs) {
    if (job.status) continue;
    const start = now(), r = convert(job), ms = now() - start;
    if (!round) { const { data, ...rest } = r; Object.assign(job, rest, { size: data?.length ?? 0, hash: data && hashOf(data), first: ms }); }
    if (round >= skipped) job.times.push(ms);
    // As in the package, nobody uses an instance again after it has run out of memory. The later rounds leave this picture out.
    if (r.status) fresh();
}
const middle = a => a.sort((x, y) => x - y)[a.length >> 1], versions = globalThis.process?.versions;
const result = JSON.stringify({ runtime: versions?.bun ? `Bun ${versions.bun}` : versions ? `Node.js ${versions.node}, V8 ${versions.v8}` : "SpiderMonkey 162.0.2", module: path, compile, cached: null, instance, instances, memory: v.memory.buffer.byteLength / 2 ** 20,
    high: node ? /VmHWM:\s+(\d+)/.exec(textOf("/proc/self/status"))[1] / 1024 : null, input: jobs.reduce((n, j) => n + j.input.length, 0) / 2 ** 20,
    jobs: jobs.map(({ input, svg, rest, times, ...j }) => ({ ...j, ms: middle(times) ?? 0, least: times[0] ?? 0 })) });
if (node) node.writeFileSync(out, result); else os.file.writeTypedArrayToFile(out, Uint8Array.from(result, c => c.charCodeAt(0)));
