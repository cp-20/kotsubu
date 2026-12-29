// Can states.mjs find anything? Plant mistakes in a copy of the C code, build the module, and search: node test/properties/states-planted.mjs [--seconds 60] [--jobs 2] [--shard 1/4] [WORDS...]
// [what, mode, KIND of files or "", file, before, after]
import { execFile } from "node:child_process";
import { cpSync, mkdirSync, readFileSync, rmSync, symlinkSync, writeFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { parseArgs } from "node:util";

const mistakes = [
    ["a reader of deflate data that is gone still owns the tables", "again", "png", "zlib-reader.c", "\tif (owner == z)\n\t\towner = z->litlen == ZLIB_LITLEN ? &owner : NULL;\n\tfree(z->kept);", "\tfree(z->kept);"],
    ["the levels for a gamma stay when the depth is another one", "again", "png", "png-reader.c", "shared_gamma == r->gamma && shared_largest == largest", "shared_gamma == r->gamma"],
    ["the tables of a scan stay for the next picture", "again", "jpeg", "jpeg-reader.c", "s->tables = ++numbers.last;", "s->tables = numbers.last = 1;"],
    ["colors behind the end of a small table are those of a frame before", "again", "gif", "gif-reader.c", "\tmemset(colors + count, 0, (COLORS - count) * 4);\n", ""],
    ["the canvas of an animation begins with old bytes", "filled", "gif", "gif-reader.c", "canvas = calloc(1, planned(room,", "canvas = malloc(planned(room,"],
    ["fax data can use codes that the table doesn't have", "filled", "tiff", "tiff-fax.c", "calloc(1, planned_constant(sizeof(FaxCodes), PLAN_FAX_CODES))", "malloc(planned_constant(sizeof(FaxCodes), PLAN_FAX_CODES))"],
    ["coefficients of the last picture stay where a scan has none", "filled", "jpeg", "jpeg-reader.c", "\t\t\tmemset(row_of(s, p) + p->row_bytes - n, 0, n);\n", "\t\t\t(void) n;\n"],
    ["a reader of JPEG files keeps the codes of its scans", "wrong", "jpeg", "jpeg-reader.c", "\tfree(r->kept_codes);\n", ""],
    ["a frame may stand beyond the right side", "wrong", "gif", "gif-reader.c", "r.x + r.w > g->width || ", ""],
    ["a scan may have levels behind the last one", "wrong", "jpeg", "jpeg-reader.c", "s->last < s->first || s->last > 63", "s->last < s->first"],
    ["the lists of the lanes have no end", "lanes", "", "jpeg-lanes.h", " | (to + block > lane_room[i])", ""],
    ["the lanes count more markers than there is room for", "lanes", "", "jpeg-lanes.h", "lanes.marks < lane_limits.marks &&", "lanes.marks < 100 * lane_limits.marks &&"],
    ["nobody asks whether there is memory for a scan", "refused", "jpeg", "jpeg-reader.c", "\tr->scan = calloc(1, sizeof(Scan));\n", "\tr->scan = calloc(1, sizeof(Scan));\n\tr->scan->first = 0;\n"],
];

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
    const built = mode === "again" ? await run("bash", ["-c", 'OUT_DIR=$PWD/build/wasm bash native/compact.sh && cp build/wasm/raster.wasm dist/wasm/ && bash test/properties/states.sh none'], { cwd: copy, env }) : await run("bash", ["test/properties/states.sh", mode], { cwd: copy, env });
    if (built.code) { console.log(`${what}: no module: ${built.text.split("\n").filter(line => /error/i.test(line)).join(" ").slice(0, 600)}`), bad++; continue; }
    const { code, text: found } = await run(process.execPath, ["test/properties/states.mjs", mode, "--seconds", values.seconds, "--jobs", values.jobs, "--seed", values.seed, ...kind ? ["--only", kind] : []], { cwd: copy, env });
    const first = found.split("\n").filter(line => /example \d+/.test(line) && !/slowest|no file/.test(line));
    if (!code || !first.length) bad++;
    console.log(`${first.length ? "found" : "NOT FOUND"}: ${what} (${mode} ${kind}): ${first[0]?.slice(0, 260) ?? found.slice(-300)}`);
    rmSync(copy, { recursive: true, force: true });
}
process.exitCode = bad ? 1 : 0;
