// Count how often each branch of a WebAssembly module goes each way: ways.mjs WASM TARGET LIST. This is for the module of the package, as the optimizer has left it. There, a function in C can have become
// several ones, each with branches of its own. TARGET counts in a memory of its own, and LIST (JSON) says what stands where: [function, kind, condition, number of ways], eight bytes for each way.
import { execFileSync } from "node:child_process";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

const [from, to, list] = process.argv.slice(2), work = mkdtempSync(join(tmpdir(), "ways-")), options = { maxBuffer: 2 ** 30, encoding: "utf8" };
const text = execFileSync("wasm-dis", ["-all", from], options), found = [], pieces = [], open = [];
let place = 0, name;
/* Each expression is { op, words, children: [[begin, end]] } while it is open. */
for (const { 0: token, index } of text.matchAll(/"(?:[^"\\]|\\.)*"|;;.*|[()]|[^\s()"]+/g)) {
    if (token === "(") open.push({ begin: index, words: [], children: [] });
    else if (token !== ")") { if (!token.startsWith(";;")) open.at(-1).words.push(token); if (open.length === 2 && open[1].words[0] === "func") name = open[1].words[1]; } else {
        const it = open.pop(), [op, ...words] = it.words, end = index + 1;
        open.at(-1)?.children.push([it.begin, end, op]);
        // The condition is the last one, or the one in front of "then".
        const condition = op === "if" ? it.children[it.children.findIndex(child => child[2] === "then") - 1] : op === "br_if" || op === "br_table" ? it.children.at(-1) : undefined;
        if (!condition) continue;
        const ways = op === "br_table" ? words.length : 2;
        found.push([name, op, text.slice(condition[0], condition[1]).replace(/\s+/g, " "), ways]);
        pieces.push([condition[0], `(call $way (i32.const ${place}) (i32.const ${ways - 1}) `], [condition[1], ")"]);
        place += ways;
    }
}
let at = 0, result = "";
for (const [where, more] of pieces.sort((a, b) => a[0] - b[0])) result += text.slice(at, where) + more, at = where;
const pages = Math.ceil(place * 8 / 65536), last = text.lastIndexOf(")");
result += text.slice(at, last) + `
 (memory $ways ${pages} ${pages})
 (export "ways" (memory $ways))
 (func $way (param $place i32) (param $last i32) (param $value i32) (result i32)
  (local $at i32)
  (local.set $at (i32.shl (i32.add (local.get $place) (select (local.get $value) (local.get $last) (i32.lt_u (local.get $value) (local.get $last)))) (i32.const 3)))
  (i64.store $ways (local.get $at) (i64.add (i64.load $ways (local.get $at)) (i64.const 1)))
  (local.get $value)))
`;
writeFileSync(join(work, "ways.wat"), result);
execFileSync("wasm-as", ["-all", join(work, "ways.wat"), "-o", to], { stdio: "inherit" });
writeFileSync(list, JSON.stringify(found));
rmSync(work, { recursive: true });
console.log(`${found.length} branches with ${place} ways`);
