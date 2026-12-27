// Which functions request memory without the name of an entry in a plan? node requests.mjs compares them with unplanned.txt, and --write
// changes that list. planned.h says how a request names its entry. Then a proof shows that the entry has room, and native/test/memory.mjs
// compares the entry with the plans. Nothing has a plan for SVG files, see ../Rules.lean.
import { globSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";

const native = join(import.meta.dirname, "../.."), list = join(import.meta.dirname, "unplanned.txt"), rows = [];
let planned = 0, first = 0;
for (const file of ["", "svg/", "vp8/", "complete/"].flatMap(folder => globSync(folder + "*.{c,h}", { cwd: native })).sort()) {
    if (file === "planned.h") continue;
    const text = readFileSync(join(native, file), "utf8").replace(/\/\*[^]*?\*\/|\/\/.*/g, ""), without = new Set();
    for (const { index, 0: { length } } of text.matchAll(/\b(?:try_)?(?:malloc|calloc|realloc|aligned_alloc)\(/g)) {
        let end = index + length, depth = 1;
        for (; depth; end++) depth += (text[end] === "(") - (text[end] === ")");
        // The proofs know what an alignment of 16 costs, but not a higher one.
        const request = text.slice(index, end), aligned = request.startsWith("aligned_alloc(");
        if (/\bplanned_first\(/.test(request)) first++;
        else if (aligned ? /^\w+\(16, planned_aligned\(/.test(request) : /\bplanned(?:_each|_constant)?\(/.test(request)) planned++;
        else without.add([...text.slice(0, index).matchAll(/^(?!PROMISE)(\w+)\(/gm)].at(-1)[1]);
    }
    if (without.size) rows.push(`${file}: ${[...without].sort().join(" ")}`);
}
const now = rows.join("\n") + "\n", entries = text => new Set(text.trim().split("\n").flatMap(line => { const [file, names] = line.split(": "); return names.split(" ").map(name => `${file}: ${name}`); }));
console.log(`${planned} requests for memory name an entry of a plan, and ${first} are only for the first attempt. ${entries(now).size} functions have others.`);
if (process.argv[2] === "--write") writeFileSync(list, now);
else {
    const [is, was] = [now, readFileSync(list, "utf8")].map(entries), wrong = [...[...is.difference(was)].map(x => `a request without a plan: ${x}`), ...[...was.difference(is)].map(x => `no longer: ${x}`)];
    if (wrong.length) console.log(["unplanned.txt isn't up to date (requests.mjs --write).", ...wrong].join("\n")), process.exitCode = 1;
}
