// node entries.mjs LOG NAME...: change TESTED in never.mjs as `prove.sh ways` said. The functions NAME don't count.
import { readFileSync, writeFileSync } from "node:fs";
const [log, ...skip] = process.argv.slice(2), file = "native/test/never.mjs", lines = readFileSync(log, "utf8").split("\n");
let text = readFileSync(file, "utf8"); const NEW = { areas_table: "SIZES" };
const block = name => { const at = text.search(new RegExp(`^    \\["${name}", [A-Z]+, \\[\\n`, "m")); if (at < 0) return null; const end = text.indexOf("\n    ]],\n", at) + 9; return [at, end, text.slice(at, end)]; };
for (const line of lines) {
	const m = /^never\.mjs has (.*) for ([a-z_0-9]+) (\d+) times, but the code has it (\d+) times\.$/.exec(line); if (!m || skip.includes(m[2])) continue;
	const b = block(m[2]), item = `        ${JSON.stringify(m[1])},\n`; let [at, end, old] = b, parts = old.split(item); if (parts.length - 1 !== +m[3]) throw new Error(line);
	const all = Array(+m[4]).fill(item).join(""); text = text.slice(0, at) + parts[0] + all + parts.slice(1).join("") + text.slice(end);
}
const add = {};
for (const line of lines) {
	const m = /^([a-z_0-9]+): no proof goes where this is (.*)$/.exec(line); if (!m || skip.includes(m[1])) continue;
	const way = m[2].replace(/\$\d+/g, "$"); (add[m[1]] ??= []).push(`        ${JSON.stringify(way.length <= 130 ? way : way.slice(0, 118) + "*")},\n`);
}
for (const [name, items] of Object.entries(add)) {
	const b = block(name);
	if (b) text = text.slice(0, b[1] - 9) + "\n" + items.join("") + "    ]],\n" + text.slice(b[1]);
	else { const [at] = block("area_pairs"); text = text.slice(0, at) + `    ["${name}", ${NEW[name] ?? "SIZES"}, [\n${items.join("")}    ]],\n` + text.slice(at); }
}
text = text.replace(/^    \["[a-z_]+", [A-Z]+, \[\n    \]\],\n/gm, "");
writeFileSync(file, text);
