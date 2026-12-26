// node tested.mjs LOG: the ways in the output of `prove.sh ways` as patterns for TESTED in never.mjs, for each function
import { readFileSync } from "node:fs";
const by = {}, seen = new Set();
for (const line of readFileSync(process.argv[2], "utf8").split("\n")) {
	const m = /^([a-z_0-9]+): no proof goes where this is (.*)$/.exec(line); if (!m) continue;
	const cut = m[2].length > 230, way = m[2].replace(/\$\d+/g, "$");
	const short = way.length <= 130 ? way : way.slice(0, 118) + " *";
	(by[m[1]] ??= []).push(short + (cut && way.length <= 130 ? "*" : ""));
}
for (const [name, ways] of Object.entries(by)) console.log(`${name}\n${ways.map(w => `        ${JSON.stringify(w)},`).join("\n")}`);
