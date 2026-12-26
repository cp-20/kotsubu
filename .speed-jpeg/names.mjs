// Which functions with a promise no log says are proven: node names.mjs LOG...
import { readFileSync } from "node:fs";
const files = ["jpeg-lanes.h", "jpeg-coefficients.h", "jpeg-steps.h", "jpeg-reader.c"], all = new Set();
for (const f of files) for (const [, name] of readFileSync("native/" + f, "utf8").matchAll(/^(\w+)\([^;{]*?\)\nPROMISE\(/gm)) all.add(`${name} (${f})`);
const proven = new Set(), failed = new Set(); for (const log of process.argv.slice(2)) for (const [, how, id] of readFileSync(log, "utf8").matchAll(/^(proven|FAILED) (\w+ \([\w.-]+\))/gm)) (how === "proven" ? proven : failed).add(id);
console.log(all.size, "promises in these files,", [...all].filter(x => proven.has(x)).length, "proven; failed:", [...failed].join(", ") || "none", "; open:", [...all].filter(x => !proven.has(x)).join(", "));
