// The times of proofs from logs into slow.txt, for all functions that it has or should have
import { readFileSync, writeFileSync, existsSync } from "node:fs";
const file = "native/proofs/memory/slow.txt", rows = new Map(readFileSync(file, "utf8").trim().split("\n").map(l => [l.slice(l.indexOf(" ") + 1), +l.split(" ")[0]])), least = Math.min(...rows.values());
for (const log of process.argv.slice(2)) for (const m of readFileSync(log, "utf8").matchAll(/^proven (.*?): \d+ checks \((\d+) s\)$/gm)) { const name = m[1]; if (+m[2] >= least || rows.has(name)) rows.set(name, +m[2]); }
const code = readFileSync("native/resize.c", "utf8"); for (const name of rows.keys()) if (name.endsWith("(resize.c)") && !new RegExp(`\\b${name.split(" ")[0]}\\b`).test(code)) { console.log("gone", name); rows.delete(name); }
writeFileSync(file, [...rows].filter(([, s]) => s >= least).sort((a, b) => b[1] - a[1]).map(([n, s]) => `${s} ${n}\n`).join(""));
