// rows.mjs NEW OLD: OLD with the rows of NEW for vp8l-any.c
import { readFileSync, writeFileSync } from "node:fs"; const read = f => { const m = new Map(); let k; for (const l of readFileSync(f, "utf8").trimEnd().split("\n")) l.startsWith(" ") ? m.get(k).push(l) : m.set(k = l, []); return m; };
const [a, b, out] = process.argv.slice(2), n = read(a), o = read(b); o.set("vp8l-any.c", n.get("vp8l-any.c")); writeFileSync(out, [...o].flatMap(([f, l]) => [f, ...l]).join("\n") + "\n");
