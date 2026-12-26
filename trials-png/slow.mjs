import { readFileSync, writeFileSync } from "node:fs";
const f = "native/proofs/memory/slow.txt", lines = readFileSync(f, "utf8").trimEnd().split("\n"), more = ["301 undo_four_rows (png-reader.c)", "153 complete_rows (png-reader.c) PNG_IN_RING=1", "92 complete_rows (png-reader.c) PNG_IN_RING=0"];
for (const m of more) { if (lines.some(l => l.endsWith(m.slice(m.indexOf(" "))))) throw new Error(m); const i = lines.findIndex(l => /^\d+ /.test(l) && +l.split(" ")[0] < +m.split(" ")[0]); lines.splice(i, 0, m); }
writeFileSync(f, lines.join("\n") + "\n");
