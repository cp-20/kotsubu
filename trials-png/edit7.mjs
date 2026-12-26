import { readFileSync, writeFileSync } from "node:fs";
const change = (f, ...list) => { let t = readFileSync(f, "utf8"); for (const [a, b] of list) { if (t.split(a).length !== 2) throw new Error(f + ": " + t.split(a).length + " " + a); t = t.replace(a, () => b); } writeFileSync(f, t); };
change("native/test/passes.txt", ["    undo_two_rows 1: 0.25", "    undo_four_rows 1: 2 pixels + 65536\n    undo_four_rows 2: 0.25 pixels + 65536\n    undo_two_rows 1: 0.25"],
 ["    deep_pixels: 1 pixels + 65536\n", "    decode_rows: 1 pixels + 65536\n    deep_pixels: 1 pixels + 65536\n"]);
