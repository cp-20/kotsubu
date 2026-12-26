// ablate.mjs IN OUT WHAT...: leave parts of the work out, to see what they cost. The output is wrong then, but the tokens stay the same.
import { readFileSync, writeFileSync } from "node:fs";
const [src, out, ...what] = process.argv.slice(2);
let t = readFileSync(src, "utf8");
const r = (a, b) => { if (t.split(a).length !== 2) throw new Error(t.split(a).length + " " + a); t = t.replace(a, () => b); };
for (const w of what) ({
    noload: () => r('GET "%[from]\\nv128.load 0:p2align=0\\nv128.store 0:p2align=0\\n"', 'GET "%[at]\\nv128.load %[value]:p2align=0\\nv128.store 0:p2align=0\\n"'),
    nostore: () => r('GET "%[out]\\n" GET "%[from]\\nv128.load 0:p2align=0\\nv128.store 0:p2align=0\\n"', '""'),
    nocopy: () => { r("		copy(out - distance, distance, length);\n		out += length;\n	}\n	remember", "		out += length;\n	}\n	remember"); },
})[w]();
if (src.startsWith("native")) t = t.replaceAll('#include "', '#include "../native/');
writeFileSync(out, t);
