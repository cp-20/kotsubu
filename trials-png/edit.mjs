import { readFileSync, writeFileSync } from "node:fs";
const change = (f, ...list) => { let t = readFileSync(f, "utf8"); for (const [a, b] of list) { if (t.split(a).length !== 2) throw new Error(f + ": " + t.split(a).length + " " + a); t = t.replace(a, () => b); } writeFileSync(f, t); };
change("docs/correctness.md", ["time. It restores one or two rows at once, recognizes rows that are the same as\nthe one above, and hands them on eight at a time. An interlaced picture has up\nto seven smaller ones inside, one after the other.",
 "time. It restores one, two or four rows at once, recognizes rows that are the\nsame as the one above, and hands them on eight at a time. An interlaced picture\nhas up to seven smaller ones inside, one after the other."],
 ["  six steps: get bytes, move them, restore one or two rows, repeat a row, hand\n  rows on, and begin the next of the smaller pictures. They can come in any\n  order in which each one is allowed.",
 "  six steps: get bytes, move them, restore one or two rows, repeat a row, hand\n  rows on, and begin the next of the smaller pictures. They can come in any\n  order in which each one is allowed. Four rows at once are two of these steps."]);
change("native/proofs/Spec/PngRing.lean", ["The two-row kernels take the row above before writing the second result.\nThe second store may reuse that place when there is nothing waiting. -/",
 "The two-row kernels take the row above before writing the second result.\nThe second store may reuse that place when there is nothing waiting.\nFour rows at the same time count as two pairs, one after the other. -/"]);
change("native/proofs/Spec/PngReading.lean", ["  decode    PNG_DECODE    decode_rows() restores one row, or two at the same time",
 "  decode    PNG_DECODE    decode_rows() restores one row, or two at the same time (four are two of these steps)"]);
change("native/proofs/memory/faults.c", ["int\nbad_png_undelivered_copy(const PngReader *r)",
 "int\nbad_png_last_four(const PngReader *r)\nPNG_RESERVE(r)\n{\n\treturn r->newest == 4 && r->waiting == 1 && r->direct && !r->again ? 4 : 0;\n}\n\nint\nbad_png_undelivered_copy(const PngReader *r)"]);
