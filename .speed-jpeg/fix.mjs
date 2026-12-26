import fs from "node:fs"; const f = "native/jpeg-lanes.h"; let s = fs.readFileSync(f, "utf8");
const swap = (a, b) => { if (s.split(a).length !== 2) throw new Error("not once: " + a); s = s.replace(a, () => b); };
swap(` * many instructions are in a row. The next bit is the highest one of the word here. So its
 * next bits need no mask, and only a multiplication by the size of an entry. The bits of
 * the byte in front of them come to the end of the word. The last of these would be left when
 * a block ends, so that one is removed. */`, ` * many instructions are in a row. The next bit is the highest one of the word here. So its
 * next bits need no mask, and only a multiplication by the size of an entry. The eight bits
 * in front of it would come to the end of the word, so they are removed. */`);
swap("i64.or\\ni64.rotr\\ni64.const -2\\ni64.and\\n", "i64.or\\ni64.rotr\\ni64.const -256\\ni64.and\\n");
fs.writeFileSync(f, s);
