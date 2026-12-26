import { readFileSync, writeFileSync } from "node:fs";
const f = "native/png-reader.h", t = readFileSync(f, "utf8"), a = `(!(r)->ring ? !(r)->again && (r)->waiting + (uint64_t) (r)->left <= 1u << 31 : ((r)->newest`;
if (t.split(a).length !== 2) throw 1;
writeFileSync(f, t.replace(a, `(!(r)->ring ? !(r)->again && (r)->waiting + (uint64_t) (r)->left <= 1u << 31 : \\\n	((r)->newest`));
