import { readFileSync, writeFileSync } from "node:fs";
const change = (f, ...list) => { let t = readFileSync(f, "utf8"); for (const [a, b] of list) { if (t.split(a).length !== 2) throw new Error(f + ": " + t.split(a).length + " " + a); t = t.replace(a, () => b); } writeFileSync(f, t); };
change("native/png-reader.c", ["	needs(object(r, sizeof(PngReader)) && PNG_ROW(r) && PNG_KEY(r) && PNG_WINDOW(r) && PNG_LINES(r) && PNG_PIXELS(r) && PNG_PLACES(r))\n",
 "	needs(object(r, sizeof(PngReader)) && PNG_ROW(r) && PNG_KEY(r) && PNG_WINDOW(r) && PNG_PIXELS(r) && PNG_PLACES(r))\n	needs(object(r->zeros, 4 * r->full_w + SLACK))\n"]);
