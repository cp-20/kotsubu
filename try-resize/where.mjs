// GROUP=… node where.mjs NAME: which pixels differ from base (needs the json of the last run)
import { readFileSync } from "node:fs"; const r = JSON.parse(readFileSync(`../resize/${process.env.GROUP}.json`)), i = +process.argv[2];
for (const x of r.filter(x => x.sums[i] !== x.sums[0])) console.log(x.id, x.w, x.h, x.ow, x.oh, "clear", x.clear);
