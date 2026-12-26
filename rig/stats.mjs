import { readFileSync, writeFileSync } from "node:fs"; import { execSync } from "node:child_process";
execSync("rm -rf rig/k-stats; cp -r native rig/k-stats"); const f = "rig/k-stats/vp8l-any.c"; let t = readFileSync(f, "utf8");
const put = (a, b) => { if (t.split(a).length !== 2) throw Error("not once: " + a.slice(0, 80)); t = t.replace(a, () => b); };
put("	const uint32_t above_cost = p->far[0], left_cost = p->far[1];\n", "	const uint32_t above_cost = p->far[0], left_cost = p->far[1];\n	unsigned reach = 0; stats[0] += m;\n");
put("			mark &= BEGINS;\n", "			mark &= BEGINS;\n		stats[1]++; if (r >= reach && !mark) stats[2]++; else if (!mark) stats[3]++; if (r >= reach && mark) stats[4]++; if (mark & BEGINS) stats[5]++; if (mark & (BEGINS - 1)) stats[6]++;\n");
t = t.replaceAll("REACH(r + run, price", "stats[7]++; reach = r + run > reach ? r + run : reach; REACH(r + run, price").replaceAll("REACH(r + length, price", "stats[8]++; reach = r + length > reach ? r + length : reach; REACH(r + length, price");
put("/* The cheapest way from", "unsigned stats[16];\n/* The cheapest way from"); writeFileSync(f, t);
let g = readFileSync("rig/force2.c", "utf8"); writeFileSync("rig/force-stats.c", g + "\nEMSCRIPTEN_KEEPALIVE unsigned *numbers(void) { return stats; }\n");
execSync("sed 's#rig/force2.c#rig/force-stats.c#' rig/rigb.sh > rig/rigs.sh; bash rig/rigs.sh stats rig/k-stats", { stdio: "inherit" });
const e = await (await import(process.cwd() + "/rig/rig-stats.mjs")).default(), sums = {};
console.log("group all | visited outside inside-plain starts begins candidates runs longer");
for (const l of readFileSync("raw-360/list.txt", "utf8").trim().split("\n")) {
    const [id, G, w, h, colors] = l.split(" "); if (!/screens|drawings/.test(G)) continue; const g = G + (colors <= 256 ? "-palette" : "");
    const b = readFileSync("raw-360/" + id), at = e._malloc(b.length); e.HEAPU8.set(b, at); const p = e._numbers(); e.HEAPU8.fill(0, p, p + 64);
    e._size_of(at, +w, +h, colors <= 256 ? -2 : 0); e._free(at); const s = sums[g] ??= Array(10).fill(0); s[9]++; for (let k = 0; k < 9; k++) s[k] += new DataView(e.HEAPU8.buffer).getUint32(p + 4 * k, true);
}
for (const [g, s] of Object.entries(sums)) console.log(g.padEnd(18), s[9], Math.round(s[0] / s[9]), "|", s.slice(1, 9).map(x => (100 * x / s[0]).toFixed(1)).join(" "));
