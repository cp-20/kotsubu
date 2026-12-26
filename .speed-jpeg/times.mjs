// times.mjs RUN REPORTS: the table of all pictures
import fs from "node:fs";
const [F, R] = process.argv.slice(2), med = v => { v = [...v].sort((a, b) => a - b); return (v[v.length >> 1] + v[(v.length - 1) >> 1]) / 2; };
const cpus = [["out-3", "EPYC 9V45"], ["out-4", "EPYC 9V74"], ["out-7", "EPYC 7763"]];
const d = cpus.map(([o]) => ["l", "p"].flatMap(k => JSON.parse(fs.readFileSync(`${F}/${o}/${k}.json`)).rows.map(r => ({ id: r.id, m: r.ms.map(med) }))));
const base = m => Math.sqrt(m[0] * m[1]);
let s = "# Times of all 180 public JPEG files\n\nWebP pictures, 360 pixels wide, on GitHub. Milliseconds before and after the five commits (median of 6 rounds), and the change against the mean of two copies of the base.\n\n| Picture | " + cpus.map(c => c[1] + " before | after | change").join(" | ") + " |\n| --- |" + " ---: |".repeat(9) + "\n";
d[0].forEach((r, i) => { s += `| ${r.id} | ` + d.map(x => { const y = x[i]; if (y.id !== r.id) throw new Error(r.id); const b = base(y.m), a = y.m[3]; return `${b.toFixed(2)} | ${a.toFixed(2)} | ${(100 * a / b - 100).toFixed(1)} %`; }).join(" | ") + " |\n"; });
fs.writeFileSync(R + "/times.md", s);
for (const [j, c] of cpus.entries()) for (const g of ["large", "photos"]) {
    const q = d[j].filter(r => r.id.startsWith(g)), ch = q.map(r => [100 * r.m[3] / base(r.m) - 100, r.id]).sort((a, b) => b[0] - a[0]);
    console.log(c[1], g, "before", med(q.map(r => base(r.m))).toFixed(2), "after", med(q.map(r => r.m[3])).toFixed(2), "| slower by more than 1 %:", ch.filter(x => x[0] > 1).map(x => x[1] + " " + x[0].toFixed(1)).join(", ") || "none", "| over 1 % faster:", ch.filter(x => x[0] < -1).length, "of", ch.length);
}
