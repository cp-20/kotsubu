// photo-room.mjs FILE...: photos and large only. For each quality and k more places: bytes, score, butteraugli against 0.3.0 at the same number, and twice the standard error of the butteraugli change
import { readFileSync } from "node:fs";
const rows = process.argv.slice(2).flatMap(f => JSON.parse(readFileSync(f))), names = Object.keys(rows[0].points), m = l => l.reduce((a, b) => a + b, 0) / l.length;
const qs = rows[0].points[names[0]].map(p => p.q); console.log("bytes% score butter%(±2se)".padEnd(20), qs.map(q => ("Q" + q).padStart(24)).join(""));
for (const g of ["photos", "large"]) for (const n of names.slice(1)) { const s = rows.filter(r => r.group === g); console.log((g + " " + n).padEnd(20), qs.map((_, i) => {
    const a = k => s.map(r => r.points[names[0]][i][k]), b = k => s.map(r => r.points[n][i][k]), base = m(a("butter")), d = b("butter").map((x, j) => 100 * (x - a("butter")[j]) / base), c = m(d), se = Math.sqrt(m(d.map(x => (x - c) ** 2)) / (d.length - 1));
    return `${(100 * (m(b("bytes").map((x, j) => x / a("bytes")[j])) - 1)).toFixed(1)} ${(m(b("score")) - m(a("score"))).toFixed(1)} ${c.toFixed(1)}±${(2 * se).toFixed(1)}`.padStart(24); }).join("")); }
