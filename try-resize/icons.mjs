// node icons.mjs FOLDER: the resizer alone, each EPYC machine by itself. Packages: old, copy, new
import { existsSync, readFileSync, readdirSync } from "node:fs";
const d = process.argv[2], sum = (r, e) => r.reduce((s, x) => s + x.best[e], 0);
for (const g of ["icons-png-300", "icons-png-512", "icons-webp-300", "icons-webp-512", "screens-webp"])
	for (const p of readdirSync(d).filter(p => existsSync(`${d}/${p}/${g}.json`))) {
		const cpu = /Model name:\s*(.*)/.exec(readFileSync(`${d}/${p}/log.txt`, "utf8"))[1], rows = JSON.parse(readFileSync(`${d}/${p}/${g}.json`)).filter(r => r.best);
		const each = rows.map(r => [200 * r.best[2] / (r.best[0] + r.best[1]) - 100, r]).sort((a, b) => a[0] - b[0]);
		console.log(g, cpu, `${sum(rows, 0).toFixed(2)} ms, copy ${(100 * sum(rows, 1) / sum(rows, 0) - 100).toFixed(1)}, new ${(200 * sum(rows, 2) / (sum(rows, 0) + sum(rows, 1)) - 100).toFixed(1)} %; median ${each[each.length >> 1][0].toFixed(1)}; slower than +2 %: ${each.filter(e => e[0] > 2).length} of ${each.length}; worst:`,
			each.slice(-4).map(([c, r]) => `${r.id.split("/")[1]} ${r.w}x${r.h}>${r.ow}x${r.oh} ${c.toFixed(0)}% of ${(1000 * r.best[0]).toFixed(0)}us`).join(", "));
	}
