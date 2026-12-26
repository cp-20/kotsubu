// node make-table.mjs FOLDER CPU: the stages of the encoder in cycles for each macroblock, now | least by operations
import { readFileSync, readdirSync } from "node:fs"; const [dir, cpu] = process.argv.slice(2), read = f => JSON.parse(readFileSync(f));
const runs = readdirSync(dir).filter(d => d.startsWith("out-")).map(d => `${dir}/${d}`).filter(d => readFileSync(d + "/cpu.txt", "utf8").includes(cpu)), profiles = runs.map(d => read(d + "/profile.json"));
if (!runs.length) throw new Error("no such machine"); const ops = Object.fromEntries(["w", "second", "fine"].map(n => [n, read(`${runs[0]}/${n}-ops.json`)]));
const stages = { "import": ["import_planes", "import_colors", "import_pixels"], "edges": ["large_edges"], "errors of 16x16 and color modes": ["large_errors"], "4x4 modes": ["code_split", "keep_split"], "16x16: transform, cost, code": ["transform_large", "cost_of_large", "second_forward", "code_large", "second_inverse"], "colors: 4 modes, cost, code": ["try_colors", "code_chroma"],
    "levels to symbols": ["put_tokens", "put_large", "complete_large"], "counting": ["begin_batch", "count_symbols", "count_branches"], "probabilities, header": ["write_probabilities", "code_single"], "expand symbols": ["expand"], "ranges": ["code_ranges_8", "code_ranges_16"], "bytes": ["write_units", "advance_slowly", "write_slowly"], "order of partitions": ["code_partitions"] };
const mean = v => v.reduce((a, b) => a + b, 0) / v.length, groups = Object.keys(profiles[0].groups);
const now = (g, n, f) => mean(profiles.map(p => p.groups[g][n].by[f] ?? 0)), least = (g, n, f) => ops[n][g]["$" + f]?.least ?? 0;
console.log(`${profiles[0].cpu}, ${runs.length} runs\n| | ${groups.join(" | ")} |`);
console.log("| ms | " + groups.map(g => ["w", "second"].map(n => mean(profiles.map(p => p.groups[g][n].ms)).toFixed(3)).join(" → ")).join(" | ") + " |");
console.log("| cycles | " + groups.map(g => ["w", "second"].map(n => mean(profiles.map(p => p.groups[g][n].cycles)).toFixed(0)).join(" → ")).join(" | ") + " |");
const used = new Set(Object.values(stages).flat());
for (const [s, fs] of Object.entries(stages)) console.log(`| ${s} | ` + groups.map(g => { const t = (h, n) => fs.reduce((a, f) => a + h(g, n, f), 0).toFixed(0); return `${t(now, "w")} → ${t(now, "second")} / ${t(least, "second")}`; }).join(" | ") + " |");
console.log("| rest | " + groups.map(g => { const t = n => mean(profiles.map(p => Object.entries(p.groups[g][n].by).reduce((a, [f, c]) => a + (used.has(f) ? 0 : c), 0))).toFixed(0), l = Object.entries(ops.second[g]).reduce((a, [f, b]) => a + (used.has(f.slice(1)) ? 0 : b.least), 0).toFixed(0); return `${t("w")} → ${t("second")} / ${l}`; }).join(" | ") + " |");
console.log("inside 4x4 (module with more functions):"); for (const f of ["score_submodes", "next_score", "try_block", "code_block", "code_split", "surround", "keep_split"]) console.log(`| ${f} | ` + groups.map(g => `${now(g, "fine", f).toFixed(0)} / ${least(g, "fine", f).toFixed(0)}`).join(" | ") + " |");
