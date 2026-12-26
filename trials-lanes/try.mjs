// try.mjs FILE NAME OPTIONS...: prove NAME with one of these options, chosen by PART
import { readFileSync, writeFileSync } from "node:fs"; import { spawnSync } from "node:child_process";
const [file, name, ...options] = process.argv.slice(2), chosen = options[(process.env.PART - 1) % options.length], f = "native/" + file; let t = readFileSync(f, "utf8");
const at = t.search(new RegExp(`\\n(INLINE|STEP|static) [^\\n;]*\\n${name}\\(`)); if (at < 0) throw new Error(name); const front = t.slice(0, at), from = front.lastIndexOf("Proof:"), end = front.lastIndexOf("*/"); if (from < 0 || t.slice(from, at).includes("PROMISE")) throw new Error("no options in front of " + name);
t = t.slice(0, from) + "Proof: " + chosen + " " + t.slice(end); writeFileSync(f, t); console.log(name, "|", chosen); const start = Date.now();
const r = spawnSync("node", ["native/proofs/memory/prove.mjs", "--limit", process.env.LIMIT ?? "1300", "--lines", "14", name], { encoding: "utf8" }); console.log((r.stdout + r.stderr).slice(-3500)); console.log(name, "|", chosen, "| status", r.status, ((Date.now() - start) / 1000).toFixed(0), "s");
