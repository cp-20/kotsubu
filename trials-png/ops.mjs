// ops.mjs WAT...: which instructions the functions have
import { readFileSync } from "node:fs";
for (const f of process.argv.slice(2)) for (const part of readFileSync(f, "utf8").split(/\n \(func /).slice(1)) {
    const name = part.split(/\s/)[0], count = {};
    for (const [, op] of part.matchAll(/\(((?:i32|i64|v128|i8x16|i16x8|i32x4|i64x2|f64)\.[\w.]+|call|br_if|if|loop|select)/g)) count[op] = (count[op] ?? 0) + 1;
    const all = Object.values(count).reduce((a, b) => a + b, 0);
    if (all > 400) console.log(name, all, Object.entries(count).sort((a, b) => b[1] - a[1]).slice(0, 22).map(([o, n]) => `${o} ${n}`).join(", "));
}
