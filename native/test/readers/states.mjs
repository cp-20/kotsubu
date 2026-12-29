// A short search with random valid and damaged files, always the same ones: test/properties/states.mjs looks for wrong accesses, for memory that stays, and for what is left of an
// earlier picture. Longer ones with other numbers are started by hand.
import { spawnSync } from "node:child_process";
import { resolve } from "node:path";

const script = resolve(import.meta.dirname, "../../../test/properties/states.mjs"), counts = { wrong: 1500, lanes: 500, refused: 250, again: 1500, filled: 1500 };
let bad = 0;
for (const [mode, count] of Object.entries(counts)) {
    const { status } = spawnSync(process.execPath, [script, mode, "--count", String(count), "--seconds", "600", "--seed", process.env.SEED ?? "1"], { stdio: "inherit" });
    if (status !== 0) console.error(`${mode}: something is wrong`), bad++;
}
process.exitCode = bad ? 1 : 0;
