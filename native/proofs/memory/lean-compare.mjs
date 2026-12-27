// Runs the functions of lean-cases.mjs in C, and what lean.mjs makes of them in Lean. lean.mjs may only make something else of a function that
// CBMC refuses. Needs cc, goto-cc, cbmc and lean.
//     node native/proofs/memory/lean-compare.mjs [NAMES]
import { execFile } from "node:child_process";
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { availableParallelism, tmpdir } from "node:os";
import { join } from "node:path";
import { promisify } from "node:util";
import { cases } from "./lean-cases.mjs";
import { translated } from "./lean.mjs";

const run = promisify(execFile), folder = mkdtempSync(join(tmpdir(), "kotsubu-")), spec = join(import.meta.dirname, "../Spec");
const only = new RegExp(process.argv[2] ?? ""), numbers = "#include <stdint.h>\n#include <stddef.h>\n", to = [0, 1, 2, 3, 4, 5, 6, 7];
const lean = file => run("lean", file, { env: { ...process.env, LEAN_PATH: folder }, maxBuffer: 2 ** 28 });

/** What C gives, the text in Lean or why there is none, and whether CBMC accepts the call */
async function both(example, k) {
    const file = join(folder, `case${k}.c`), called = join(folder, `call${k}.c`), program = join(folder, `case${k}`), first = example.to ?? to, { from, n, type = "int" } = example;
    writeFileSync(file, `${numbers}${example.code}\n`);
    writeFileSync(called, `#ifndef CBMC\n#define __has_feature(x) 0\n#endif\n${numbers}#include <stdio.h>\n${example.code}
int main(void)
{
	int to[16] = { ${first} };
	${from ? `const ${type} from[16] = { ${from} };` : ""}
	int result = whole(to${from ? ", from" : ""}${n === undefined ? "" : `, ${n}`});
#ifndef CBMC
	printf("%d", result);
	for (int i = 0; i < 8; i++)
		printf(" %d", to[i]);
#endif
	return 0;
}
`);
    await run("cc", ["-std=gnu11", "-O2", "-w", called, "-o", program]);
    const answer = { ...example, k, c: (await run(program)).stdout };
    try {
        const list = all => `(fun i => #[${all.join(", ")}].getD i 0)`;
        const [, text] = translated({ source: file, whole: true, target: "", space: `Kotsubu.Spec.Case${k}`, what: "", functions: /^whole$/ });
        const start = [`to := ${list(first)}`, ...from ? [`«from» := ${list(from)}`] : [], ...n === undefined ? [] : [`n := ${n}`]];
        answer.lean = `${text.replace(/^import .*\n/gm, "")}\nnamespace Kotsubu.Spec.Case${k}\ndef out : List Int :=\n  let r := Whole.run 200 { (default : Whole.State) with ${start.join(", ")} }\n  (r.result : Int) :: (List.range 8).map fun i => (r.to i : Int)\n#eval IO.println s!"case ${k}: {" ".intercalate (out.map toString)}"\nend Kotsubu.Spec.Case${k}\n`;
    } catch (error) {
        answer.stopped = error.message.replace(/^\S*: |: \{[^]*/g, "");
        return answer;
    }
    await run("goto-cc", ["-DCBMC", "-DNDEBUG", "-std=gnu11", "-include", join(import.meta.dirname, "wasm32.h"), called, "-o", `${program}.bin`]);
    answer.accepted = await run("cbmc", ["--bounds-check", "--pointer-check", "--pointer-overflow-check", "--signed-overflow-check", "--div-by-zero-check", "--undefined-shift-check", "--unwind", "40", "--unwinding-assertions", `${program}.bin`]).then(() => true, () => false);
    return answer;
}

try {
    mkdirSync(join(folder, "Spec"));
    for (const name of ["Loop", "Pointers"]) await lean(["-o", join(folder, `Spec/${name}.olean`), join(spec, `${name}.lean`)]);
    const waiting = cases.map((c, k) => [c, k]).filter(([c]) => only.test(c.name)), answers = [];
    await Promise.all(Array.from({ length: availableParallelism() }, async () => { for (let next; (next = waiting.shift());) answers.push(await both(...next)); }));
    const all = join(folder, "All.lean"), texts = answers.filter(a => a.lean);
    writeFileSync(all, `import Spec.Loop\nimport Spec.Pointers\n${texts.map(a => a.lean).join("\n")}`);
    const said = await lean([all]).catch(error => error), values = new Map([...said.stdout.matchAll(/^case (\d+): (.*)$/gm)].map(([, k, text]) => [Number(k), text]));
    let same = 0, wrong = 0;
    for (const a of answers.toSorted((x, y) => x.k - y.k)) {
        const value = values.get(a.k), equal = value === a.c;
        if (a.lean && equal) same++;
        // Lean can also refuse the text.
        if (a.lean ? a.stops || (a.same || value !== undefined) && !equal && (a.same || a.accepted) : a.same) {
            wrong++;
            console.log(`${a.name}: ${a.stopped ? `lean.mjs stops: ${a.stopped}` : `C gives ${a.c}, and Lean ${value ?? "refuses the text"}`}`);
        } else if (process.env.ALL) console.log(`${a.name}: ${a.stopped ?? (equal ? "same" : value ? "CBMC refuses it" : "Lean refuses it")}`);
    }
    if (process.env.ALL && said.code) console.log(said.stdout.split("\n").filter(l => /error/.test(l)).join("\n").replaceAll(folder, ""));
    console.log(`${answers.length} functions: ${same} are the same in Lean, ${answers.filter(a => a.stopped).length} stop, ${wrong} are wrong`);
    process.exitCode = wrong || !answers.length ? 1 : 0;
} finally {
    rmSync(folder, { recursive: true });
}
