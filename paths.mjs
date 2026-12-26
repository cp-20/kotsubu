// paths.mjs DIRECTORY TITLE: the ways of a proof, with what decides each of them. DIRECTORY is the one with the compiled functions (KERNELS).
const root = process.cwd(), { PROOFS } = await import(`${root}/native/test/formulas.mjs`), { moduleOf, useDirectory } = await import(`${root}/native/test/prove.mjs`);
const { run } = await import(`${root}/native/test/symbolic.mjs`), { simplify } = await import(`${root}/native/test/z3.mjs`);
const [directory, title] = process.argv.slice(2), proof = PROOFS.find(p => p.title === title);
useDirectory(directory);
console.log(Object.keys(proof).join(", "));
const module = moduleOf(proof.subject);
function* execute(prepare) {
    let way = 0;
    for (const machine of run(module, proof.name, prepare)) {
        console.log(`-- way ${++way}: ${machine.path.length} decisions`);
        for (const x of machine.path) console.log(`   ${String(simplify(x)).replace(/\s+/g, " ").slice(0, 700)}`);
        yield machine;
    }
}
for (const _ of proof.f(execute, ...proof.values)); // The formulas prepare the next run.
