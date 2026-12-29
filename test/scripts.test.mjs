// Do the workflows run every script below native/? If nothing starts one, nobody notices when it stops working.
import assert from "node:assert/strict";
import { globSync, readFileSync } from "node:fs";
import { dirname, join, matchesGlob } from "node:path/posix";
import { test } from "node:test";

const root = process.env.SCRIPTS_OF ?? join(import.meta.dirname, "..");
const read = name => readFileSync(join(root, name), "utf8"), { scripts } = JSON.parse(read("package.json"));

/** What npm runs, behind each "npm run" */
const withNpm = text => text.replace(/\bnpm (?:run )?(?:-\w+ )*([\w:]+)/g, (all, name) => `${all} ${scripts[name] ?? ""}`);

/** The names of all scripts in a file, as it writes them. Comments don't count. */
function namesIn(file) {
    let text = read(file);
    if (file.endsWith(".mjs")) text = text.replace(/\/\*[^]*?\*\//g, "").replace(/(^|\s)\/\/.*$/gm, "$1");
    else {
        text = text.replace(/(^|\s)#.*$/gm, "$1").replaceAll("\"", "");
        // Paths often begin with a variable. If it has no plain text, it's the directory of the file.
        for (const [, name, value] of text.matchAll(/^\s*(\w+)=([\w./-]+)$/gm)) text = text.replaceAll(`$${name}/`, `${value}/`);
        text = text.replace(/\$\w+\//g, "");
        // One command of npm can run others.
        for (let i = 0; i < 3; i++) text = withNpm(text);
    }
    return text.match(/[\w.*{},/-]+\.(?:mjs|sh)\b/g) ?? [];
}

/** All of these scripts that these workflows start, directly or not, and what starts them */
function reached(all, workflows = ".github/**/*.yml") {
    const found = new Map(globSync(workflows, { cwd: root }).map(file => [file, null]));
    for (const [file] of found) for (const name of namesIn(file)) { // It grows meanwhile.
        // Names belong to the directory of the file, to the root, or to native/, where native/complete/env.sh goes.
        for (const folder of [dirname(file), ".", "native"]) {
            const pattern = join(folder, name);
            for (const other of all) if (!found.has(other) && matchesGlob(other, pattern)) found.set(other, file);
        }
    }
    return found;
}

test("the workflows run every script below native/", () => {
    // One more that no file names, to see that the search notices it. Its name in one piece would count here.
    const nobody = ["native/test/nobody", "mjs"].join("."), all = [...globSync("{native,scripts,test,bench}/**/*.{mjs,sh}", { cwd: root }), nobody], found = reached(all);
    assert.deepEqual(all.filter(file => file.startsWith("native/") && !found.has(file)).sort(), [nobody]);
});

test("no merge and no release waits for the proofs about memory", () => {
    const all = globSync("{native,scripts,test,bench}/**/*.{mjs,sh}", { cwd: root }), isProof = file => /^native\/proofs\/memory\/(?:prove|planted|lean)\.mjs$/.test(file), started = workflows => [...reached(all, workflows).keys()].filter(isProof);
    assert.equal(started(".github/workflows/proofs.yml").length, 3);
    assert.deepEqual(started(".github/{actions/**,workflows/{ci,build,release}}*.yml"), []);
});
