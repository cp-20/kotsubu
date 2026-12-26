// Compare the compiled VP8 tables with those of the programs for the header and modes.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

const cwd = new URL("../../proofs/", import.meta.url), folder = mkdtempSync(join(tmpdir(), "kotsubu-"));
const names = ["dc_steps", "ac_steps", "token_probs", "update_probs", "mode_probs"];
function tables(text) {
    const rows = text.trimEnd().split("\n");
    assert.equal(rows.length, names.length);
    return rows.map(row => row.split(" ").map(Number));
}

function compiled(include) {
    const program = join(folder, "tables.cjs");
    execFileSync("emcc", ["-O2", "-Wall", "-Wextra", "-Werror", "-I" + include, "native/test/readers/vp8-modes.c",
        "-sENVIRONMENT=node", "-sEXIT_RUNTIME=1", "-o", program], { stdio: "inherit" });
    return tables(execFileSync("node", [program], { encoding: "utf8" }));
}

try {
    execFileSync("lake", ["build", "Spec.Vp8HeaderPlaces:olean"], { cwd, stdio: "inherit" });
    const defined = tables(execFileSync("lake", ["env", "lean", "--run", "ShowVp8Modes.lean"], { cwd, encoding: "utf8" }));
    const compare = actual => names.forEach((name, i) => assert.deepEqual(actual[i], defined[i], "vp8_" + name));
    compare(compiled("native"));

    // A copy in a comment used to be enough to let a wrong table through.
    const source = readFileSync("native/vp8/tables.h", "utf8");
    const dc = source.match(/static const uint8_t vp8_dc_steps\[128\] = [^;]*;/)[0];
    mkdirSync(join(folder, "vp8"));
    writeFileSync(join(folder, "vp8/tables.h"), source.replace(dc, "/* " + dc + " */\n" + dc.replace("4, 5,", "5, 5,")));
    const wrong = compiled(folder);
    assert.throws(() => compare(wrong), /vp8_dc_steps/);
    console.log(`All ${defined.flat().length} bytes of the five tables agree. A wrong value beside a correct comment is detected.`);
} finally {
    rmSync(folder, { recursive: true });
}
