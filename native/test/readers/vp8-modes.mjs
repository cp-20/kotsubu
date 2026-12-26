// Compare the compiled VP8 tables, headers, modes and decoder states with the programs in Lean.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { frame, join as keyFrame, randomFrame, rareFrame, writePartitions } from "./writers/vp8.mjs";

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

function frames() {
    const program = join(folder, "modes.cjs"), files = [];
    execFileSync("emcc", ["-std=gnu11", "-O2", "-Wall", "-Wextra", "-Werror", "-Wno-unused-function", "-msimd128",
        "-mrelaxed-simd", "-Inative", "-Inative/test", "native/test/readers/vp8-mode-run.c", "-sNODERAWFS=1",
        "-sEXIT_RUNTIME=1", "-sALLOW_MEMORY_GROWTH=1", "-o", program], { stdio: "inherit" });
    function add(data, w, h, kept, choice) {
        const head = Buffer.alloc(8), name = join(folder, "frame-" + files.length);
        [w, h, kept, choice].forEach((v, i) => head.writeUInt16LE(v, 2 * i));
        writeFileSync(name, Buffer.concat([head, data]));
        files.push(name);
    }

    // The last color decision ends at bit 65 of 64. No following decision needs it.
    const last = Buffer.from([16, 1, 0, 157, 1, 42, 1, 0, 1, 0, 0, 0, 80, 0, 0, 36, 71, 236, 0]);
    add(last, 1, 1, 0, 0);
    add(last, 2, 1, 1, 0);
    add(last.subarray(0, 18), 1, 1, 1, 0);
    add(last.subarray(0, 9), 1, 1, 1, 0);
    for (const n of [2999, 3000]) add(Buffer.concat([last, Buffer.alloc(n - 1)]), 1, 1, 65535, 0);
    // Even a used slot can be empty in a damaged file. Opening needs the last one to
    // have a byte. The definition checks the others when starting their coders.
    const split = frame(1, 1, { partitions: 1, macroblocks: [{ mode: "dc", color: "dc", levels: Array(25).fill([]) }] });
    add(keyFrame(split, writePartitions(split)[0], [Buffer.alloc(0), Buffer.of(0)]), 1, 1, 0, 0);
    for (let i = 0; i < 64; i++) {
        const f = i % 3 ? randomFrame() : rareFrame();
        f.partitions = i % 4;
        const [first, parts] = writePartitions(f), keep = [0, 1, 15, 16, 17, 63, f.h, 65535][i % 8];
        add(keyFrame(f, first, parts), f.w, f.h, keep, i * 509);
        // The very same predictions with enough bytes for all the fast paths.
        const padded = Buffer.concat([first, Buffer.alloc(i ? 256 : 2048)]);
        parts[0] = Buffer.concat([parts[0], Buffer.alloc(i === 1 ? 65536 : 3000)]);
        add(keyFrame(f, padded, parts), f.w, f.h, keep, i * 509 + 1);
    }

    const options = { encoding: "utf8", maxBuffer: 1 << 24 };
    const words = execFileSync("node", [program, "--decisions"], options).trimEnd().split("\n");
    const checks = execFileSync("lake", ["env", "lean", "--run", "ShowVp8Modes.lean", "--decisions"], { ...options, cwd }).trimEnd().split("\n");
    assert.equal(words.length, 33);
    let count = 0;
    for (const [i, row] of words.entries()) {
        // Keep the decimal strings. A 64-bit word needn't fit in a JavaScript number.
        assert.equal(row, checks[i], "decisions on " + i + " bytes");
        const values = row.split(" ");
        assert.equal(values.at(-4), "1");
        count += values.length / 5;
    }
    console.log(count + " decisions agree up to and including the first request past the end.");
    const ours = execFileSync("node", [program, ...files], options).trimEnd().split("\n");
    const defined = execFileSync("lake", ["env", "lean", "--run", "ShowVp8Modes.lean", ...files], { ...options, cwd }).trimEnd().split("\n");
    assert.equal(ours.length, files.length);
    assert.equal(defined.length, files.length);
    let blocks = 0;
    for (const [i, row] of defined.entries()) {
        const expected = row.split(" ").map(Number);
        assert.deepEqual(ours[i].split(" ").map(Number), expected, "frame " + i);
        if (i >= 1 && i <= 3) assert.equal(row, "422");
        else {
            assert.equal(expected[0], 0);
            blocks += expected[3] * expected[4];
        }
    }
    assert.equal(defined[0].split(" ").at(-3), "65");
    const empty = defined[6].split(" ").map(Number);
    assert.equal(empty[13], 1);
    assert.equal(empty[18], 1);
    assert.equal(empty[21], 0);
    console.log(files.length + " key frame inputs and " + blocks + " macroblocks agree, including the states after every row.");
}

try {
    execFileSync("lake", ["build", "Spec.Vp8ModeDecisions:olean"], { cwd, stdio: "inherit" });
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
    frames();
} finally {
    rmSync(folder, { recursive: true });
}
