// What lean.mjs makes of C code: each effect is there, or it stops. node --test runs this. It needs goto-cc and cbmc.
import assert from "node:assert/strict";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";
import { translated } from "./lean.mjs";

/** The body of the function step() in Lean */
function step(body, front = "") {
    const folder = mkdtempSync(join(tmpdir(), "kotsubu-")), source = join(folder, "step.c");
    try {
        writeFileSync(source, `#include <stdint.h>
${front}static struct { int a, b, at, where; uint32_t u; } said;
void step(int n) { ${body} }
`);
        const [, text] = translated({ source, target: "", space: "Test", what: "step.c", functions: /^step$/ });
        return text.match(/^def step .*:=\n([^]*?)\n\nend Test/m)[1].trim();
    } finally {
        rmSync(folder, { recursive: true });
    }
}

const same = (body, next) => assert.equal(step(body), `let s := { s with ${next} }\n  s`);

test("sums and differences change the state", () => {
    same("said.a += n;", "said.a := (s.said.a + n)");
    same("said.a -= n;", "said.a := (s.said.a - n)");
    same("said.a++;", "said.a := (s.said.a + 1)");
    same("said.a--;", "said.a := (s.said.a - 1)");
    same("--said.a;", "said.a := (s.said.a - 1)");
});

test("unsigned numbers wrap around", () => {
    same("said.u += 3;", "said.u := ((s.said.u + 3) % 2 ^ 32)");
    same("said.u++;", "said.u := ((s.said.u + 1) % 2 ^ 32)");
    same("said.u--;", "said.u := ((s.said.u + (2 ^ 32 - 1)) % 2 ^ 32)");
    same("said.u -= 3;", "said.u := ((s.said.u + (2 ^ 32 - 3)) % 2 ^ 32)");
});

test("names can be keywords of Lean", () => same("said.at = said.where;", "said.«at» := s.said.«where»"));

test("nothing vanishes without a word", () => {
    for (const body of ["said.a *= 2;", "said.u /= 2;", "said.u %= 2;", "said.u ^= 2;", "said.u &= 2;", "said.u <<= 1;", "said.u >>= 1;", "(void) (said.a += 1);", "(void) said.a++;",
        "said.a = said.b++;", "said.a = 1 + (said.b = 2);", "n ? said.a++ : said.b++;", "n && said.a++;", "said.a = 1, said.b = 2;", "__CPROVER_assert(said.a++ == 0, \"\");",
        "while (said.a < n) said.a++;", "n += 1; said.a = n;"])
        assert.throws(() => step(body), /unknown|an effect in the middle|nothing to assign|expression/, body);
});

test("no macro has two meanings", () => assert.throws(() => step("said.a = NOW;", "#define NOW 1\n#define NOW 2\n"), /"NOW" redefined/));
