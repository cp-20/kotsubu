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
/** The definitions in Lean for a whole function with loops, and those that it calls */
function whole(code) {
    const folder = mkdtempSync(join(tmpdir(), "kotsubu-")), source = join(folder, "whole.c");
    try {
        writeFileSync(source, `#include <stdint.h>\n${code}\n`);
        return translated({ source, whole: true, target: "", space: "Test", what: "whole.c", functions: /^whole$/ })[1];
    } finally {
        rmSync(folder, { recursive: true });
    }
}

test("a loop has a condition and a step", () => {
    const text = whole("void whole(uint8_t *to, int n) { for (int i = 0; i < n; i++) to[i] = 7; }");
    assert.match(text, /def more1 \(s : State\) : Bool :=\n {2}\(decide \(s\.i < s\.n\)\)\n/);
    assert.match(text, /def step1 .*:=\n {2}let s := \{ s with to := fun «array index» => if «array index» = s\.i\.toNat then 7 else s\.to «array index» \}\n {2}let s := \{ s with i := \(s\.i \+ 1\) \}\n {2}s\n/);
    assert.match(text, /def run .*:=\n {2}let s := \{ s with i := 0 \}\n {2}let s := loop fuel more1 \(step1 fuel\) s\n {2}s\n/);
});

test("x++ in an index gives the value from before", () => {
    const text = whole("void whole(uint16_t *to, uint16_t *at, int k) { to[at[k]++] = 5; }");
    const [before, next, set] = ["let before := (s.at s.k.toNat)", "at := fun «array index» => if «array index» = s.k.toNat then (((s.at s.k.toNat) + 1) % 2 ^ 16)", "to := fun «array index» => if «array index» = before then 5"]
        .map(part => text.replaceAll("«at»", "at").indexOf(part));
    assert(before > 0 && before < next && next < set, text);
});

test("a called function gets the arguments, and its changes come back", () => {
    const text = whole("static void set(int *x, int n) { x[0] = n; }\nvoid whole(int *to) { set(to, 3); }");
    assert.match(text, /let s := \{ s with set := Set\.run fuel \{ s\.set with x := s\.to, n := 3 \} \}\n {2}let s := \{ s with to := s\.set\.x \}/);
    // The only value that a variable without one has is any.
    assert.match(whole("int whole(int n) { int x; for (; n > 0; n--) x = n; return x; }"), /\{ s with result := s\.x \}/);
});

test("nothing vanishes from a whole function, either", () => {
    for (const code of [
        "void whole(int *to, int n) { for (int i = 0; i < n; i++) if (to[i]) break; }", "void whole(int *to, int n) { for (int i = 0; i < n; i++) { if (to[i]) continue; to[i] = 1; } }",
        "int whole(int *to, int n) { for (int i = 0; i < n; i++) if (to[i]) return 1; return 0; }", "void whole(int *to, int n) { while (n--) to[n] = 1; }",
        "void whole(int *to, int n) { to[to[n]++] = to[n]; to[to[0]++ + to[1]] = 1; }", "void whole(int *to, int i) { for (int i = 0; i < 2; i++) to[i] = 1; }",
        "void whole(int *to, int n) { int three[3] = { 1, 2, 3 }; to[0] = three[n]; }", "void whole(int *to, int n) { do to[n] = 1; while (n > 5); }",
        "static int all; void whole(int n) { all = n; }", "void whole(int *to, int n) { n && to[0]++; }",
    ]) assert.throws(() => whole(code), Error, code);
});
