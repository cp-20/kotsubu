// What lean.mjs makes of C code: each effect is there, or it stops. node --test runs this. It needs goto-cc and cbmc.
import assert from "node:assert/strict";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";
import { translated } from "./lean.mjs";
import { leanRefusal } from "./planted/reasons.mjs";

test("a limit or an axiom report is not a refusal of a changed definition", () => {
    const at = "error: Spec/JpegTableMarkers.lean:197:30: ", guard = at + "Docstring on `#guard_msgs` does not match generated message:";
    const refused = text => leanRefusal("Spec.JpegTableMarkers", text);
    assert.equal(refused(at + "maximum recursion depth has been reached\n" + guard), undefined);
    assert.equal(refused(at + "(deterministic) timeout at `whnf`, maximum number of heartbeats (200000) has been reached"), undefined);
    assert.equal(refused(at + "out of memory"), undefined);
    assert.equal(refused(guard), undefined);
    assert.equal(refused("error: Spec/JpegTablesFollowed.lean:15:8: unsolved goals"), undefined);
    assert.equal(refused(at + "unsolved goals\n" + guard), at + "unsolved goals");
});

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
function whole(code, given = []) {
    const folder = mkdtempSync(join(tmpdir(), "kotsubu-")), source = join(folder, "whole.c");
    try {
        writeFileSync(source, `#include <stdint.h>\n${code}\n`);
        return translated({ source, whole: true, given, target: "", space: "Test", what: "whole.c", functions: /^whole$/ })[1];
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
    // Nobody knows what a variable without a value has.
    assert.match(whole("int whole(int n) { int x; for (; n > 0; n--) x = n; return x; }"), /let s := \{ s with x := unknown "whole\.x" \}[^]*\{ s with result := s\.x \}/);
});

test("a break and a return in a loop end it, and nothing comes behind a return", () => {
    const text = whole("int whole(int *to, int n) { int i; for (i = 0; i < n; i++) { if (to[i] == 1) break; if (to[i]) return 5; to[i] = 2; } to[0] = 3; return i; }");
    assert.match(text, /def more1 .*:=\n {2}\(\(!s\.returned\) && \(!s\.broken1\) && \(decide \(s\.i < s\.n\)\)\)\n/);
    assert.match(text, /then\n {4}\{ s with broken1 := true \}\n {2}else\n {4}if .* then\n {6}\{ s with result := 5, returned := true \}\n {4}else\n {6}let s := \{ s with to := .*\n {6}let s := \{ s with i := \(s\.i \+ 1\) \}\n {6}s\n/);
    assert.match(text, /let s := \{ s with returned := false \}\n {2}let s := \{ s with i := unknown "whole\.i" \}\n {2}let s := \{ s with i := 0 \}\n {2}let s := \{ s with broken1 := false \}\n {2}let s := loop fuel more1 \(step1 fuel\) s\n {2}if s\.returned then\n {4}s\n {2}else\n {4}let s := \{ s with to/);
});

const bits = "typedef struct { uint8_t *out; uint64_t bits; unsigned used; } Bits;\nstatic inline void put(Bits *b, uint64_t x, unsigned n) { b->bits |= x << b->used; b->used += n; }\n" +
    "static inline void spill(Bits *b) { __builtin_memcpy(b->out, &b->bits, 8); b->out += b->used / 8; b->used &= 7; }\n".replace("__builtin_", "");
test("two pointers into the same array see the same memory", () => {
    const text = whole(`#include <string.h>\n${bits}typedef struct { uint8_t head[16]; } Plan;\nvoid whole(Plan *p, int n) { uint8_t head[16] = { 0 }; Bits b = { head, 0, 0 }; const Bits first = b; put(&b, 3, 5); spill(&b); b = first; for (; n > 0; n--) spill(&b); memcpy(p->head, head, 16); }`);
    // The place comes back, and what was written stays.
    const parts = ["memory := s.memory.clear 1", "out := (⟨1, 0, false⟩ : Pointer), bits := 0", "first := s.b", "b := (put s.b 3 5)", "let after := spill s.memory s.b", "memory := after.1", "b := after.2", "b := s.first", "head := (fun «array index» => s.memory 1"];
    let at = text.indexOf("def run"); for (const part of parts) { const next = text.indexOf(part, at); assert(next >= at, part); at = next; }
    assert.match(text, /def spill \(memory : Memory\) \(b : Bits\) : Memory × Bits :=\n {2}let memory := b\.out\.store memory 8 b\.bits\n/);
});

test("a place in front of a pointer is a number that can be negative", () => {
    const text = whole("static inline int left(const uint32_t *p, int far) { return p[-1] + p[-far]; }\nint whole(const uint32_t *all, int n) { int sum = 0; const uint32_t *const row = all + 8; for (int i = 0; i < n; i++) sum += left(row + i, 8); return sum; }");
    assert.match(text, /def left \(p : View\).*\n.*\(p\.get \(-1\)\).*\(p\.get \(-far\)\)/);
    assert.match(text, /\(left \(s\.row\.move s\.i\) 8\)/);
});

test("a function that is given can change what it gets, and the second one of two only runs after the first", () => {
    const text = whole("typedef struct Piece { struct Piece *next; } Piece;\ntypedef struct { Piece *first; uint32_t size; } Output;\nint add(Output *o, const void *data, uint32_t n);\nint whole(Output *o, const uint8_t *data) { if (!add(o, data, 1) || !add(o, data, 2)) return 0; return add(o, data, 3) && o->size == 6; }", ["add"]);
    assert.match(text, /structure Output where\n {2}size : Nat\n {2}behind : Nat\n/);
    assert.match(text, /add : \(calls : Nat\) → Memory → \(Output\) → \(Nat → Nat\) → \(Nat\) → AddGave/);
    assert.match(text, /others\.add s\.calls s\.memory s\.o s\.data 1, calls := s\.calls \+ 1 \}\n {2}let s := \{ s with memory := s\.add\.memory \}\n {2}let s := \{ s with o := s\.add\.o \}\n {2}if \(!\(s\.add\.result != 0\)\) then\n {4}\{ s with result := 0 \}\n {2}else\n {4}let s := \{ s with add := others\.add s\.calls s\.memory s\.o s\.data 2, calls := s\.calls \+ 1 \}/);
    // What it changes behind a pointer in a structure comes back, and another function goes on with the number of the next call.
    const more = whole("typedef struct { uint8_t *at; int n; } Out;\nvoid fill(Out *o, int v);\nstatic void twice(Out *o) { fill(o, 7); fill(o, 7); }\nint whole(int n) { uint8_t buffer[8] = { 0 }; Out o = { buffer, 0 }; twice(&o); fill(&o, n); return o.at[0]; }", ["fill"]);
    assert.match(more, /structure FillGave where\n {2}o : Out\n {2}memory : Memory\n/);
    assert.match(more, /o := s\.o, memory := s\.memory, calls := s\.calls \} \}\n {2}let s := \{ s with memory := s\.twice\.memory \}\n {2}let s := \{ s with calls := s\.twice\.calls \}/);
});

test("nothing vanishes from a whole function, either", () => {
    for (const code of [
        "void whole(int *to, int n) { for (int i = 0; i < n; i++) { if (to[i]) continue; to[i] = 1; } }",
        "void whole(int *to, int n) { while (n--) to[n] = 1; }",
        "void whole(int *to, int n) { to[to[n]++] = to[n]; to[to[0]++ + to[1]] = 1; }", "void whole(int *to, int i) { for (int i = 0; i < 2; i++) to[i] = 1; }",
        "void whole(int *to, int n) { int three[3] = { 1, 2, 3 }; to[0] = three[n]; }", "void whole(int *to, int n) { do to[n] = 1; while (n > 5); }",
        "static int all; void whole(int n) { all = n; }", "void whole(int *to, int n) { n && to[0]++; }",
        // Values from before and after a change, two effects at once, and pointers that nothing here describes
        "static int next(int *x) { return x[0]++; } void whole(int *x, int *to) { to[0] = next(x) + x[0]; }", "static int next(int *x) { return x[0]++; } void whole(int *x, int *to) { to[0] = next(x) + next(x); }",
        "void whole(int *x, int n) { int *at = x + n; at[0] = 1; }", "#include <string.h>\nvoid whole(int *x) { int y[4] = { 0 }; memcpy(x, y, 8); }", "#include <string.h>\nvoid whole(int *x) { int y[4]; memset(y, 1, 16); x[0] = y[1]; }",
        "void whole(int *x, int n) { goto end; end: x[0] = n; }", "void set(int *x); void whole(int *x) { set(x); }",
    ]) assert.throws(() => whole(code), Error, code);
});
