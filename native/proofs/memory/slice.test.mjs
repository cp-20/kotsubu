// What a proof depends on, and what not. node --test runs this.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { cpSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";
import { Source, plain, separated } from "./slice.mjs";

const file = `# 1 "a.h" 1
typedef unsigned int uint;
struct point { int x, y; };
typedef struct { struct point from; uint size; } Line, *Lines;
enum { LEFT, RIGHT = LEFT + 3 };
enum side { UP, DOWN };
# 1 "a.c" 2
static const int table[2] = { [RIGHT - 3] = 1, 2 };
static int state;
static int other = 5;
extern int (*callback)(struct point *p);
int first(int n) __CPROVER_requires(n > LEFT) __CPROVER_assigns(state) ;
static int second(const Line *l) __CPROVER_requires(l->size < 9) { return l->from.x; }
static int unused(void) { return other; }
int first(int n)
{
	#pragma clang loop unroll(full)
	for (int i = 0; i < n; i++) __CPROVER_loop_invariant(i >= 0) { state += table[i & 1]; }
	return state;
}
int third(Lines l, enum side s) { return first(3) + second(l) + (s == DOWN); }
int fourth(int a[static 4]) { switch (a[0]) { case LEFT ... RIGHT: return 1; } return 0; }
`;
const promises = new Set(["first", "second"]), code = "void harness(void) { Lines l; third(l, 0); }";
/** What the proof of third() depends on, after a change of the file */
function depends(from = "", to = "") {
    assert.ok(file.includes(from));
    return plain(new Source(file.replace(from, to)).slice(code, promises));
}

test("a proof has everything that its function needs, and nothing else", () => {
    const text = depends();
    for (const part of ["typedef unsigned int uint ;", "struct point {", "Line , * Lines ;", "enum side { UP , DOWN } ;", "return first ( 3 ) + second ( l )", "enum { LEFT ,"]) assert.ok(text.includes(part), part);
    // Only the promises of the other functions are there.
    assert.ok(text.includes("__CPROVER_requires ( l -> size < 9 ) ;"));
    for (const part of ["return l", "table", "unused", "other = 5", "callback", "unroll"]) assert.ok(!text.includes(part), part);
});

test("names behind three dots aren't members", () => {
    const other = new Source("enum { TOP = 4 };\nint f(int a) { switch (a) { case 1 ... TOP: return 1; } return 0; }");
    assert.ok(plain(other.slice("f(1);")).includes("TOP = 4"));
});

test("comments, the layout and other code don't matter", () => {
    for (const [from, to] of [["int third(Lines l, enum side s) {", "int\nthird(Lines l,\n\t\tenum side s)\n{"], ["# 1 \"a.c\" 2", "\n\n# 70 \"b.c\""], ["return other", "return other + 1"],
        ["return l->from.x", "return l->from.y"], ["state += table", "state -= table"], ["{ [RIGHT - 3] = 1, 2 }", "{ 3, 4 }"]]) assert.equal(depends(from, to), depends(), to);
});

test("the code, promises, types and constants matter", () => {
    for (const [from, to] of [["first(3)", "first(4)"], ["n > LEFT", "n >= LEFT"], ["__CPROVER_assigns(state)", "__CPROVER_assigns(state, other)"], ["l->size < 9", "l->size < 8"], ["int x, y;", "int x, y, z;"],
        ["unsigned int uint", "unsigned short uint"], ["{ UP, DOWN }", "{ DOWN, UP }"], ["{ LEFT, ", "{ LEFT = 1, "], ["static int state", "static unsigned state"]]) assert.notEqual(depends(from, to), depends(), to);
});

test("signs keep their meaning", () => {
    assert.notEqual(plain("a - --b"), plain("a-- - b"));
    assert.notEqual(plain("a > = b"), plain("a >= b"));
    assert.equal(plain("f(a,b)[1];"), plain("f( a, b ) [ 1 ] ;"));
    assert.notEqual(plain("\"a  b\""), plain("\"a b\""));
});

test("a long file takes a time that fits its length", () => {
    const start = performance.now();
    plain("a += 1;\n".repeat(100_000));
    assert.ok(performance.now() - start < 5000);
});

test("only the code without promises is there for the list of calls", () => {
    const source = new Source(file), { functions, promised } = source.used(name => name === "a.c"), all = plain(source.code([...functions.keys()]));
    assert.deepEqual([...functions.keys()].sort(), ["first", "fourth", "second", "third"]);
    assert.deepEqual([...new Set(promised)].sort(), ["first", "second"]);
    assert.ok(!all.includes("__CPROVER_") && all.includes("state += table"));
    const outline = plain(source.outline(["first", "second"]));
    assert.ok(outline.includes("__CPROVER_assigns ( state )") && !outline.includes("table") && !outline.includes("9"));
    assert.equal(source.promise("first", "__CPROVER_requires"), " __CPROVER_requires ( n > LEFT )");
});

/** What the parser says about promises with these conditions */
const promising = (...gives) => `# 7 "x.c"\nint f(int n)${gives.map(g => ` __CPROVER_ensures(${g})`).join("")};\n`;

test("each condition of a promise gets a clause of its own", () => {
    const list = text => [...separated(promising(text)).matchAll(/ensures\((.*)\)$/gm)].map(m => m[1].replace(/\s+/g, ""));
    for (const [from, ...to] of [["a", "a"], ["a && b && c", "a", "b", "c"], ["a && (b && (c || d && e)) && f", "a", "b", "c||(d)", "c||(e)", "f"], ["!(w) || (x && y)", "!(w)||(x)", "!(w)||(y)"],
        ["a || b || (c && d)", "a||(b||(c))", "a||(b||(d))"], ["(a && b) || c", "(a&&b)||(c)"], ["(a && b) == 1 && c", "(a&&b)==1", "c"], ["f(a && b, c ? d : e) && g", "f(a&&b,c?d:e)", "g"],
        ["p ? q && r : s ? t : u && v", "!(p)||(q)", "!(p)||(r)", "p||(!(s)||(t))", "p||(s||(u))", "p||(s||(v))"], ["p ? q ? r : s : t", "!(p)||(!(q)||(r))", "!(p)||(q||(s))", "p||(t)"],
        ["p || q ? r : s && t", "!(p||q)||(r)", "p||q||(s)", "p||q||(t)"],
        ["__CPROVER_forall { int i; i < 4 ==> (p[i] && q) } && z", "__CPROVER_forall{inti;i<4==>(p[i]&&q)}", "z"], ["a & b && c", "a&b", "c"], ["a && b & c", "a", "b&c"],
        // Where a pointer goes stays in one piece.
        ["n ? __CPROVER_is_fresh(p, n) && n < 9 : __CPROVER_pointer_equals(p, 0)", "n?__CPROVER_is_fresh(p,n)&&n<9:__CPROVER_pointer_equals(p,0)"],
        ["__CPROVER_is_fresh(p, 4) && *p && p[1]", "__CPROVER_is_fresh(p,4)", "*p", "p[1]"], ["!n || (__CPROVER_is_fresh(p, n) && *p)", "!n||(__CPROVER_is_fresh(p,n))", "!n||(*p)"],
        ["__CPROVER_is_fresh(p, 4) || (a && b)", "__CPROVER_is_fresh(p,4)||(a&&b)"]]) assert.deepEqual(list(from), to, from);
    // Everything keeps its line, and the other clauses stay as they are.
    assert.equal(separated('# 7 "x.c"\nint f(int a) __CPROVER_requires(a &&\n b) __CPROVER_assigns(x && y: z)\n{ y; }').replace(/ +/g, " "),
        '# 7 "x.c"\nint f(int a) \n# 7 "x.c"\n__CPROVER_requires(a)\n# 8 "x.c"\n__CPROVER_requires(b)\n# 8 "x.c"\n __CPROVER_assigns(x && y: z)\n{ y; }');
});

test("lines with # that change everything behind them aren't allowed", () => {
    assert.throws(() => new Source(`${file}#pragma pack(1)\nstruct last { int a; };\n`), /a.c:\d+ has a line with #/);
});

test("a result of an earlier run doesn't count for a prover with stricter options", { skip: spawnSync("cbmc", ["--version"]).error && "this needs CBMC" }, t => {
    // A tree with one function of its own. It calls one that nobody has declared, but CBMC has code for that.
    const root = mkdtempSync(join(tmpdir(), "proofs-")), native = join(root, "native"), here = join(native, "proofs/memory"), file = join(here, "prove.mjs");
    t.after(() => rmSync(root, { recursive: true }));
    for (const folder of ["svg", "vp8", "complete"]) mkdirSync(join(native, folder), { recursive: true });
    cpSync(import.meta.dirname, here, { recursive: true });
    cpSync(join(import.meta.dirname, "../../contracts.h"), join(native, "contracts.h"));
    writeFileSync(join(here, "faults.c"), `#include "contracts.h"
int good_one(int n) PROMISE(needs(n == 0) writes() gives(returned == 1)) { return n + 1; }
int bad_one(int n) PROMISE(needs(n == 0) writes() gives(returned == 0)) { return n + 1; }
`);
    writeFileSync(join(native, "digits.c"), `#include "contracts.h"
int is_one(int c) PROMISE(needs(c == '1') writes() gives(returned != 0))
{
	return isdigit(c);
}
`);
    const strict = readFileSync(file, "utf8"), easy = strict.replace('"-Wall", "-Werror", ', "");
    assert.notEqual(easy, strict);
    const prove = prover => {
        writeFileSync(file, prover);
        return spawnSync(process.execPath, [file, "is_one"], { env: { ...process.env, BUILD_DIR: join(root, "build") }, encoding: "utf8" });
    };
    assert.match(prove(easy).stdout, /^proven is_one .* checks \(\d+ s\)$/m);
    assert.match(prove(easy).stdout, /^proven is_one .* \(as before\)$/m);
    const { status, stdout } = prove(strict);
    assert.equal(status, 1);
    assert.match(stdout, /^FAILED is_one .*\n +native\/digits\.c:4:1: error: function 'isdigit' is not declared$/m);
});
