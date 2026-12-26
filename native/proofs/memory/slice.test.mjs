// What a proof depends on, and what not. node --test runs this.
import assert from "node:assert/strict";
import { test } from "node:test";
import { Source, plain } from "./slice.mjs";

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

test("lines with # that change everything behind them aren't allowed", () => {
    assert.throws(() => new Source(`${file}#pragma pack(1)\nstruct last { int a; };\n`), /a.c:\d+ has a line with #/);
});
