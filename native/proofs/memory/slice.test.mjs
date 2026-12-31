// What a proof depends on, and what not. node --test runs this.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import { cpSync, existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";
import { properties } from "./properties.mjs";
import { Source, apart, places, plain, separated, withoutResults } from "./slice.mjs";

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

test("each function with code knows its place", () => {
    const { functions } = new Source(file);
    assert.deepEqual(functions.get("third"), { line: 14, file: "a.c" });
    assert.ok(!functions.has("callback"));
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

test("functions of other files only count if they have a promise, and unknown functions keep their declaration", () => {
    const source = new Source(`# 1 "b.h"
int __CPROVER_uninterpreted_f(int a);
static int g(int a) __CPROVER_requires(__CPROVER_uninterpreted_f(a)) { return a; }
static int h(int a) { return a; }
# 1 "a.c"
int k(void) { return g(1) + h(2); }
`), { functions, promised } = source.used(name => name === "a.c");
    assert.deepEqual([...functions].sort(), [["g", "b.h"], ["k", "a.c"]]);
    assert.deepEqual(promised, ["g"]);
    assert.ok(source.slice("k();", new Set(["g"])).includes("int __CPROVER_uninterpreted_f(int a);"));
});

/** What the parser says about promises with these conditions */
const promising = (...gives) => `# 7 "x.c"\nint f(int n)${gives.map(g => ` __CPROVER_ensures(${g.replaceAll("returned", "__CPROVER_return_value")})`).join("")};\n`;

test("both sides of a promise about the returned value have to be possible", () => {
    const ends = (...gives) => new Source(promising(...gives)).ends("f");
    assert.deepEqual(ends("returned == 0 || n > 0"), ["!(returned == 0)"]);
    assert.deepEqual(ends("returned ? n > 0 : n < 0"), ["returned", "!(returned)"]);
    assert.deepEqual(ends("((returned) || n > 0)", "n == 4", "returned || n > 0 || n < 0"), ["!(( returned ))", "!(returned)"]);
    assert.deepEqual(ends("returned >= 0 && (returned < 9 || n > 0) && (returned.x != 3 || n)"), ["!(returned < 9)", "!(returned . x != 3)"]);
    // The whole condition stands in front of the "?".
    assert.deepEqual(ends("returned == 1 || returned == 2 ? n > 0 : 1"), ["returned == 1 || returned == 2", "!(returned == 1 || returned == 2)"]);
    assert.deepEqual(ends("returned ? __CPROVER_is_fresh(p, n) : p == 0"), ["returned", "!(returned)"]);
    assert.deepEqual(ends("returned == ((void *) 0) || *returned", "(&returned)->x == n || n"), ["!(returned == ( ( void * ) 0 ))", "!(( & returned ) -> x == n)"]);
    // These aren't about the returned value, or they don't tell cases apart, or the caller can't calculate them.
    assert.deepEqual(ends("returned == n", "n == 0 || returned", "(returned || n) == 1", "returned == __CPROVER_old(state) || n", "returned && *p || n", "returned == p->x || n", "returned == p[1] || n"), []);
});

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

test("a caller can do without a result", () => {
    assert.equal(withoutResults("int f(void) __CPROVER_requires(hidden) __CPROVER_ensures(a) __CPROVER_ensures(b && hidden);", "hidden"), "int f(void) __CPROVER_requires(hidden) __CPROVER_ensures(a) ;");
});

test("what a function writes doesn't include its conditions and sizes", () => {
    const text = '# 1 "x.c"\nstruct s { int a, b; };\nvoid f(struct s *p, int *q, int n, int m) __CPROVER_assigns(p->a, *q; m: __CPROVER_object_upto(q + 1, n * f(2, 3)), __CPROVER_object_whole(p)) { }\n';
    assert.deepEqual([...new Source(text).writes("f")].sort(), ["p", "p.a", "q"]);
});

test("a member with the same name in another structure doesn't count if the parameter has a type with a name", () => {
    const writes = parameter => [...new Source(`# 1 "x.c"\ntypedef struct { int *list; } A;\ntypedef struct { int list[4]; } B;\nvoid f(${parameter}) __CPROVER_assigns(__CPROVER_object_whole(p->list)) { }\n`).writes("f")].sort();
    assert.deepEqual(writes("int n, A *p"), ["p.list"]);
    assert.deepEqual(writes("A *restrict p, int n"), ["p.list"]);
    assert.ok(writes("B *const p").includes("p"));
    // Nobody knows which one this is.
    assert.ok(writes("struct c *p").includes("p"));
});

test("a function that writes several members of a structure writes those between the first and the last one, too", () => {
    const writes = target => {
        const text = `# 1 "x.c"\nstruct t { int in[2], out; };\nstruct s { int a; struct t b; int *c, d[4]; char e; };\nstruct u { int g; union { int h; struct { int i, j; }; }; };\nvoid f(struct s *p, int *q, int n) __CPROVER_assigns(${target}) { }\n`;
        return [...new Source(text).writes("f")].filter(name => /^[pq](\.[a-j]|$)/.test(name)).sort().join(" ");
    };
    // FIELDS(p, a, c) in lines.h, and similar forms
    const from = m => `__builtin_offsetof(__typeof__(*(p)), ${m})`, fields = (a, b) => `__CPROVER_object_upto(&(p)->${a}, ${from(b)} + sizeof((p)->${b}) - ${from(a)})`;
    assert.equal(writes(fields("a", "c")), "p.a p.b p.c");
    assert.equal(writes(fields("b", "b")), "p.b");
    assert.equal(writes(fields("a", "b.in")), "p.a p.b");
    assert.equal(writes(fields("b", "b.in")), "p.b");
    assert.equal(writes(`__CPROVER_object_upto(&p->b, ${from("d")} - ${from("b")})`), "p.b p.c");
    assert.equal(writes(`__CPROVER_object_upto(&p->c, sizeof(struct s) - ${from("c")})`), "p.c p.d p.e");
    assert.equal(writes("__CPROVER_object_upto(&(p->c), sizeof(p->c))"), "p.c");
    assert.equal(writes("__CPROVER_object_upto(&(p->c), ((uint32_t) sizeof(p->c)))"), "p.c");
    assert.equal(writes("__CPROVER_object_upto(&(p->c), 2 * sizeof(p->c))"), "p");
    // Nobody knows how far this goes.
    assert.equal(writes("__CPROVER_object_upto(&p->b, n)"), "p");
    // An array in a structure is a part of it, but a pointer leads to something else.
    assert.equal(writes("__CPROVER_object_whole(p->d)"), "p");
    assert.equal(writes("__CPROVER_object_whole(p->b.in)"), "p");
    assert.equal(writes("__CPROVER_object_from(&p->b)"), "p");
    assert.equal(writes("__CPROVER_object_whole(p->c)"), "p.c");
    // It can be longer than the array.
    assert.equal(writes("__CPROVER_object_upto(p->d, n)"), "p");
    assert.equal(writes("__CPROVER_object_upto(p->d + 1, n)"), "p p.d");
    assert.equal(writes("__CPROVER_object_upto(&p->d[1], n)"), "p p.d");
    assert.equal(writes("__CPROVER_object_whole(&p->d[1])"), "p p.d");
    assert.equal(writes("__CPROVER_object_upto(p->d, sizeof(p->d))"), "p.d");
    assert.equal(writes("__CPROVER_object_upto(p->c, n), __CPROVER_object_upto(p->c + 1, n)"), "p.c");
    assert.equal(writes("p->d[1]"), "p.d");
    assert.equal(writes("p->d[q[n]], p->c[p->a]"), "p.c p.d");
    assert.equal(writes("__CPROVER_object_upto(&p->c[p->a], n)"), "p.c");
    // The members of a union are in the same place.
    assert.equal(writes("p->h"), "p.h p.i p.j");
    assert.equal(writes("p->j"), "p.h p.i p.j");
    assert.equal(writes("p->g"), "p.g");
    assert.equal(writes("__CPROVER_object_whole(q), __CPROVER_object_upto(q, n)"), "q");
});

test("a flag in a structure stands for every condition behind that flag", () => {
    const source = new Source(`# 1 "x.c"
void f(Item *p, Item *other) {
    fact_about((p)->ready, p->n > 0);
    fact_about(p->ready, (p)->bytes[p->n] == 0);
    fact_about(other->ready, other->n > 0);
}
`);
    assert.deepEqual(source.facts(), new Map([
        ["p.ready", new Set(["p.n", "p.bytes"])],
        ["other.ready", new Set(["other.n"])],
    ]));
});

test("an indexed flag names one array, and every condition still counts", () => {
    const source = new Source(`# 1 "x.c"
void check(Scan *s, int i) {
    fact_about(ready[(s->part[i].slot) & 3], dc[s->part[i].slot] == first);
    fact_about(ready[0], ac[0] == other);
    fact_about((s)->valid[order[i]], size[i] > 0);
}
`);
    assert.deepEqual(source.facts(), new Map([
        ["ready", new Set(["dc", "s.part", "i", "first", "ac", "other"])],
        ["s.valid", new Set(["size", "i"])],
    ]));
    assert.throws(() => new Source(`# 1 "x.c"
void check(int i) { fact_about(ready[i] && other[i], 1); }
`).facts(), /Expected one flag/);
});

test("an array element's row is separate from its code, and a scan's position from its bits", () => {
    const source = new Source(`# 1 "x.c"
struct Scan { struct { int dc, row; } part[2]; union { int offset, last; } data[2]; };
void move(Scan *s) __CPROVER_assigns((s)->part[0].row, s->part[1].row, s->data[1].offset) { }
void clear(Scan *s) __CPROVER_assigns(s->part[1]) { }
void write(Reader *r) __CPROVER_assigns(r->scan->pos) { }
void start(Reader *r, Scan *s) {
    fact_about(ready, ((s)->part[i]).dc == ((r)->scan)->bits);
    fact_about(ready, s->part[next[i]].dc == value);
}
`);
    assert.deepEqual(source.facts("start", [], true).get("ready"), new Set(["s.part.dc", "i", "r.scan.bits", "next", "value"]));
    assert.deepEqual(source.facts("start").get("ready"), new Set(["s.part", "i", "r.scan", "next", "value"]));
    assert.deepEqual(source.writes("move", true), new Set(["s.part.row", "s.data"]));
    assert.deepEqual(source.writes("clear", true), new Set(["s.part"]));
    assert.deepEqual(source.writes("write", true), new Set(["r.scan.pos"]));
    for (const arg of ["g(s->part[i]).dc", "(other ? x : s->part[i]).dc", "(s->part[i] + 1)->dc"])
        assert.ok(places(arg, undefined, true).has("s.part"), arg);
});

test("an array of pointers and the allocations they point to are different objects", () => {
    const writes = (target, nested = true) => new Source(`# 1 "x.c"
typedef struct { int *row[3], *matrix[3][5], inlineRow[3]; } Image;
void put(Image *p) __CPROVER_assigns(__CPROVER_object_whole(${target})) { }
`).writes("put", nested);
    assert.deepEqual(writes("(p)->row[i]"), new Set(["p.row"]));
    assert.ok(writes("(p)->row[i]", false).has("p"));
    for (const target of ["(p)->row", "&p->row[0]", "(unsigned char *)&p->row[i]", "(&p->row[i])", "p->inlineRow[i]", "p->matrix[i]"])
        assert.ok(writes(target).has("p"), target);
});

test("the same name in another proof can belong to another structure", () => {
    const source = new Source(`# 1 "x.c"
extern _Bool checked, private_flag;
extern int total;
void unused(Canvas *b) __CPROVER_requires(fact_about(checked, b->segments[0] == total))
    __CPROVER_requires(fact_about(private_flag, b->width == 1));
void step(Item *p) __CPROVER_requires(fact_about(checked, p->count > 0));
void read(Bits *b, Item *p) __CPROVER_requires(fact_about(checked, p->data[0] != 0)) {
    b->position++;
    step(p);
}
`);
    const facts = source.facts("read", ["step"]);
    assert.deepEqual(facts.get("checked"), new Set(["total", "p.count", "p.data"]));
    assert.ok(facts.has("private_flag"));
    assert.ok(source.facts("unused", []).get("checked").has("b.segments"));
});

test("only the bare address passed under the same name can hide a private member", () => {
    const seen = code => new Source(`# 1 "x.c"
void pass(Item *p) __CPROVER_requires(p->ready) { }
void other(Item *q) { }
void f(Item *p) __CPROVER_requires(__CPROVER_is_fresh(p, sizeof(Item))) { ${code} }
`).seen("f", ["pass", "other"], new Map([["p.ready", new Set(["p.n"])]]));
    assert.ok(!seen("pass(p);").has("p"));
    assert.ok(seen("pass(p);").has("p.ready"));
    assert.ok(seen("pass(p); use(p->data);").has("p.data"));
    for (const code of ["use(p);", "copy = *p;", "other(p);", "pass(p + 1);", "q = p;"]) assert.ok(seen(code).has("p"), code);
});

test("a new local structure can begin without the closed fact that later calls need", () => {
    const changed = (code, fact = "ready") => new Source(`# 1 "x.c"\ntypedef struct { int n; } Item;\n_Bool ready, other;\nvoid f(Item *p) { ${code} }\n`).changed("f", () => false, fact);
    const start = "Item d = { .n = 1 }; ready = 0;";
    assert.deepEqual([...changed(start)], []);
    assert.ok(changed(start + " ready = 1;").has("ready"));
    assert.ok(changed(start + " _Bool *q = &ready; *q = 1;").has("ready"));
    assert.ok(changed(start, "other").has("d"));
    assert.ok(changed("Item d = { .n = 1 }; ready = 1;").has("d"));
    assert.ok(changed("Item d = { .n = 1 }; see(&d); ready = 0;").has("d"));
    assert.ok(changed(start + " d = *p;").has("d"));
    assert.ok(changed(start + " d.n++;").has("d.n"));
    assert.ok(changed(start + " Item *q = &d; q->n++;").has("d.n"));
    assert.ok(changed("Item d = { .n = p->n++ }; ready = 0;").has("p.n"));
    assert.ok(changed("Item d = { .n = see(&d) }; ready = 0;").has("d"));
});

test("a new table can forget a closed fact only at the assignment that invalidates it", () => {
    const forget = name => "__CPROVER_havoc_object(&" + name + ");", drop = forget("valid"), both = forget("full") + drop;
    const changed = (code, parameters = "int *data", call = "set(data);") => new Source(`# 1 "x.c"
static _Bool valid, full;
static int *table;
static struct { int width; } state;
void set(${parameters}) { ${code} }
void read(int *data) { ${call} }
`).changed("read", () => false, "valid");
    assert.deepEqual([...changed("table = data;" + both)].filter(x => x !== "full"), []);
    assert.ok(!changed("state.width = 2;" + both).has("state.width"));
    for (const code of [
        "table = data;", "table = data;" + forget("full"), "table = data; valid = 1;",
        "table = data; use();" + drop, "table = data;" + drop + "table = 0;",
        "table = data, use();" + drop, "table = data; use(&valid);" + drop,
        "table = data; __CPROVER_havoc_object(&full); full = 0;" + drop,
        "table = data; _Bool valid;" + drop, "table = data;" + drop + "valid = 0;",
        "if (data) table = data;" + drop, "for (; table = data;" + drop.slice(0, -1) + ") {}",
        "table[0] = 1;" + drop, "table = data;" + drop + "table[0] = 1;",
        "int **p = &table; *p = data;" + drop,
    ]) assert.ok(changed(code).has("table"), code);
    assert.ok(changed("table = data;" + drop, "int *data, _Bool valid", "set(data, 0);").has("table"));
    assert.ok(changed("table = data;" + drop, "int *data", "set(data); table = 0;").has("table"));
    assert.ok(changed(drop).has("valid"));
});

test("making a local pointer to a closed array does not write to the array", () => {
    const changed = code => new Source(`# 1 "x.c"
typedef struct Item { int n; struct Item *items; } Item;
_Bool ready;
void f(Item *p) { Item *const items = p->items; ${code} }
`).changed("f", () => false, "ready");
    assert.deepEqual([...changed("")], []);
    for (const write of ["items[2].n = 0;", "*items = *p;", "Item *q = items; q->n++;", "use(items);"]) {
        assert.ok(changed(write).has("p.items"), write);
    }
    assert.ok(changed("p->items = 0;").has("p.items"));
    assert.ok(changed("p = items;").has("p"));
});

test("a function changes what it assigns itself, also through local pointers and by functions without a promise", () => {
    const changed = code => [...new Source(`# 1 "x.c"\nstruct s { int a, b[4]; struct s *c; };\ntypedef struct s pair;\nint x, y[4];\nvoid g(int *);\nvoid h(int *);\nint k(const struct s *p, int n) { n++; return p->a + n; }\nvoid l(int n, struct s *to) { to->a = n; x = 1; }\nvoid m(struct s *q) { l(1, q); }\nvoid f(struct s *p, struct s *q, int i) { ${code} }\n`).changed("f", name => name === "g")].filter(n => !["i", "n", "t", "r", "own"].includes(n)).sort().join(" ");
    assert.equal(changed("x = y[i]; if (x == 1 || x <= 2 || x != 3) return;"), "x");
    assert.equal(changed("p->a = 1; q->b[p->a]++; --p->c->a; p->b[1] <<= 2;"), "p.a p.b p.c q.b");
    assert.equal(changed("struct s *t = q->c; t->a = 1;"), "q.c t.a");
    assert.equal(changed("int *n = &p->a; *n = 1; int *t = p->b; const int *r = &q->a;"), "p.a");
    assert.equal(changed("g(&p->a); h(&q->a); h(y);"), "q.a y");
    // k() only reads. l() writes to its second argument and to x, and m() does that, too.
    assert.equal(changed("k(p, y[0]);"), "");
    assert.equal(changed("l(q->a, p);"), "p.a x");
    assert.equal(changed("m(p->c);"), "p.c x");
    assert.equal(changed("memcpy(p->b, q->b, 16); __builtin_expect(i, 0);"), "p.b");
    assert.equal(changed("p->run(q); q = 0;"), "q");
    assert.equal(changed("struct s own = *p, *const t = &own; t->c->a = 1;"), "own.c p.c t.c");
    assert.equal(changed("struct s *t = p; t->a = 1; struct s *r = t; r->c = 0;"), "p.a p.c r.c t.a t.c");
    assert.equal(changed("struct s own = { .c = q->c }, *const t = &own; t->a = 1;"), "own.a t.a");
    assert.equal(changed("struct s own = { .c = q->c }, *const t = &own; t->c->a = 1;"), "own.c q.c t.c");
    assert.equal(changed("struct s *t = p->c, *r = &t[i]; r->a = 1;"), "p.c r.a t.a");
    assert.equal(changed("int *const n = y, *const r = &n[i]; *r = 1;"), "y");
    assert.equal(changed("int *n = &p->c->a; n[1] = 0;"), "p.c");
    assert.equal(changed("struct s *t; t = q; { struct s *r = t + 1; ++r->a; }"), "q.a r.a t.a");
    assert.equal(changed("for (int *n = y, *r = q->b; i; i--) *r = 0; else *n = 1;"), "q.b y");
    assert.equal(changed("const int n = 1, *t = y; if (i) *p->b = 1;"), "p.b");
    // This changes a number, and not what it was made of.
    assert.equal(changed("p->a = x; p->a += y[0];"), "p.a");
    assert.equal(changed("*p = (struct s) { .a = q->a, .c = q };"), "p");
    assert.equal(changed("(*p).a = 2; (p + i)->c = 0; ++*y;"), "p y");
    // The name of a type is no place.
    assert.equal(changed("((pair *) y)->a = 1; pair *t = (pair *) q->c; t->a = 1;"), "q.c t.a y");
});

test("a fact is about what its pointers lead to", () => {
    const declared = '# 1 "x.c"\nint a[4], b, c, d; _Bool __CPROVER_uninterpreted_x(const int *, int, int *p); _Bool __CPROVER_uninterpreted_y(int);\n';
    const source = text => new Source(`${declared}void f(void) __CPROVER_requires(${text}) { }\n`), about = text => [...source(text).unknown("f", source("1"))].sort();
    assert.deepEqual(about("__CPROVER_uninterpreted_x(a + c, b, &d) && __CPROVER_uninterpreted_y(b)"), ["a", "c", "d"]);
    assert.deepEqual(about("__CPROVER_uninterpreted_x(&a[b], b, 0)"), ["a"]);
    // Nobody knows which argument is which.
    assert.deepEqual(about("__CPROVER_uninterpreted_x(a, b)"), ["a", "b"]);
});

test("splitting what a loop writes keeps the place of the assertion that follows", () => {
    const source = new Source(`# 22 "rows.h"
void join(int active)
# 35 "spans.h"
{
    int i, n;
    for (;;) __CPROVER_assigns(active: i,
                                 n) {
        __CPROVER_assert(i < n, "the next span is still here");
    }
}
`);
    const text = source.slice("join(1)");
    assert.match(text, /# 38 "spans\.h"\n *\{\n *__CPROVER_assert/);
    assert.doesNotMatch(text, /# \d+ ""/);
});

test("everything that a loop writes gets a condition of its own", () => {
    assert.equal(apart('# 7 "x.c"\nfor (;;) __CPROVER_assigns(i, j; x ? y : z:\n# 7 "x.c"\n a[f(1, 2)],\n b; x: c; d) i++;').replace(/ +/g, ""),
        '#7"x.c"\nfor(;;)__CPROVER_assigns(i;j;x?y:z:a[f(1,2)];x?y:z:b;x:c;d)\n#8"x.c"\ni++;');
    const same = "for (;;) __CPROVER_assigns(i, j) __CPROVER_loop_invariant(i ? j : 0) i++;";
    assert.equal(apart(same), same);
    // The list of a function is long enough.
    const text = 'int a, b, c;\nvoid f(void) __CPROVER_assigns(c: a, b)\n{ for (;;) __CPROVER_assigns(c: a, b) a = b = 0; }\n';
    assert.deepEqual([...plain(new Source(`# 1 "x.c"\n${text}`).slice("f")).matchAll(/assigns ?\((.*?)\)/g)].map(m => m[1].replace(/ /g, "")), ["c:a,b", "c:a;c:b"]);
});

test("lines with # that change everything behind them aren't allowed", () => {
    assert.throws(() => new Source(`${file}#pragma pack(1)\nstruct last { int a; };\n`), /a.c:\d+ has a line with #/);
});

test("a function changes a variable if it writes to it or takes its address", () => {
    const changed = code => [...new Source(`# 1 "p.h"
static struct { int n; struct { int x; } inner; } said;
static int table[4];
extern const int anything_any; extern int any;
static int step(void) { said.n = 1; return 0; }
# 1 "a.c"
static int other;
int f(int said_too) __CPROVER_assigns(said.n) { ${code} }`).changes("f", new Set(["said", "table"]))].join(" ");
    for (const code of ["said.n = 1;", "said.inner.x += 2;", "said.n <<= 1;", "said.n++;", "--said.n;", "int *p = &said.n;", "g((char *)&said);", "g(1, &(said.n));"]) assert.equal(changed(code), "said", code);
    for (const code of ["table[said.n] = 1;", "g(table);", "int *p = table + 1;", "table[other]++;"]) assert.equal(changed(code), "table", code);
    for (const code of ["return said.n == 1;", "return other & said.n;", "return other && said.n;", "if (said.n <= 2 && said.inner.x < 3 || said.n >= 4) return 1;", "step();", "other = table[said.n];", "q.said = 1; r->said = 2;",
        "while (other) __CPROVER_assigns(said.n) __CPROVER_loop_invariant(said.n = 1) { other--; }"]) assert.equal(changed(code), "", code);
});

test("places are variables and their members, without types and sizes", () => {
    for (const [text, found] of [["said.n + (p)->x + *q", "said.n p.x q"], ["__CPROVER_object_upto((uint8_t *)(uint32_t)(*place), sizeof(said))", "__CPROVER_object_upto place"], ["(size_t)said", "said"]]) assert.equal([...places(text)].join(" "), found);
});

test("the variables of a header, without numbers from anything() and functions", () => {
    const source = new Source(`# 1 "p.h"\nextern int any; extern const int anything_any;\nstatic struct s { int n; } said;\nstatic unsigned table[4], more;\nstatic int step(void) { return 0; }\ntypedef int number;\n# 1 "a.c"\nstatic int other;\n`);
    assert.deepEqual([...source.variables(f => f.endsWith(".h"))].filter(n => n !== "s"), ["said", "table", "more"]);
});

test("a split property list keeps every check and distinguishes conditions at the same place", () => {
    const ids = ["harness.assertion.1", "f.postcondition.1", "f.postcondition.2"];
    const header = i => "Property " + ids[i] + ":\n";
    const place = "  file a.c line 23 function f\n  assertion due to a conversion\n";
    for (const size of [13, 70000]) {
        const conditions = ids.map((_, i) => "  " + "x".repeat(size) + " ≤ " + i);
        const input = Buffer.from(ids.map((_, i) => header(i) + place + conditions[i]).join("\n"));
        for (const names of [true, false]) {
            const expected = ids.map((_, i) => header(i) + (names ? "" :
                place + createHash("sha256").update(conditions[i]).digest("hex") + "\n")).join("");
            for (const stride of size < 20 ? [1, 2, 7, 9, 10, 23, 61, 101] : [4096, 65536, input.length]) {
                const pieces = [], listing = properties(x => pieces.push(x), names);
                for (let i = 0; i < input.length; i += stride) listing.add(input.subarray(i, i + stride));
                listing.finish();
                assert.equal(Buffer.concat(pieces).toString(), expected);
            }
        }
    }
});

const cbmc = { skip: spawnSync("cbmc", ["--version"]).error && "this needs CBMC" };
/** A tree with only these files in native/. The result runs its prover for one function, after a change of the prover itself, with these options. */
function tree(t, files) {
    const root = mkdtempSync(join(tmpdir(), "proofs-")), native = join(root, "native"), here = join(native, "proofs/memory"), file = join(here, "prove.mjs"), original = readFileSync(join(import.meta.dirname, "prove.mjs"), "utf8");
    t.after(() => rmSync(root, { recursive: true }));
    for (const folder of ["svg", "vp8", "complete"]) mkdirSync(join(native, folder), { recursive: true });
    cpSync(import.meta.dirname, here, { recursive: true });
    cpSync(join(import.meta.dirname, "../../contracts.h"), join(native, "contracts.h"));
    writeFileSync(join(here, "slow.txt"), "");
    writeFileSync(join(here, "faults.c"), `#include "contracts.h"
int good_one(int n) PROMISE(needs(n == 0) writes() gives(returned == 1)) { return n + 1; }
int bad_one(int n) PROMISE(needs(n == 0) writes() gives(returned == 0)) { return n + 1; }
`);
    for (const [name, text] of Object.entries(files)) writeFileSync(join(native, name), `#include "contracts.h"\n${text}`);
    return Object.assign((name, from = "", to = "", ...options) => {
        assert.ok(original.includes(from));
        writeFileSync(file, original.replace(from, to));
        return spawnSync(process.execPath, [file, name, ...options], { env: { ...process.env, BUILD_DIR: join(root, "build") }, encoding: "utf8" });
    }, { root });
}

test("a result of an earlier run doesn't count for a prover with stricter options", cbmc, t => {
    // is_one() calls a function that nobody has declared, but CBMC has code for that.
    const prove = tree(t, { "digits.c": `int is_one(int c) PROMISE(needs(c == '1') writes() gives(returned != 0))
{
	return isdigit(c);
}
` }), easy = () => prove("is_one", '"-Wall", "-Werror", ');
    assert.match(easy().stdout, /^proven is_one .* checks \(\d+ s\)$/m);
    assert.match(easy().stdout, /^proven is_one .* \(as before\)$/m);
    const { status, stdout } = prove("is_one");
    assert.equal(status, 1);
    assert.match(stdout, /^FAILED is_one .*\n +native\/digits\.c:4:1: error: function 'isdigit' is not declared$/m);
});

test("a caller checks the words of a promise itself if the proof of that is about other ones", cbmc, t => {
    // same() is proven in first.c. Only second.c sees a sum in its promise that can be too large.
    const header = `static inline int same(int n) PROMISE(needs(1) writes() gives(returned == n && LIMIT(n))) { return n; }\n`, caller = name => `int ${name}(int n) PROMISE(needs(1) writes()) { return same(n); }\n`;
    const prove = tree(t, { "same.h": header, "first.c": `#define LIMIT(n) 1\n#include "same.h"\n${caller("first")}`, "second.c": `#define LIMIT(n) (n + 1 > n || n == 2147483647)\n#include "same.h"\n${caller("second")}` });
    assert.match(prove("same").stdout, /^proven same \(same\.h\)/m);
    // If first.c saw the same words, its proof would find that. But now it doesn't, and these are only the words of second.c.
    const { status, stdout } = prove("second");
    assert.equal(status, 1);
    assert.match(stdout, /^FAILED second .*\n.*arithmetic overflow on signed \+ in n_wrapper \+ 1/m);
});

test("a caller checks what the proof of a function with \"choose\" only looks at for one entry", cbmc, t => {
    const prove = tree(t, { "entry.c": `anything(any_entry);
#define RIGHT whichever(any_entry, 9, 1u << 40 * any_entry == 1u << 40 * any_entry)

/* Proof: choose */
static int entry(int at) PROMISE(needs(at == 0 && choose(any_entry, at) && RIGHT) writes() gives(returned == at)) { return at; }

int first(int n) PROMISE(needs(1) writes()) { return n + entry(0) - n; }
` });
    assert.match(prove("entry").stdout, /^proven entry \(entry\.c\)/m);
    const { status, stdout } = prove("first");
    assert.equal(status, 1);
    assert.match(stdout, /^FAILED first .*\n.*shift distance too large in 1u << 40 \* any_entry/m);
});

test("only a proof with \"values\" shows what a promise says to others with this option", cbmc, t => {
    const files = option => ({ "two.c": `#ifdef VALUES
#define tells(...) gives(__VA_ARGS__)
#else
#define tells(...)
#endif

/* It isn't 2.${option} */
static int one(int n) PROMISE(needs(1) writes() tells(returned == 2)) { return n - n + 1; }

/* Proof: values */
int two(int n) PROMISE(needs(1) writes() gives(returned == 2)) { return one(n); }
` });
    const { status, stdout } = tree(t, files(""))("two");
    assert.equal(status, 1);
    assert.match(stdout, /^FAILED two .*\n +Only proofs with "values" see all that is promised by one\./m);
    assert.match(tree(t, files(" Proof: values"))("one").stdout, /^FAILED one /m);
});

const next = option => ({ "next.c": `/* Proof: ${option} */
int next(int *n, int i) PROMISE(needs(object(n, 8) && i == 1 && n[1] == 0) writes(n[1]) gives(returned == 1)) { return ++*(n + i); }
` });

test("the parts of a proof share its checks, even if there are more parts than checks", cbmc, t => {
    const checks = (option, parts) => {
        const { status, stdout } = tree(t, next(option))("next");
        assert.equal(status, 0, stdout);
        assert.match(stdout, new RegExp(`^${parts} of ${parts} functions keep their promises`, "m"));
        return [...stdout.matchAll(/^proven next .*: (\d+) checks /gm)].reduce((sum, [, n]) => sum + Number(n), 0);
    };
    const all = checks("no-tables", 1);
    assert.ok(all > 9);
    assert.deepEqual([checks("parts 4", 4), checks("z3", 1), checks("z3; parts 2", 2), checks("z3; parts 9", 9)], [all, all, all, all]);
});

test("smaller batches still prove every check and refuse a wrong answer", cbmc, t => {
    const checks = option => {
        const { status, stdout } = tree(t, next(option))("next");
        assert.equal(status, 0, stdout);
        return [...stdout.matchAll(/^proven next .*: (\d+) checks /gm)].reduce((sum, [, n]) => sum + Number(n), 0);
    };
    const all = checks("no-tables");
    assert.ok(all > 9);
    for (const option of ["no-tables; batch 3", "parts 4; batch 2", "z3; batch 2"]) assert.equal(checks(option), all);
    const wrong = next("parts 2; batch 1");
    wrong["next.c"] = wrong["next.c"].replace("returned == 1", "returned == 2");
    const prove = tree(t, wrong);
    for (const args of [[], ["--expect", "gives"]]) {
        const { status, stdout } = prove("next", "", "", ...args);
        assert.equal(status, 1, stdout);
        assert.match(stdout, /this gives\(\) isn't true at the end/);
    }
});

test("batch sizes are positive integers and the end of the function must remain reachable", cbmc, t => {
    for (const n of ["", "0", "-2", "2.5", "1 2"]) {
        const { status, stderr } = tree(t, next("batch " + n))("next");
        assert.equal(status, 1, stderr);
        assert.match(stderr, /batch needs one positive integer/);
    }
    const blocked = next("batch 1");
    blocked["next.c"] = blocked["next.c"].replace("i == 1", "i == 1 && i == 2");
    const { status, stdout } = tree(t, blocked)("next");
    assert.equal(status, 1, stdout);
    assert.match(stdout, /Nothing gets to the end/);
});

test("batch keeps reachability together and bounds the other questions", cbmc, t => {
    const prove = tree(t, next("no-tables; batch 2"));
    const path = process.env.PATH, real = spawnSync("sh", ["-c", "command -v cbmc"], { encoding: "utf8" }).stdout.trim(), log = join(prove.root, "questions");
    writeFileSync(join(prove.root, "cbmc"), `#!/bin/sh
n=0; own=0
for x; do case "$x" in harness.*) own=1 ;; --property) n=$((n + 1)) ;; esac; done
if [ "$n" -gt 0 ]; then echo "$own $n" >> "${log}"; fi
exec "${real}" "$@"
`, { mode: 0o755 });
    process.env.PATH = `${prove.root}:${path}`;
    t.after(() => { process.env.PATH = path; });
    const { status, stdout } = prove("next");
    assert.equal(status, 0, stdout);
    const calls = readFileSync(log, "utf8").trim().split("\n");
    assert.equal(calls.filter(s => s.startsWith("1 ")).length, 1);
    const ordinary = calls.filter(s => s.startsWith("0 "));
    assert.ok(ordinary.length >= 4 && ordinary.every(s => /^0 [12]$/.test(s)), calls.join(", "));
});

// Report a memory limit to the driver without exhausting the machine. All
// questions below the limit still go to the real CBMC.
function limitedBatches(t, files, limit) {
    const prove = tree(t, files), path = process.env.PATH;
    const real = spawnSync("sh", ["-c", "command -v cbmc"], { encoding: "utf8" }).stdout.trim();
    writeFileSync(join(prove.root, "cbmc"), `#!/bin/sh
n=0; next=0
for x; do case "$x" in --property) n=$((n + 1)) ;; next.*) next=1 ;; esac; done
if [ "$next" = 1 ] && [ "$n" -gt ${limit} ]; then
    echo "out of memory" >&2
    exit 6
fi
exec "${real}" "$@"
`, { mode: 0o755 });
    process.env.PATH = `${prove.root}:${path}`;
    t.after(() => { process.env.PATH = path; });
    return prove;
}

test("a large batch is divided without skipping a check", cbmc, t => {
    const files = next("no-tables; batch 500");
    const all = tree(t, files)("next");
    assert.equal(all.status, 0, all.stdout);
    const prove = limitedBatches(t, files, 2);
    const { status, stdout } = prove("next");
    assert.equal(status, 0, stdout);
    const count = text => text.match(/^proven next .*: (\d+) checks /m)[1];
    assert.equal(count(stdout), count(all.stdout));
});

test("a false promise in a large batch still fails in a search for a particular mistake", cbmc, t => {
    const files = next("no-tables; batch 500");
    files["next.c"] = files["next.c"].replace("gives(returned == 1)", "gives(returned == 1) gives(n[1] == 2)");
    const prove = limitedBatches(t, files, 1);
    for (const args of [[], ["--expect", "gives"]]) {
        const { status, stdout } = prove("next", "", "", ...args);
        assert.equal(status, 1, stdout);
        assert.match(stdout, /this gives\(\) isn't true at the end/);
    }
});

test("a single check that needs more memory has no proof", cbmc, t => {
    const prove = limitedBatches(t, next("no-tables; batch 2"), 0);
    const { status, stdout } = prove("next");
    assert.equal(status, 1, stdout);
    assert.match(stdout, /needs more than .* GB/);
});

test("z3 gets a question again if it doesn't answer", cbmc, t => {
    const prove = tree(t, next("z3")), path = process.env.PATH, real = spawnSync("sh", ["-c", "command -v z3"], { encoding: "utf8" }).stdout.trim(), first = join(prove.root, "first");
    // The first question to this z3 never has an answer.
    writeFileSync(join(prove.root, "z3"), `#!/bin/sh\n[ "$1" = --version ] || ! mkdir "${first}" 2> /dev/null || exec sleep 600\nexec "${real}" "$@"\n`, { mode: 0o755 });
    process.env.PATH = `${prove.root}:${path}`;
    t.after(() => { process.env.PATH = path; });
    const { status, stdout } = prove("next", "", "", "--limit", "60", "--patience", "1");
    assert.equal(status, 0, stdout);
    assert.ok(existsSync(first));
});

test("z3 gets the halves of a question if it doesn't answer", cbmc, t => {
    const prove = tree(t, next("z3")), path = process.env.PATH, real = spawnSync("sh", ["-c", "command -v cbmc"], { encoding: "utf8" }).stdout.trim(), log = join(prove.root, "asked");
    // This CBMC never has an answer for more than one check, except for those in harness().
    writeFileSync(join(prove.root, "cbmc"), `#!/bin/sh
n=0; for x; do case $x in harness.*) n=-99 ;; --property) n=$((n + 1)) ;; esac; done
case "$*" in *--z3*) echo $n >> "${log}"; [ $n -lt 2 ] || { echo "Running SMT2 QF"; exec sleep 600; } ;; esac
exec "${real}" "$@"
`, { mode: 0o755 });
    process.env.PATH = `${prove.root}:${path}`;
    t.after(() => { process.env.PATH = path; });
    const { status, stdout } = prove("next", "", "", "--patience", "0.2");
    assert.equal(status, 0, stdout);
    const asked = readFileSync(log, "utf8").trim().split("\n").map(Number);
    assert.ok(Math.max(...asked) > 3 && asked.includes(1), asked.join(" "));
});

test("a proof that takes more than half of its time doesn't go unnoticed, also if it's an earlier result", cbmc, t => {
    const prove = tree(t, next("no-tables")), slow = /^These took more than half of the 1800 s that a proof has: next \(\S+\) \(\d+ s\)$/m;
    assert.doesNotMatch(prove("next", "", "", "--again").stdout, slow);
    for (const time of ["\\d+ s", "as before"]) {
        const { status, stdout } = prove("next", "0.5 * Number(options.limit)", "0", ...time === "as before" ? [] : ["--again"]);
        assert.equal(status, 0, stdout);
        assert.match(stdout, new RegExp(`^proven next .*\\(${time}\\)$`, "m"));
        assert.match(stdout, slow);
    }
});

test("a result of an earlier run doesn't count if a part has other checks now", cbmc, t => {
    const prove = tree(t, next("z3; parts 2")), known = ({ status, stdout }) => {
        assert.equal(status, 0, stdout);
        return stdout.match(/ \(as before\)$/gm)?.length ?? 0;
    };
    assert.deepEqual([known(prove("next")), known(prove("next")), known(prove("next", "=== part - 1", "=== parts - part"))], [0, 2, 0]);
});

test("no macro has two meanings, also not together with an option", cbmc, t => {
    const file = (text, option = "") => `${text}${option && `/* Proof: ${option} */\n`}int least(int n) PROMISE(needs(n >= LEAST) writes() gives(returned >= 2)) { return n; }\n`;
    const twice = "#define LEAST 1\n#define LEAST 2\n", undone = "#define LEAST 1\n#undef LEAST\n#define LEAST 2\n", clash = "#define LEAST 2\n#define VALUES 7\n";
    const refused = (text, option) => {
        const { status, stdout, stderr } = tree(t, { "least.c": file(text, option) })("least");
        assert.notEqual(status, 0, stdout);
        assert.match(stdout + stderr, /"(LEAST|VALUES)" redefined/);
    };
    refused(twice);
    refused(clash, "values");
    for (const text of [undone, clash]) {
        const { status, stdout, stderr } = tree(t, { "least.c": file(text) })("least");
        assert.equal(status, 0, stdout + stderr);
    }
});

test("macros with two meanings are all found before any proof", cbmc, t => {
    const file = (name, option, macros) => `${macros}/* Proof: ${option} */\nint ${name}(int n) PROMISE(needs(n >= 2) writes() gives(returned >= 2)) { return n; }\n`;
    const twice = "#define LEAST 1\n#define LEAST 2\n", missing = files => { const { status, stdout, stderr } = tree(t, files)("--missing"); return status ? stdout + stderr : ""; };
    const plainly = missing({ "one.c": file("one", "values", twice), "two.c": file("two", "values", twice.replaceAll("LEAST", "MOST")) });
    assert.match(plainly, /one\.c:3: error: "LEAST" redefined[^]*two\.c:3: error: "MOST" redefined/);
    const options = missing({ "one.c": file("one", "values", "#define VALUES 7\n"), "two.c": file("two", "cases WIDE:3", "#define WIDE 7\n"), "three.c": file("three", "separate", "#define VALUES 7\n") });
    assert.match(options, /one\.c:2: error: "VALUES" redefined[^]*\n    in one\.c -DVALUES[^]*two\.c:2: error: "WIDE" redefined[^]*\n    in two\.c -DWIDE=0, two\.c -DWIDE=1, two\.c -DWIDE=2/);
    assert.doesNotMatch(options, /three\.c/);
});

test("a promise without a proof doesn't go unnoticed if nobody calls the function", cbmc, t => {
    const file = kind => ({ "idle.c": `int busy(void) PROMISE(needs(1) writes()) { return 1; }\n${kind}int idle(int n) PROMISE(needs(1) writes() gives(returned == n)) { return n; }\n` });
    const [hidden, open] = [tree(t, file("static "))("busy"), tree(t, file(""))("busy")];
    assert.equal(hidden.status, 1);
    assert.match(hidden.stdout + hidden.stderr, /^idle\.c: nobody calls idle, so nothing proves the promise\./m);
    assert.equal(open.status, 0, open.stdout);
});

test("a function without a promise is a part of other proofs, or on the list", cbmc, t => {
    const code = `static int least(int n) { return n < 3 ? n : 3; }\nstatic int inner(int n) { return least(n); }
int outer(int n) PROMISE(needs(1) writes() gives(returned <= 3)) { return inner(n); }\nint alone(int n) { return n; }\n`;
    const missing = (files, ...names) => { const { status, stdout, stderr } = tree(t, files)("--missing", "", "", ...names); return { status, text: stdout + stderr }; };
    const all = missing({ "parts.c": code });
    assert.equal(all.status, 1);
    assert.match(all.text, /now without a proof: parts\.c: alone$/m);
    assert.doesNotMatch(all.text, /without a proof: parts\.c: (least|inner|outer)/);
    assert.deepEqual(missing({ "parts.c": code }, "least", "outer"), { status: 0, text: "least (parts.c) is a part of the proofs of outer\nouter (parts.c) has its own promise\n" });
    assert.match(missing({ "parts.c": code }, "alone").text, /^alone \(parts\.c\) has no proof$/m);
    const hidden = missing({ "parts.c": `#ifdef CBMC\n#define fast(n) (n)\n#else\nstatic int fast(int n) { return n; }\n#endif\nint slow(int n) PROMISE(needs(1) writes()) { return fast(n); }\n` });
    assert.equal(hidden.status, 1);
    assert.match(hidden.text, /now without a proof: only compiled: fast \(parts\.c\)$/m);
});

test("a planted mistake doesn't have to be refused again", cbmc, t => {
    const results = mkdtempSync(join(tmpdir(), "results-"));
    t.after(() => rmSync(results, { recursive: true }));
    const wrong = tree(t, { "next.c": "int next(int n) PROMISE(needs(n == 0) writes() gives(returned == 1)) { return n + 2; }\n" });
    const reasons = (time, ...options) => {
        const { status, stdout } = wrong("next", "", "", ...options), [, before, lines] = stdout.match(/^FAILED next \(next\.c\) \((as before|\d+ s)\)\n((?: {4}.*\n)+)/m) ?? [];
        assert.equal(status, 1);
        assert.match(before, time, stdout);
        return lines;
    };
    const first = reasons(/ s$/, "--results", results);
    assert.match(first, /--trace /);
    assert.equal(reasons(/^as before$/, "--results", results), first);
    // Everybody else gets the message with the right lines.
    reasons(/ s$/);
});

test("old times don't count after a proof is divided into other parts", cbmc, t => {
    const prove = tree(t, { "next.c": "/* Proof: cases FOR_X; parts 2 */\nint next(int n) PROMISE(needs(n == 0) writes() gives(returned == 1)) { return n + 1; }\n" });
    const file = join(prove.root, "native/proofs/memory/slow.txt"), right = "75 next (next.c) FOR_X=1 part 2 of 2\n";
    const update = () => prove("--missing", "", "", "--write");
    writeFileSync(file, right);
    assert.equal(update().status, 0);
    writeFileSync(file, right + "49 next (next.c) FOR_X=1 part 2 of 3\n43 past (next.c)\n");
    const { status, stderr } = prove("--missing");
    assert.equal(status, 1);
    assert.match(stderr, /slow\.txt.*next \(next\.c\) FOR_X=1 part 2 of 3.*past \(next\.c\)/s);
    assert.equal(update().status, 0);
    assert.equal(readFileSync(file, "utf8"), right);
    assert.equal(prove("--missing").status, 0);
});

test("computers with the same results only divide what is left", cbmc, t => {
    // By all of these times, the first one and the last one would be together, and so would the others.
    const names = ["one", "two", "three", "four"], files = { "next.c": names.map((name, i) => `int ${name}(int n) PROMISE(needs(n == 0) writes() gives(returned == ${i})) { return n + ${i}; }\n`).join(""),
        "proofs/memory/slow.txt": names.map((name, i) => `${100 - 10 * i} ${name} (next.c)\n`).join("") };
    const before = tree(t, files), build = join(before.root, "build/memory");
    for (const name of ["one", "four"]) assert.equal(before(name).status, 0);
    const parts = [1, 2].map(part => {
        const { status, stdout } = tree(t, files)("--file", "", "", "next.c", "--shard", `${part}/2`, "--also", build);
        assert.equal(status, 0, stdout);
        return [...stdout.matchAll(/^proven (\w+) .* \((as before|\d+ s)\)$/gm)].map(([, name, time]) => time === "as before" ? `${name} again` : name);
    });
    assert.deepEqual(parts.flat().sort(), ["four again", "one again", "three", "two"]);
    for (const part of parts) assert.equal(part.filter(name => !name.endsWith("again")).length, 1, part.join());
});

test("what other files have to know about a proof stands next to the promise", cbmc, t => {
    const next = option => tree(t, { "next.h": "int next(int n) PROMISE(needs(n == 0) writes() gives(returned == 1));\n", "next.c": `#include "next.h"\n\n/* Proof: ${option} */\nint next(int n) { return n + 1; }\n` })("next");
    assert.match(next("parts 2").stdout, /^2 of 2 functions keep their promises/m);
    for (const option of ["cases FOR_X", "trusted"]) assert.match(next(option).stderr, /^next: "(cases|trusted)" has to stand next to the promise in next\.h/);
});
