// Small C functions for lean-compare.mjs: does lean.mjs keep what they mean? Each one is called with an array `to` of eight numbers, and can get
// another one (from) and a number n. `same`: Lean has to give the same as C. For all others, lean.mjs can also stop.
const structure = "typedef struct { int a, b; uint8_t t[4]; } S;";
const bits = `#include <string.h>
typedef struct { uint8_t *out; uint64_t bits; unsigned used; } Bits;
static inline void put(Bits *b, uint64_t x, unsigned n) { b->bits |= x << b->used; b->used += n; }
static inline void spill(Bits *b) { memcpy(b->out, &b->bits, 8); b->out += b->used / 8; b->bits >>= b->used & ~7u; b->used &= 7; }
`;
const other = [0, 50, 51, 52, 53, 54, 55, 56], ten = [10, 11, 12, 13, 14, 15, 16, 17];

export const cases = [
    { name: "a loop", same: true, n: 5, code: "int whole(int *to, int n) { for (int i = 0; i < n; i++) to[i] += i * 3 - 7; return n; }" },
    { name: "a loop without a pass", same: true, n: 1, code: "int whole(int *to, int n) { int k = 5; for (int i = 3; i < n; i++) k = i; while (n > 9) n--; to[0] = k; return k; }" },
    { name: "breaks in two loops", same: true, n: 8, code: "int whole(int *to, int n) { for (int i = 0; i < n; i++) { for (int j = 0; j < 8; j++) { if (j == i) break; to[j] += 10; } if (i == 3) break; to[i] -= 100; } return 0; }" },
    { name: "only the inner loop ends", same: true, n: 6, code: "int whole(int *to, int n) { for (int i = 0; i < n; i++) { int j = 0; while (j < 5) { j++; if (to[j] > 3) break; } to[i] = j; } return 0; }" },
    { name: "a return in two loops", same: true, n: 8, code: "int whole(int *to, int n) { for (int i = 0; i < n; i++) for (int j = 0; j < 8; j++) { if (to[j] == i * 3) return i * 10 + j; to[j]++; } return -1; }" },
    { name: "an array in a structure", same: true, n: 99, code: `${structure}\nint whole(int *to, int n) { S x; x.a = 1; x.b = 2; for (int i = 0; i < 4; i++) x.t[i] = i * n; const S y = x; x.t[1] = 0; to[0] = x.t[1]; to[1] = y.t[1]; return x.t[3]; }` },
    { name: "bits in an array", same: true, n: 0, code: `${bits}int whole(int *to, int n) { uint8_t head[32] = { 0 }; Bits b = { head, 0, 0 }; for (int i = 0; i < 5; i++) { put(&b, 0x155 + i, 11); spill(&b); } for (int i = 0; i < 8; i++) to[i] = head[i]; return b.out[0] + (int) (b.out - head) * 1000; }` },
    // Numbers
    ...["uint8_t", "uint16_t", "int8_t", "int16_t"].flatMap(type => ["+=", "-=", "|=", "&=", "<<=", ">>="].flatMap(op => ["int", "uint32_t"].map(from =>
        ({ name: `${type} ${op} ${from}`, n: type.endsWith("8_t") ? 100 : 30000, to: [0, 1, 2, 3, 4, 5, 6, 27], code: `int whole(int *to, int n) { ${type} a = (${type}) to[7]; ${from} b = (${from}) n; a ${op} ${op.length === 3 ? "(b & 3)" : "b"}; to[0] = a; return a; }` })))),
    { name: "a narrow number in the middle", code: "int whole(int *to) { uint8_t a; int b; b = a = to[7] + 300; return b; }" },
    { name: "int += uint32_t", code: "int whole(int *to) { int a = -1; uint32_t b = 3000000000u; a += b; to[0] = a < 0; return a; }" },
    { name: "signed and unsigned", same: true, n: -1, code: "int whole(int *to, int n) { uint32_t u = 5; to[0] = n < u; to[1] = n < (int) u; to[2] = (uint8_t) n < 200; to[3] = (int64_t) n < (int64_t) u; return (uint32_t) n > u; }" },
    { name: "division of negative numbers", same: true, n: -7, code: "int whole(int *to, int n) { to[0] = n / 4; to[1] = n % 4; to[2] = n >> 1; to[3] = -n / 4; to[4] = -n % -4; to[5] = (n & 7); to[6] = (n | 1) ^ 3; return n * 4; }" },
    { name: "negative constants", same: true, code: "int whole(int *to) { uint32_t a = 4 - 5; uint32_t b = -3; to[0] = a > 100; to[1] = (2 - 3) < 0; to[2] = b > 9; to[3] = (uint8_t) (1 - 2); to[4] = ~5; to[5] = -7; return (int) (uint8_t) -1; }" },
    { name: "64 bits", n: -9, code: "int whole(int *to, int n) { uint64_t x = (uint32_t) n; x = x << 33 | 5; to[0] = x >> 34; to[1] = (uint32_t) x; int64_t y = (int64_t) x; y >>= 3; to[2] = (int) y; return x > 1ull << 40; }" },
    { name: "zeros around a number", same: true, n: 40, code: "int whole(int *to, int n) { to[0] = __builtin_clz(n); to[1] = __builtin_ctz(n); to[2] = __builtin_clzll(n); return 31 - __builtin_clz(n | 1); }" },
    { name: "an enum", n: 0, code: "enum kind { A, B };\nint whole(int *to, int n) { enum kind k = (enum kind) n; to[0] = k == B; return to[0]; }" },
    // The target
    { name: "long", stops: true, n: 70000, code: "int whole(int *to, int n) { unsigned long x = (unsigned long) n * 65536ul; to[0] = (int) (x >> 16); return to[0]; }" },
    { name: "SIZE_MAX", stops: true, n: 0, code: "int whole(int *to, int n) { return n + (SIZE_MAX > 0xffffffffull); }" },
    { name: "a macro of the target", stops: true, code: "#ifdef __wasm_simd128__\n#define W 4\n#else\n#define W 1\n#endif\nint whole(int *to) { return W; }" },
    { name: "a feature of the compiler", stops: true, code: "#if __has_feature(address_sanitizer)\n#define W 1\n#else\n#define W 2\n#endif\nint whole(int *to) { return W; }" },
    // Places that change with their own value
    { name: "the value of a[a[0]] = 1", to: other, code: "int whole(int *to) { int x; x = to[to[0]] = 1; return x; }" },
    { name: "the value of ++a[a[0]]", to: other, code: "int whole(int *to) { int x; x = ++to[to[0]]; return x; }" },
    { name: "the value of a[a[0]] += 3", to: other, code: "int whole(int *to) { int x; x = to[to[0]] += 3; return x; }" },
    { name: "a[a[0]] = 1 without its value", same: true, to: other, code: "int whole(int *to) { to[to[0]] = 1; return to[1]; }" },
    { name: "a call that changes the other part of a sum", code: "static int next(int *x, int n) { for (int i = 0; i < n; i++) x[i] += 5; return x[0]; }\nint whole(int *to) { int x = to[0] + next(to, 3); return x; }" },
    // Variables
    { name: "a hidden variable", code: "static int f(int n) { int x = 1; { int x = n; (void) x; } return x; }\nint whole(int *to) { return f(5); }" },
    { name: "a break in a condition of a switch", n: 8, code: "int whole(int *to, int n) { while (n > 0) { n -= 1; switch (to[n] & 1) { case 1: if (n > 2) break; to[n] = 50; break; default: to[n] = 70; } } return 0; }" },
    { name: "the same in a for loop", n: 8, code: "int whole(int *to, int n) { for (int i = 0; i < n; i++) { switch (to[i] & 1) { case 1: if (i > 2) break; to[i] = 50; break; default: to[i] = 70; } } return 0; }" },
    // Pointers
    { name: "a negative place in a helper", from: ten, n: -2, code: "static int get(const int *x, int j) { return x[j]; }\nint whole(int *to, const int *from, int n) { return get(from + 5, n); }" },
    { name: "a negative place in a helper with a loop", from: ten, n: -3, code: "static int get(const int *x, int j, int n) { int s = 0; for (int i = 0; i < n; i++) s += x[j + i]; return s; }\nint whole(int *to, const int *from, int n) { return get(from + 5, n, 2); }" },
    { name: "a negative place in a part of an array", from: ten, n: -1, code: "static int get(const int *x, int j) { return x[j]; }\nint whole(int *to, const int *from, int n) { return get(&from[3], n); }" },
    { name: "the same array twice", to: [9, 1, 2, 3, 4, 5, 6, 7], code: "static void shift(const int *x, int *y, int n) { for (int i = 0; i < n; i++) y[i + 1] = x[i]; }\nint whole(int *to) { shift(to, to, 7); return 0; }" },
    { name: "the same array twice, both change", code: "static void two(int *x, int *y) { x[0] = 100; y[1] = 200; }\nint whole(int *to) { two(to, to); return 0; }" },
    { name: "the same array through another pointer", code: "static void shift(const int *x, int *y, int n) { for (int i = 0; i < n; i++) y[i + 1] = x[i]; }\nint whole(int *to) { const int *left = to; shift(left, to, 7); return 0; }" },
    { name: "the same structure twice", code: `${structure}\nstatic void two(S *x, S *y, int n) { for (int i = 0; i < n; i++) { x->a += 1; y->a += 1; } }\nint whole(int *to) { S x; x.a = 1; x.b = 2; two(&x, &x, 2); return x.a; }` },
    { name: "a structure and a part of it", code: `${structure}\nstatic void two(S *x, uint8_t *y, int n) { for (int i = 0; i < n; i++) { x->t[i] = 1; y[i + 1] = 7; } }\nint whole(int *to) { S x; x.a = 1; x.b = 2; x.t[0] = x.t[1] = x.t[2] = x.t[3] = 0; two(&x, x.t, 2); return x.t[0] + 10 * x.t[1] + 100 * x.t[2]; }` },
    { name: "two parts of a structure", same: true, code: "typedef struct { uint8_t a[4], b[4]; } T;\nstatic void two(uint8_t *x, const uint8_t *y, int n) { for (uint32_t i = 0; i < (uint32_t) n; i++) x[i] = y[i] + 1; }\nint whole(int *to) { T x; for (int i = 0; i < 4; i++) x.b[i] = i; two(x.a, x.b, 4); return x.a[3]; }" },
    { name: "words as bytes for a helper", from: ["0x04030201", "0x08070605"], type: "uint32_t", code: "static int get(const uint8_t *x, int j) { return x[j]; }\nint whole(int *to, const uint32_t *from) { return get((const uint8_t *) from, 1); }" },
    { name: "words as bytes", from: ["0x04030201", "0x08070605"], type: "uint32_t", code: "int whole(int *to, const uint32_t *from) { return ((const uint8_t *) from)[1]; }" },
    { name: "words as bytes behind void", from: ["0x04030201", "0x08070605"], type: "uint32_t", code: "int whole(int *to, const uint32_t *from) { return ((const uint8_t *) (const void *) from)[1]; }" },
    { name: "bytes as a word", from: [1, 2, 3, 4], type: "uint8_t", code: "int whole(int *to, const uint8_t *from) { return *(const uint16_t *) from; }" },
    { name: "bytes through a cast of an array that changes", code: "static void one(uint8_t *x) { x[1] = 9; }\nint whole(int *to) { one((uint8_t *) to); return 0; }" },
    { name: "a parameter of a helper that moves", code: "static void f(int *x, int n) { x += 1; x[0] = n; }\nint whole(int *to) { f(to, 300); return 0; }" },
    { name: "a parameter that moves", code: "int whole(int *to) { to += 1; to[0] = 300; return to[1]; }" },
    { name: "a parameter that becomes another one", from: [1, 2, 3, 4], code: "int whole(int *to, const int *from) { from = to; to[2] = 77; return from[2]; }" },
    { name: "a pointer to an array that changes", type: "int", code: "int whole(int *to) { const int *p = to + 1; to[1] = 55; return p[0]; }" },
    { name: "the same in a loop", n: 5, code: "int whole(int *to, int n) { const int *left = to + 0 * n; for (int i = 0; i < n; i++) to[i + 1] += left[i]; return left[n]; }" },
    { name: "the same through a second pointer", code: "int whole(int *to) { const int *p = to + 1; const int *q = p + 1; to[2] = 55; return q[0]; }" },
    { name: "the same in a call", code: "static void set(int *x, int n) { for (int i = 0; i < n; i++) x[i] = 9; }\nint whole(int *to) { const int *p = to + 1; set(to, 3); return p[0]; }" },
    { name: "a pointer to an array that stays", same: true, from: ten, type: "uint32_t", n: 5, code: "int whole(int *to, const uint32_t *from, int n) { const uint32_t *p = from + 1; for (int i = 0; i < n; i++, p++) to[i] = p[0] - p[-1] + p[1]; return p[0]; }" },
    { name: "a pointer to a variable", code: "int whole(int *to) { int x = 1; const int *p = &x; x = 5; return *p; }" },
    { name: "a pointer to a structure writes there", code: `${structure}\nint whole(int *to) { S x; x.a = 1; x.b = 2; S *p = &x; p->a = 9; return x.a; }` },
    { name: "a pointer to a structure that changes", code: `${structure}\nint whole(int *to) { S x; x.a = 1; x.b = 2; const S *p = &x; x.a = 9; return p->a; }` },
    // Bytes in the memory
    { name: "an array in the memory for a function that writes there", code: `${bits}static int emit(Bits *b, const uint8_t *from, int n) { for (int i = 0; i < n; i++) spill(b); return from[0]; }\nint whole(int *to) { uint8_t head[32] = { 0 }; Bits b = { head, 0x77, 8 }; return emit(&b, head, 1); }` },
    { name: "a pointer to an array in the memory", code: `${bits}int whole(int *to) { uint8_t head[32] = { 0 }; Bits b = { head, 0x77, 8 }; const uint8_t *first = head; for (int i = 0; i < 1; i++) spill(&b); return first[0]; }` },
    { name: "words in the memory", n: 0, code: "#include <string.h>\ntypedef struct { uint32_t *out; int n; } W;\nint whole(int *to, int n) { uint32_t t[8] = { 0 }; W w = { t, 0 }; const uint64_t x = 0x0000000700000005ull + n; memcpy(w.out, &x, 8); to[0] = w.out[0]; to[1] = w.out[1]; return t[1]; }" },
    { name: "bytes of the memory as words", code: `${bits}int whole(int *to) { uint8_t head[32] = { 0 }; Bits b = { head, 0x0102030405060708ull, 0 }; spill(&b); return ((const uint16_t *) b.out)[1]; }` },
];
