"""Prove for all samples that functions of the package compute what the
formulas in this file say.

    prove.py DIRECTORY [NAME...]

The directory has the subjects of kernels.c as text, from wasm-dis. A proof is
about the compiled code, for the sizes used here. Sizes only decide how often
the same steps are repeated.

Such a proof relies on symbolic.py. This also executes each function there
with random samples and writes inputs and results to runs.json. replay.mjs
then checks that a real engine gets the same.
"""
import json
import multiprocessing
import os
import random
import sys
import time
import z3
from symbolic import Machine, constant, join, most, parse, run, span, term

IN, ABOVE, MORE, OUT, LAST = 0x100000, 0x110000, 0x120000, 0x130000, 0x140000
PROOFS = []
LIMIT = 100_000_000  # steps of z3 for each question: a minute or so, 6 times what the hardest one needs


def proof(subject, *cases):
    """Run a function for each case. It gets what it needs to execute a
    function of the subject. It yields pairs of results and formulas, or
    conditions."""
    def add(f):
        PROOFS.extend((f'{f.__name__}{case or ""}'.replace(',)', ')'), subject, f, case) for case in cases or [()])
        return f
    return add


def samples(machine, name, address, count, bits=8, used=0):
    """Unknown numbers in memory. used: they have less bits, with the sign."""
    values = [machine.unknown(f'{name}{i}', used or bits) for i in range(count)]
    if used:
        values = [z3.SignExt(bits - used, value) for value in values]
    machine.write(address, values, bits)
    return values


def whole(x):
    """A sample as a number that has room for calculations"""
    return z3.ZeroExt(24, x) if z3.is_bv(x) and x.size() == 8 else x


def signed(x):
    return z3.SignExt(32 - x.size(), x)


def pixel(x):
    """The nearest value of a sample"""
    return z3.Extract(7, 0, z3.If(x < 0, 0, z3.If(x > 255, 255, x)))


def low8(x):
    return z3.Extract(7, 0, x)


# ---- PNG: https://www.w3.org/TR/png-3/#9Filters ----

def paeth(a, b, c):
    a, b, c = whole(a), whole(b), whole(c)
    distance = lambda x: z3.If(a + b - c - x < 0, x - (a + b - c), a + b - c - x)
    pa, pb, pc = distance(a), distance(b), distance(c)
    return z3.If(z3.And(pa <= pb, pa <= pc), a, z3.If(pb <= pc, b, c))


FILTERS = [
    lambda a, b, c: z3.BitVecVal(0, 32), lambda a, b, c: whole(a), lambda a, b, c: whole(b),
    lambda a, b, c: z3.LShR(whole(a) + whole(b), 1), paeth,
]


def unfiltered(raw, above, step, filter, results):
    """The filter of a row undone, in the order blue, green, red, alpha. The
    results are the row itself, because each pixel depends on the one before."""
    zero = z3.BitVecVal(0, 8)
    for i in range(len(raw) // step):
        for c in range(4):
            if c == 3 and step == 3:
                yield z3.BitVecVal(255, 8)
                continue
            left, corner = (results[4 * i + c - 4], above[4 * i + c - 4]) if i else (zero, zero)
            yield raw[i * step + (c if c == 3 else 2 - c)] + low8(FILTERS[filter](left, above[4 * i + c], corner))


@proof('PNG', *((step, filter) for step in (3, 4) for filter in range(5)))
def png_row(execute, step, filter):
    w = 5
    def prepare(m):
        m.raw, m.above = samples(m, 'raw', IN, w * step), samples(m, 'above', ABOVE, 4 * w)
        return IN, ABOVE, OUT, w, step, filter
    for m in execute(prepare):
        out = m.read(OUT, 4 * w)
        yield from zip(out, unfiltered(m.raw, m.above, step, filter, out))


@proof('PNG', (3,), (4,))
def png_two_rows(execute, step):
    w = 4
    def prepare(m):
        stride = 1 + w * step
        m.rows = [samples(m, f'raw{i}_', IN + i * stride, w * step) for i in range(2)]
        m.above = samples(m, 'above', ABOVE, 4 * w)
        return IN, ABOVE, OUT, LAST, w, step
    for m in execute(prepare):
        first, second = m.read(OUT, 4 * w), m.read(LAST, 4 * w)
        yield from zip(first, unfiltered(m.rows[0], m.above, step, 4, first))
        yield from zip(second, unfiltered(m.rows[1], first, step, 4, second))


# ---- JPEG: jdcolor.c, jdsample.c and jidctint.c of libjpeg ----

def fixed(x):
    return int(x * 65536 + 0.5)


@proof('JPEG')
def jpeg_color(execute):
    n = 11
    def prepare(m):
        m.planes = [samples(m, name, at, n) for name, at in (('y', IN), ('u', ABOVE), ('v', MORE))]
        m.behind = samples(m, 'behind', OUT + 4 * n, 1)
        return OUT, IN, ABOVE, MORE, n
    for m in execute(prepare):
        out = m.read(OUT, 4 * n + 1)
        for i, (y, u, v) in enumerate(zip(*(map(whole, plane) for plane in m.planes))):
            cb, cr, half = u - 128, v - 128, 1 << 15
            yield out[4 * i], pixel(y + (fixed(1.772) * cb + half >> 16))
            yield out[4 * i + 1], pixel(y + (-fixed(0.34414) * cb - fixed(0.71414) * cr + half >> 16))
            yield out[4 * i + 2], pixel(y + (fixed(1.402) * cr + half >> 16))
            yield out[4 * i + 3], z3.BitVecVal(255, 8)
        yield out[4 * n], m.behind[0]


@proof('JPEG', *((wide, far, below) for wide in (0, 1) for far in (0, 1) for below in (0, 1) if wide or far))
def jpeg_enlarge(execute, wide, far, below):
    n = 11
    def prepare(m):
        m.near, m.far = samples(m, 'near', IN, n), samples(m, 'far', ABOVE, n)
        return OUT, IN, ABOVE if far else 0, n, wide, below, LAST
    for m in execute(prepare):
        near, more = map(whole, m.near), map(whole, m.far)
        sums = [3 * a + b if far else a for a, b in zip(near, more)]
        out = m.read(OUT, n << wide)
        if not wide:
            yield from ((out[i], low8(s + 1 + below >> 2)) for i, s in enumerate(sums))
            continue
        for i, s in enumerate(sums):
            before, after = sums[i - 1] if i else s, sums[i + 1] if i + 1 < n else s
            yield out[2 * i], low8(3 * s + before + 8 >> 4 if far else 3 * s + before + 1 >> 2)
            yield out[2 * i + 1], low8(3 * s + after + 7 >> 4 if far else 3 * s + after + 2 >> 2)


@proof('JPEG', (0, 0), (255, 255), (0, 255))
def jpeg_ink(execute, colors, blacks):
    n = 5
    def prepare(m):
        m.colors, m.black = samples(m, 'color', OUT, 4 * n), samples(m, 'black', IN, n)
        return OUT, IN, n, colors, blacks
    for m in execute(prepare):
        out = m.read(OUT, 4 * n)
        for i in range(n):
            for c in range(3):
                exact = whole(m.colors[4 * i + c] ^ colors) * whole(m.black[i] ^ blacks)
                yield whole(out[4 * i + c]), z3.UDiv(exact + 127, z3.BitVecVal(255, 32))
            yield out[4 * i + 3], z3.BitVecVal(255, 8)


def islow(x, half, shift):
    """One pass of jidctint.c"""
    z1 = (x[2] + x[6]) * 4433
    t2, t3 = z1 - x[6] * 15137, z1 + x[2] * 6270
    t0, t1 = (x[0] + x[4]) * 8192, (x[0] - x[4]) * 8192
    even = [t0 + t3, t1 + t2, t1 - t2, t0 - t3]
    t0, t1, t2, t3 = x[7], x[5], x[3], x[1]
    z1, z2, z3_, z4 = t0 + t3, t1 + t2, t0 + t2, t1 + t3
    z5 = (z3_ + z4) * 9633
    z1, z2, z3_, z4 = z1 * -7373, z2 * -20995, z3_ * -16069 + z5, z4 * -3196 + z5
    odd = [t3 * 12299 + z1 + z4, t2 * 25172 + z2 + z3_, t1 * 16819 + z2 + z4, t0 * 2446 + z1 + z3_]
    return [e + o + half >> shift for e, o in zip(even, odd)] + [e - o + half >> shift for e, o in zip(even[::-1], odd[::-1])]


def short(x):
    """Saturate to 16 bits, as the versions of libjpeg-turbo for SIMD do."""
    return z3.If(x < -32768, z3.BitVecVal(-32768, 32), z3.If(x > 32767, z3.BitVecVal(32767, 32), x))


@proof('JPEG')
def jpeg_block(execute):
    def prepare(m):
        m.coefficients, m.steps = samples(m, 'c', IN, 64, 16), samples(m, 'q', ABOVE, 64, 16)
        return IN, ABOVE, OUT
    for m in execute(prepare):
        # Row h, column v: frequencies. This first adds up the horizontal ones.
        values = [signed(c * q) for c, q in zip(m.coefficients, m.steps)]
        columns = [islow(values[v::8], 1 << 10, 11) for v in range(8)]
        out = m.read(OUT, 64)
        for x in range(8):
            result = islow([short(columns[v][x]) for v in range(8)], 1 << 17, 18)
            yield from ((out[8 * y + x], pixel(result[y] + 128)) for y in range(8))


# ---- WebP: RFC 6386 and the specification of the lossless format ----

@proof('PLANES', (0,), (1,))
def planes_range(execute, color):
    n = 8
    def prepare(m):
        m.samples = samples(m, 'x', IN, n)
        return IN, OUT, n, color
    for m in execute(prepare):
        for x, y in zip(map(whole, m.samples), map(whole, m.read(OUT, n))):
            # 219 or 224 steps instead of 255, at most 0.502 away from the exact number
            exact = 224 * (x - 128) + 128 * 255 if color else 219 * x + 16 * 255
            distance = 255 * y - exact
            yield z3.And(-128 <= distance, distance <= 128)


@proof('LOSSLESS')
def lossless_rests(execute):
    def prepare(m):
        m.pixels = samples(m, 'x', IN, 16)
        return IN, OUT
    for m in execute(prepare):
        # Without green, then the difference to the average of left and above
        plain = [x - m.pixels[i // 4 * 4 + 1] if i % 4 in (0, 2) else x for i, x in enumerate(m.pixels)]
        average = lambda a, b: low8(z3.LShR(whole(a) + whole(b), 1))
        out = m.read(OUT, 16)
        for c in range(4):
            yield out[c], plain[c] - (255 if c == 3 else 0)
            yield out[4 + c], plain[4 + c] - plain[c]
            yield out[8 + c], plain[8 + c] - plain[c]
            yield out[12 + c], plain[12 + c] - average(plain[8 + c], plain[4 + c])


def subblock(mode, left, corner, above):
    """B[row][column] of RFC 6386, section 12.3"""
    A, L, E = above, left, [*left[::-1], corner, *above]
    two = lambda x, i: z3.LShR(x[i] + x[i + 1] + 1, 1)
    three = lambda x, i: z3.LShR(x[i] + 2 * x[i + 1] + x[i + 2] + 2, 2)
    B = [[None] * 4 for _ in range(4)]
    def put(value, *places):
        for row, column in places:
            B[row][column] = value
    every = [(row, column) for row in range(4) for column in range(4)]
    if mode == 'DC':
        put(z3.LShR(sum(A[:4]) + sum(L) + 4, 3), *every)
    elif mode == 'TM':
        for row, column in every:
            put(whole(pixel(L[row] + A[column] - corner)), (row, column))
    elif mode == 'VE':
        for row, column in every:
            put(three([corner, *A], column), (row, column))
    elif mode == 'HE':
        for row, column in every:
            put(three([corner, *L, L[3]], row), (row, column))
    elif mode == 'LD':
        for row, column in every:
            put(three([*A, A[7]], row + column), (row, column))
    elif mode == 'RD':
        for row, column in every:
            put(three(E, 3 - row + column), (row, column))
    elif mode == 'VR':
        put(three(E, 1), (3, 0)); put(three(E, 2), (2, 0)); put(three(E, 3), (3, 1), (1, 0))
        put(two(E, 4), (2, 1), (0, 0)); put(three(E, 4), (3, 2), (1, 1)); put(two(E, 5), (2, 2), (0, 1))
        put(three(E, 5), (3, 3), (1, 2)); put(two(E, 6), (2, 3), (0, 2)); put(three(E, 6), (1, 3)); put(two(E, 7), (0, 3))
    elif mode == 'VL':
        put(two(A, 0), (0, 0)); put(three(A, 0), (1, 0)); put(two(A, 1), (2, 0), (0, 1))
        put(three(A, 1), (1, 1), (3, 0)); put(two(A, 2), (2, 1), (0, 2)); put(three(A, 2), (3, 1), (1, 2))
        put(two(A, 3), (2, 2), (0, 3)); put(three(A, 3), (3, 2), (1, 3)); put(three(A, 4), (2, 3)); put(three(A, 5), (3, 3))
    elif mode == 'HD':
        put(two(E, 0), (3, 0)); put(three(E, 0), (3, 1)); put(two(E, 1), (2, 0), (3, 2)); put(three(E, 1), (2, 1), (3, 3))
        put(two(E, 2), (2, 2), (1, 0)); put(three(E, 2), (2, 3), (1, 1)); put(two(E, 3), (1, 2), (0, 0))
        put(three(E, 3), (1, 3), (0, 1)); put(three(E, 4), (0, 2)); put(three(E, 5), (0, 3))
    elif mode == 'HU':
        put(two(L, 0), (0, 0)); put(three(L, 0), (0, 1)); put(two(L, 1), (0, 2), (1, 0)); put(three(L, 1), (0, 3), (1, 1))
        put(two(L, 2), (1, 2), (2, 0)); put(three([*L, L[3]], 2), (1, 3), (2, 1))
        put(L[3], (2, 2), (2, 3), (3, 0), (3, 1), (3, 2), (3, 3))
    return B


MODES = ['DC', 'TM', 'VE', 'HE', 'RD', 'VR', 'LD', 'VL', 'HD', 'HU']


@proof('LOSSY', *((mode,) for mode in MODES))
def lossy_prediction(execute, mode):
    def prepare(m):
        m.left, m.above = samples(m, 'left', IN, 4), samples(m, 'above', IN, 8)
        m.corner = m.unknown('corner', 8)
        m.write(IN, [m.left[3], *m.left[::-1], m.corner, *m.above, m.above[7], m.above[7]])
        return IN, OUT, MODES.index(mode)
    for m in execute(prepare):
        out = m.read(OUT, 16)
        block = subblock(mode, [*map(whole, m.left)], whole(m.corner), [*map(whole, m.above)])
        yield from ((out[4 * x + y], low8(block[y][x])) for y in range(4) for x in range(4))


def inverse(x):
    """One pass of the inverse transform, section 14.4. There, one factor is
    35468 / 65536, which is too large for 16 bits and a sign."""
    a, b = x[0] + x[2], x[0] - x[2]
    c = (x[1] * 17734 >> 15) - (x[3] + (x[3] * 20091 >> 16))
    d = x[1] + (x[1] * 20091 >> 16) + (x[3] * 17734 >> 15)
    return [a + d, b + c, b - c, a - d]


@proof('LOSSY')
def lossy_block(execute):
    def prepare(m):
        # Differences of pixels lead to less than 13 bits and a sign.
        m.values = samples(m, 'c', IN, 16, 16, used=14)
        m.prediction = samples(m, 'p', ABOVE, 16)
        return IN, ABOVE, OUT
    any = signed(z3.BitVec('any', 16))
    yield any * 35468 >> 16, any * 17734 >> 15
    for m in execute(prepare):
        # Pairs of rows: 0 and 1, then 2 and 3
        rows = [[z3.SignExt(16, m.values[8 * (y // 2) + 2 * x + y % 2]) for x in range(4)] for y in range(4)]
        columns = [inverse([row[x] for row in rows]) for x in range(4)]
        out = m.read(OUT, 16)
        for y in range(4):
            values = inverse([columns[0][y] + 4, *(columns[x][y] for x in (1, 2, 3))])
            yield from ((out[4 * x + y], pixel((v >> 3) + whole(m.prediction[4 * x + y]))) for x, v in enumerate(values))


@proof('LOSSY')
def lossy_second(execute):
    """The inverse transform of the averages, section 14.3"""
    def turn(x):
        a, b, c, d = x[0] + x[3], x[1] + x[2], x[1] - x[2], x[0] - x[3]
        return [a + b, c + d, a - b, d - c]
    def prepare(m):
        m.values = samples(m, 'c', IN, 16, 16)
        return IN, OUT
    for m in execute(prepare):
        columns = [turn([signed(x) for x in m.values[i::4]]) for i in range(4)]
        out = m.read(OUT, 16, 16)
        for y in range(4):
            row = turn([column[y] for column in columns])
            yield from ((out[4 * y + x], z3.Extract(15, 0, v + 3 >> 3)) for x, v in enumerate(row))


@proof('LOSSY', *((n, mode, above, left) for n in (2, 4) for mode in range(4) for above in (0, 1) for left in (0, 1)
                  if mode == 0 or above and left))
def lossy_large(execute, n, mode, has_above, has_left):
    """Whole macroblocks, section 12.2"""
    size = 4 * n
    def prepare(m):
        m.above, m.left = samples(m, 'above', IN, size), samples(m, 'left', ABOVE, size + 1)
        return IN, ABOVE, OUT, n, has_above, has_left, mode
    for m in execute(prepare):
        above, (corner, *left) = [*map(whole, m.above)], map(whole, m.left[::-1])
        edges = above * has_above + left * has_left
        average = z3.LShR(sum(edges) + len(edges) // 2, len(edges).bit_length() - 1) if edges else z3.BitVecVal(128, 32)
        out = m.read(OUT, size * size)
        for y in range(size):
            for x in range(size):
                block, place = y // 4 * n + x // 4, 4 * (x % 4) + y % 4
                yield out[16 * block + place], [low8(average), pixel(left[y] + above[x] - corner), m.above[x], low8(left[y])][mode]


# ---- Resizer ----

@proof('RESIZE')
def resize_half(execute):
    n = 4
    def prepare(m):
        m.rows = samples(m, 'a', IN, 8 * n), samples(m, 'b', ABOVE, 8 * n)
        return IN, ABOVE, OUT, n
    for m in execute(prepare):
        for i, result in enumerate(m.read(OUT, 4 * n)):
            four = [whole(row[2 * i // 8 * 8 + i % 4 + k]) for row in m.rows for k in (0, 4)]
            yield result, low8(z3.LShR(sum(four) + 2, 2))


# ---- Proofs ----

CALCULATIONS = {z3.Z3_OP_BADD, z3.Z3_OP_BSUB, z3.Z3_OP_BMUL, z3.Z3_OP_BASHR, z3.Z3_OP_BLSHR}
NORMAL = {}


def normal(term):
    """Polynomials that are equal get the same form."""
    return z3.simplify(term, som=True, sort_sums=True)


def normal_id(term):
    if term.get_id() not in NORMAL:
        NORMAL[term.get_id()] = term, normal(term)
    return NORMAL[term.get_id()][1].get_id()


def parts_of(term, enter=lambda part: True):
    """A term and what it consists of, without what is inside of parts that
    should not be entered"""
    seen, todo = set(), [term]
    while todo:
        part = todo.pop()
        if part.get_id() not in seen:
            seen.add(part.get_id())
            yield part
            if enter(part):
                todo += part.children()


def different(a, b):
    """The condition that two terms differ. What is calculated in both of them
    can be any number in its range: this is more than necessary, but simple."""
    found = [{x.get_id(): normal_id(x) for x in parts_of(term) if x.decl().kind() in CALCULATIONS} for term in (a, b)]
    common, variables, ranges, results = {*found[0].values()} & {*found[1].values()}, {}, [], []
    for term, ids in zip((a, b), found):
        replaced = []
        for x in parts_of(term, lambda part: ids.get(part.get_id()) not in common):
            if ids.get(x.get_id()) in common:
                variable = variables.setdefault(ids[x.get_id()], z3.FreshConst(x.sort()))
                low, high = span(x)
                ranges += [variable >= low, variable <= high, z3.ULE(variable, most(x))]
                replaced.append((x, variable))
        results.append(z3.substitute(term, *replaced))
    return z3.And(*ranges, results[0] != results[1])


def renamed(goal):
    """The goal with numbered variables, so that similar ones become equal"""
    variables = [x for x in parts_of(goal) if z3.is_const(x) and x.decl().kind() == z3.Z3_OP_UNINTERPRETED]
    return z3.substitute(goal, *((x, z3.BitVec(f'x{i}', x.size())) for i, x in enumerate(variables)))


def impossible(goal):
    solver = z3.SolverFor('QF_BV')
    solver.set('rlimit', LIMIT)
    solver.add(goal)
    answer = solver.check()
    return answer == z3.unsat, solver.model() if answer == z3.sat else 'a case that z3 did not find'


def executed(text, proof, kind=Machine):
    """The machines after the runs of a proof so far, and its results"""
    _, _, f, case = proof
    module, machines = parse(text), []

    def execute(prepare):
        for machine in run(module, f.__name__, prepare, kind):
            machines.append(machine)
            yield machine

    return machines, ((x, z3.BoolVal(True)) if z3.is_bool(x) else x for x in f(execute, *case))


def check(job):
    text, proof = job
    start, count, before, proven = time.time(), 0, [], set()
    machines, results = executed(text, proof)
    for result, formula in results:
        path = z3.And(*(machines[-1].path if machines else ()))
        # Prove more than necessary first: for any value of earlier results.
        some = [z3.substitute(x, *before) for x in (result, formula)]
        for condition in (different(*some), some[0] != some[1], result != formula):
            goal = renamed(normal(z3.And(path, condition)))
            done, example = (True, None) if goal in proven else impossible(goal)
            if done:
                break
        else:
            return f'{proof[0]}: result {count} is wrong for {example}'[:2000], False
        proven.add(goal)
        if result.num_args():
            before.append((result, z3.FreshConst(result.sort())))
        count += 1
    return f'{proof[0]}: {count} results, {time.time() - start:.1f} s', count > 0


class Rehearsal(Machine):
    """A run with random samples in a new memory, for replay.mjs"""
    runs = []

    def unknown(self, name, bits):
        most = (1 << bits) - 1
        extreme = 0, 1, most >> 1, (most >> 1) + 1, most
        return z3.BitVecVal(random.choice(extreme) if self.extreme else random.getrandbits(bits), bits)

    def untouched(self, address):
        return 0

    def data(self):
        values = {address: term(join([part]), 8) for address, part in self.memory.items() if address >= IN}
        return [[address, constant(z3.simplify(value))] for address, value in values.items()]

    def call(self, name, *arguments):
        if self.local:
            return super().call(name, *arguments)
        before = self.data()
        super().call(name, *arguments)
        self.runs.append({'subject': self.subject, 'name': name[1:], 'arguments': arguments, 'before': before, 'after': self.data()})


def rehearse(texts, proofs):
    random.seed(1)
    for proof in proofs:
        for i in range(4):
            Rehearsal.subject, Rehearsal.extreme = proof[1], i < 2
            machines, results = executed(texts[proof[1]], proof, Rehearsal)
            while not machines:
                next(results)
    return Rehearsal.runs


def main():
    directory, *names = sys.argv[1:]
    proofs = [proof for proof in PROOFS if not names or proof[0] in names or proof[2].__name__ in names]
    texts = {}
    for _, subject, _, _ in proofs:
        with open(f'{directory}/{subject}.wat', encoding='latin-1') as file:
            texts[subject] = file.read()
    with open(f'{directory}/runs.json', 'w') as file:
        json.dump(rehearse(texts, proofs), file)
    with multiprocessing.Pool(len(os.sched_getaffinity(0))) as pool:
        failed = not proofs
        for line, fine in pool.imap_unordered(check, [(texts[proof[1]], proof) for proof in proofs], 1):
            print(line, flush=True)
            failed |= not fine
    sys.exit(failed)


if __name__ == '__main__':
    main()
