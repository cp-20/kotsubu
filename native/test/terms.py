"""Check how symbolic.py rewrites terms, before prove.py relies on it.

Each rule gets random terms, which are often too large for their size. z3 has
to prove that its result is what the plain definition says.
"""
import collections
import multiprocessing
import os
import random
import sys
import z3
from symbolic import add, clamp, exact_most, exact_span, extended, join, lowest, most, multiply, span, split

VARIABLES = [z3.BitVec(f'v{i}', bits) for i, bits in enumerate((4, 7, 8, 8))]


def widened(term, bits):
    grow = bits - term.size()
    if grow < 0:
        return z3.Extract(bits - 1, 0, term)
    return random.choice((z3.SignExt, z3.ZeroExt))(grow, term) if grow else term


def anything(bits, depth):
    """A random term with this size"""
    if not depth or random.random() < 0.1:
        if random.random() < 0.3:
            return z3.BitVecVal(random.choice((0, 1, 3, 127, 128, 255, -1, -128, random.getrandbits(bits))), bits)
        return widened(random.choice(VARIABLES), bits)
    one = lambda size=bits: anything(size, depth - 1)
    kind = random.randrange(10)
    if kind == 0:
        return one() - one()
    if kind == 1 and bits > 8:
        return z3.Concat(one(bits - 8), one(8))
    if kind == 2:
        return z3.If(one(8) < one(8), one(), one())
    if kind == 3:
        return one() >> random.randrange(bits)
    if kind == 4:
        return z3.LShR(one(), random.randrange(bits))
    if kind == 5 and bits < 32:
        low = random.choice((0, 0, 8, 3))
        return z3.Extract(low + bits - 1, low, one(bits + 16))
    if kind == 6 and bits > 8:
        return widened(one(random.choice((8, bits - 8, 7))), bits)
    if kind == 7:
        return one() * one()
    if kind == 8:
        return z3.Sum(one(), one(), one())
    return one() + one()


def limited(value, bits, signed):
    low, high = (-1 << bits - 1, (1 << bits - 1) - 1) if signed else (0, (1 << bits) - 1)
    return z3.Extract(bits - 1, 0, z3.If(value < low, z3.BitVecVal(low, value.size()), z3.If(value > high, z3.BitVecVal(high, value.size()), value)))


def claims(term):
    """What the rules make of a term, and what that has to be"""
    size = term.size()
    for bits in {2 * size, 32} - {size}:
        for signed in (False, True):
            yield 'extended', extended(term, bits, signed), (z3.SignExt if signed else z3.ZeroExt)(bits - size, term)
    if size > 8:
        yield 'lowest', lowest(term, 8), z3.Extract(7, 0, term)
        for signed in (False, True):
            result, plain = clamp(term, size // 2, signed), limited(term, size // 2, signed)
            yield 'clamp', result, plain
            yield 'clamp', extended(result, size, signed), (z3.SignExt if signed else z3.ZeroExt)(size - size // 2, plain)
            yield 'clamp', extended(result, size, not signed), (z3.ZeroExt if signed else z3.SignExt)(size - size // 2, plain)
        parts = split(term, size // 8)
        yield 'split', z3.Concat(*(x if z3.is_bv(x := join([part])) else z3.BitVecVal(x, 8) for part in reversed(parts))), term
        for first, last in ((0, size // 8), (1, size // 8), (0, 1), (size // 16, size // 8)):
            value = join(parts[first:last])
            yield 'join', value if z3.is_bv(value) else z3.BitVecVal(value, 8 * (last - first)), z3.Extract(8 * last - 1, 8 * first, term)
        # Zeros above it
        value = join(parts[:1] + [0] * (size // 8 - 1))
        yield 'join', value if z3.is_bv(value) else z3.BitVecVal(value, size), z3.ZeroExt(size - 8, z3.Extract(7, 0, term))
    (low, high), true = span(term), z3.BoolVal(True)
    yield 'span', z3.And(low <= term, term <= high), true
    yield 'most', z3.ULE(term, z3.BitVecVal(most(term), size)), true
    # The exact result, calculated with more bits
    kind, parts, more = term.decl().kind(), term.children(), 3 * size
    operation = {z3.Z3_OP_BADD: z3.Sum, z3.Z3_OP_BMUL: z3.Product, z3.Z3_OP_BSUB: lambda parts: parts[0] - parts[1]}.get(kind)
    if operation and len(parts) == 2:
        result, (low, high) = operation([z3.SignExt(more - size, part) for part in parts]), exact_span(term)
        if low < 0:
            yield 'exact_span', z3.And(low <= result, result <= high), true
        if kind != z3.Z3_OP_BSUB:
            result = operation([z3.ZeroExt(more - size, part) for part in parts])
            yield 'exact_most', z3.ULE(result, z3.BitVecVal(exact_most(term), more)), true
    for value in (0, 1, 5):
        yield 'add', add(term, z3.BitVecVal(value, size)), term + value
        yield 'multiply', multiply(z3.BitVecVal(value, size), term), term * value


def checked(seed):
    """How often each rule was right, and how often z3 had no answer"""
    random.seed(seed)
    counts = collections.Counter()
    for _ in range(100):
        term = anything(random.choice((8, 16, 16, 24)), random.choice((1, 2, 2, 3)))
        for name, result, plain in claims(term):
            solver = z3.SolverFor('QF_BV')
            solver.set('rlimit', 300_000)
            solver.add(result != plain)
            answer = solver.check()
            if answer == z3.sat:
                return f'{name} is wrong for {term} with {solver.model()}: {result}'
            counts['too hard' if answer == z3.unknown else name] += 1
    return counts


def main():
    counts = collections.Counter()
    with multiprocessing.Pool(len(os.sched_getaffinity(0))) as pool:
        for result in pool.imap_unordered(checked, range(24)):
            if isinstance(result, str):
                sys.exit(result)
            counts += result
    print('Rewritten terms that z3 has compared with their definition:',
          ', '.join(f'{name} {count}' for name, count in sorted(counts.items())))


if __name__ == '__main__':
    main()
