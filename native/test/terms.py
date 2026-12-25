"""Check how symbolic.py rewrites terms, before prove.py relies on it.

Each rule gets random terms, which are often too large for their size. z3 has
to prove that its result is what the plain definition says. The definition uses
nothing of symbolic.py. mistakes() has rewrites which are wrong: z3 has to find
a difference, and the rules must not make them.

This also checks what reals.py says about terms, with random numbers.
"""
import collections
import functools
import itertools
import math
import multiprocessing
import operator
import os
import random
import sys
import z3
from reals import Meaning, Unclear, float_value
from symbolic import FLOATS, NEAREST, SINGLE, Machine, Module, absolute, add, always_set, clamp, exact_most, exact_span, extended, fits, flag, join, \
    lowest, most, multiply, one_of, settable, span, split, subtract, truth

VARIABLES = [z3.BitVec(f'v{i}', bits) for i, bits in enumerate((4, 7, 8, 8))]


class Wrong(Exception):
    """What a rule makes of a term is not the same. If a worker of the pool
    called sys.exit() instead, everybody would wait for its answer."""


def widened(term, bits):
    grow = bits - term.size()
    if grow < 0:
        return z3.Extract(bits - 1, 0, term)
    return random.choice((z3.SignExt, z3.ZeroExt))(grow, term) if grow else term


def anything(bits, depth):
    """A random term with this size"""
    if not depth or random.random() < 0.1:
        if random.random() < 0.3:
            return z3.BitVecVal(random.choice((0, 1, 3, 60, 127, 128, 255, -1, -128, random.getrandbits(bits))), bits)
        return widened(random.choice(VARIABLES), bits)
    one = lambda size=bits: anything(size, depth - 1)
    kind = random.randrange(19)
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
    if kind == 9:
        return one() * one() * one()
    if kind == 10:
        # One node with more than two parts, for example
        return z3.simplify(random.choice((lambda x, y, z: x + y + z, lambda x, y, z: x * y * z, lambda x, y, z: x * y - z))(one(), one(), one()))
    if kind == 14:
        return random.choice((z3.UDiv, operator.truediv))(one(), z3.BitVecVal(random.choice((1, 3, 16, 100, 0, -5)), bits))
    # There are no rules for these.
    if kind == 11:
        return random.choice((lambda x, y: x & y, lambda x, y: x | y, lambda x, y: x ^ y))(one(), one())
    if kind == 13:
        # reals.py knows some of these.
        x, half = one(), z3.BitVecVal(1 << bits - 1, bits)
        whole = random.choice(VARIABLES)
        return random.choice((
            lambda: x ^ half,
            lambda: z3.Concat(z3.Extract(bits - 1, 8, x) ^ (1 << bits - 9), z3.Extract(7, 0, x)) if bits > 8 else x ^ half,
            lambda: z3.If(x == 0, z3.BitVecVal(0, bits), x),
            lambda: z3.If(x != 0, x, z3.BitVecVal(0, bits)),
            lambda: z3.If(whole == 0, z3.BitVecVal(0, bits), z3.ZeroExt(bits - whole.size(), whole)) if bits > 8 else x,
            lambda: widened(whole, bits) * widened(random.choice(VARIABLES), bits),
            lambda: x * x,
            lambda: widened(clamp(x, bits // 2, random.random() < 0.5), bits),
            lambda: z3.If(x > 20, z3.BitVecVal(20, bits), x),
            lambda: z3.If(z3.BitVecVal(-5, bits) < x, x, z3.BitVecVal(-5, bits)),
            lambda: z3.If(x < 3, x, z3.BitVecVal(3, bits)),
            lambda: z3.If(x < 3, z3.BitVecVal(random.choice((0, 1, -1)), bits), z3.BitVecVal(0, bits)),
        ))()
    if kind == 12:
        return random.choice((lambda x: ~x, lambda x: -x, lambda x: x << random.randrange(bits), lambda x: x << one(),
                              lambda x: z3.RotateLeft(x, 3), lambda x: z3.SRem(x, z3.BitVecVal(5, bits))))(one())
    return one() + one()


def any_float(depth):
    """A random float, calculated from numbers with a few bits"""
    if not depth:
        return z3.fpSignedToFP(NEAREST, widened(anything(16, 2), 32), SINGLE)
    constant = z3.FPVal(random.choice((1 / 255, 255, 1.5, 0.1, -3, 1 / 1020, random.uniform(-9, 9))), SINGLE)
    x = any_float(depth - 1)
    return random.choice((
        lambda: FLOATS['mul'](x, constant), lambda: FLOATS['mul'](constant, x), lambda: FLOATS['add'](x, constant),
        lambda: FLOATS['add'](x, any_float(depth - 1)), lambda: FLOATS['sub'](x, any_float(depth - 1)),
        lambda: FLOATS['pmin'](constant, x), lambda: FLOATS['pmax'](constant, x), lambda: FLOATS['pmin'](x, constant),
        lambda: FLOATS['pmin'](z3.FPVal(255, SINGLE), FLOATS['pmax'](z3.FPVal(0, SINGLE), x)),
        lambda: FLOATS['add'](FLOATS['pmin'](z3.FPVal(255, SINGLE), FLOATS['pmax'](z3.FPVal(0, SINGLE), x)), z3.FPVal(3 << 22, SINGLE)),
    ))()


def limits(count):
    """A random number that is limited several times, and changed after each time"""
    x = z3.SignExt(8, VARIABLES[3])
    for _ in range(count):
        low, high = sorted(random.randrange(-150, 150) for _ in range(2))
        x = random.choice((
            lambda: z3.If(x < low, low, x), lambda: z3.If(x > high, high, x), lambda: z3.If(x < low, low, z3.If(x > high, high, x)),
        ))() * random.choice((1, 1, 2, -1)) + random.randrange(-99, 99)
    return x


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
    yield 'settable', term & ~z3.BitVecVal(settable(term), size) == 0, true
    yield 'always_set', term & z3.BitVecVal(always_set(term), size) == always_set(term), true
    # The exact result, calculated with more bits
    kind, parts, more = term.decl().kind(), term.children(), 5 * size
    operation = {z3.Z3_OP_BADD: operator.add, z3.Z3_OP_BMUL: operator.mul, z3.Z3_OP_BSUB: operator.sub}.get(kind)
    if kind == z3.Z3_OP_BSHL and z3.is_bv_value(parts[1]) and parts[1].as_long() <= size:
        exact = z3.ZeroExt(size, parts[0]) * z3.BitVecVal(1 << parts[1].as_long(), 2 * size)
        yield 'exact_most', z3.ULE(exact, z3.BitVecVal(exact_most(term), 2 * size)), true
    if operation and len(parts) <= 4:
        for signed, extend in ((True, z3.SignExt), (False, z3.ZeroExt)):
            result = functools.reduce(operation, [extend(more - size, part) for part in parts])
            if signed:
                low, high = exact_span(term)
                yield 'exact_span', z3.And(low <= result, result <= high), true
            elif exact_most(term) is not None:
                yield 'exact_most', z3.ULE(result, z3.BitVecVal(exact_most(term), more)), true
            if fits(term, signed):
                yield 'fits', result, extend(more - size, term)
    for value in (0, 1, 5):
        yield 'add', add(term, z3.BitVecVal(value, size)), term + value
        yield 'multiply', multiply(z3.BitVecVal(value, size), term), term * value
    other, sign = widened(VARIABLES[2], size), term >> size - 1
    yield 'subtract', subtract(other ^ sign, sign), (other ^ sign) - sign
    yield 'subtract', subtract(term, other), term - other
    yield 'truth', truth(term), term != 0
    # These know the range of their results.
    for name, result, plain in (
            ('absolute', absolute(term), z3.If(term < 0, -term, term)),
            ('one_of', one_of(z3.If(term < other, term, other), min, term, other), z3.If(term < other, term, other)),
            ('one_of', one_of(z3.If(term > other, term, other), max, term, other), z3.If(term > other, term, other))):
        low, high = span(result)
        yield name, result, plain
        yield name, z3.And(low <= plain, plain <= high, z3.ULE(plain, z3.BitVecVal(most(result), size))), true


def mistakes():
    """Terms, and wrong extensions of them with a sign. The first ones are what
    former versions of extended() have made of them."""
    x, y, z = z3.BitVecs('x y z', 8)
    u, v = (z3.ZeroExt(1, small) for small in z3.BitVecs('u v', 7))
    wide = lambda *terms: [z3.SignExt(8, term) for term in terms]
    large = z3.BitVec('large', 16)
    yield z3.Extract(7, 0, large), large
    yield u + v, z3.Sum(wide(u, v))
    for flat in (False, True):
        shape = z3.simplify if flat else lambda term: term
        yield shape(x * y * z), z3.Product(wide(x, y, z))
        yield shape(x + y + z), z3.Sum(wide(x, y, z))
        yield shape(x * y), z3.Product(wide(x, y))
        yield shape(x * y + z), wide(x)[0] * wide(y)[0] + wide(z)[0]
        yield shape(x - y), wide(x)[0] - wide(y)[0]
        yield shape(z3.LShR(x, 1) * 2 + y), z3.LShR(wide(x)[0], 1) * 2 + wide(y)[0]


def check_mistakes():
    count = 0
    for term, wrong in mistakes():
        right, found = z3.SignExt(8, term), extended(term, 16, True)
        for claim, answer in ((right != wrong, z3.sat), (right != found, z3.unsat)):
            solver = z3.SolverFor('QF_BV')
            solver.add(claim)
            if solver.check() != answer:
                sys.exit(f'The extension of {term} is not {found}' if answer == z3.unsat else f'z3 believes that {wrong} is an extension of {term}')
        count += 1
    print(f'{count} wrong extensions are refused.')


def check_tables():
    """What symbolic.py finds at an unknown address is what is there, for all
    indexes."""
    x, y = (z3.ZeroExt(24, small) for small in VARIABLES[2:])
    entries, start, count = z3.BitVecs(' '.join(f'entry{i}' for i in range(1024)), 8), 1000, 0
    # An index, how many bytes are read, what is known about it, and how many bytes the table needs
    for index, size, assumed, needed in (
            (x, 1, [], 256), (x << 2, 4, [], 1024), (x & 60, 8, [], 68), (x & 60 | 3, 1, [], 64), (x + 7, 1, [], 263),
            ((x & 7) * 4 + (y & 1), 2, [], 31), (x, 1, [z3.ULT(x, 20)], 20), (x << 2, 4, [x == 7], 32), (x & 60, 4, [z3.ULT(x, 60)], 60)):
        for entries_given in (needed, needed - 1):
            machine = Machine(Module('(module)'))
            machine.write(start, entries[:entries_given])
            machine.assumed = assumed
            place = machine.place(index, start)
            try:
                found = machine.look_up(place, size)
            except ValueError:
                sys.exit(f'nobody knows what the table has at {index}')
            if entries_given < needed:
                if not machine.strange(machine.wanted):
                    sys.exit(f'nobody notices that the table for {index} is too small')
                continue
            if machine.strange(machine.wanted):
                sys.exit(f'the table for {index} is large enough')
            whole = lambda bytes: z3.Concat(z3.BitVecVal(0, 8), *bytes)
            result = whole([z3.Extract(8 * i + 7, 8 * i, x) for x, i in found])
            for numbers in itertools.product(range(256), range(2)):
                known = [*zip(VARIABLES[2:], (z3.BitVecVal(i, 8) for i in numbers))]
                here, at, bytes = (z3.simplify(z3.substitute(x, *known)) for x in (z3.And(*assumed), place, result))
                if z3.is_true(here) and not bytes.eq(z3.simplify(whole(entries[at.as_long() - start:][:size]))):
                    sys.exit(f'wrong numbers from the table for {index} with {numbers}')
            count += 1
    for index in (x * y, (x << 5) + y, x << 9):
        machine = Machine(Module('(module)'))
        machine.write(start, entries)
        try:
            machine.look_up(machine.place(index, start), 1)
        except ValueError:
            continue
        if not machine.strange(machine.wanted):
            sys.exit(f'the table for {index} should be too small')
    print(f'{count} kinds of tables give what is in them.')


def check_choices():
    """A select is only one of its two values if what a proof assumes decides it,
    or if there is no difference. It's no problem if that is about long sums."""
    x, yes, no, most = *z3.BitVecs('x yes no', 32), z3.BitVecVal(100, 32)
    long = z3.Sum([z3.ZeroExt(17, part) for part in z3.BitVecs(' '.join(f'w{i}' for i in range(10)), 15)])
    small = lambda x: [x >= 1, x <= most]
    for a, b, condition, assumed, one in (
            (yes, no, x > most, small(x), no), (yes, no, x >= 1, small(x), yes), (yes, no, x != 0, small(x), yes),
            (yes, no, x > 99, small(x), None), (yes, no, x != 5, small(x), None), (yes, no, x > most, [], None),
            (x, most, most > x, small(x), x), (most, x, most <= x, small(x), x), (x, most, most > x, [x <= 101], None),
            (long, most, most > long, small(long), long), (long, most, most > long, [long <= 101], None)):
        machine = Machine(Module('(module)'))
        machine.assumed = assumed
        found = machine.selected(a, b, flag(condition, 32), 'i32')
        if (found.eq(a) or found.eq(b)) if one is None else not found.eq(one):
            sys.exit(f'{condition} chooses {found} if {assumed}')
        solver = z3.SolverFor('QF_BV')
        solver.add(*assumed, found != z3.If(condition, a, b))
        if solver.check() != z3.unsat:
            sys.exit(f'{found} is not what {condition} chooses')


def meant(term):
    """Whether numbers are where reals.py expects them. Some are not clear.
    Unknown numbers for inputs have a value, so only errors remain."""
    meanings = Meaning()
    for signed in (False, True) if z3.is_bv(term) else (None,):
        try:
            found = meanings.of(term, signed) if z3.is_bv(term) else meanings.number(term)
        except Unclear:
            continue
        for _ in range(4):
            number = lambda x, sign: x.as_signed_long() if sign else x.as_long()
            values = [(x, z3.BitVecVal(random.choice((0, -1, 1 << x.size() - 1, random.getrandbits(x.size()))), x.size())) for x in VARIABLES]
            actual = z3.simplify(z3.substitute(term, *values))
            actual = number(actual, signed) if z3.is_bv(term) else float_value(actual)
            inputs = {}
            for x, value in values:
                for sign in (False, True):
                    if (x.get_id(), sign) in meanings.sums:
                        meaning = meanings.sums[x.get_id(), sign][1]
                        [((name,), factor)] = meaning.parts.items()
                        inputs[name] = (number(value, sign) - meaning.start) / factor
            low = high = found.start
            for names, factor in found.parts.items():
                known = all(name in inputs for name in names)
                part = factor * math.prod(inputs[name] for name in names) if known else 0
                low, high = low + part - (not known) * abs(factor), high + part + (not known) * abs(factor)
            low, high = (max(min(x, found.cut[1]), found.cut[0]) if found.cut else x for x in (low, high))
            if not low <= actual <= high or not found.range()[0] <= actual <= found.range()[1]:
                raise Wrong(f'{term} is {actual} for {values}, but reals.py says {float(low)} to {float(high)}, and {found.range()}')
        yield 'float' if signed is None else 'exact meaning' if low == high else 'meaning' if high - low < 1 << term.size() - 2 else 'vague meaning'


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
                raise Wrong(f'{name} is wrong for {term} with {solver.model()}: {result}')
            counts['too hard' if answer == z3.unknown else name] += 1
        counts.update(meant(term))
        counts.update(meant(any_float(random.choice((0, 1, 2, 3)))))
        term = limits(random.choice((1, 2, 3)))
        if [*meant(term)][-1:] != ['exact meaning']:
            raise Wrong(f'reals.py does not know what {term} means')
        counts['limits'] += 1
        # The lowest bits of a limited number are lost, and then it's limited again.
        low, high = sorted(random.randrange(-60, 60) for _ in range(2))
        term = term >> random.choice((1, 2, 5))
        term = z3.If(term < low, low, z3.If(term > high, high, term))
        if [*meant(term)][-1:] not in (['exact meaning'], ['meaning']):
            raise Wrong(f'reals.py does not know what {term} means')
    return counts


def main():
    check_mistakes()
    check_tables()
    check_choices()
    counts = collections.Counter()
    with multiprocessing.Pool(len(os.sched_getaffinity(0))) as pool:
        try:
            for result in pool.imap_unordered(checked, range(24)):
                counts += result
        except Wrong as reason:
            sys.exit(str(reason))
    print('Terms which are what their definition says:',
          ', '.join(f'{name} {count}' for name, count in sorted(counts.items())))


if __name__ == '__main__':
    main()
