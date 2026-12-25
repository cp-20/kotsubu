"""Prove that results are near real numbers, for all inputs.

Definitions with cosines or square roots have no exact results, so formulas.py
says how far away from them a function may be. Here, a term of symbolic.py
stands for the number that it means: a sum of factors times unknown numbers,
each of them somewhere from -1 to 1. Some come from the inputs, and each step
that rounds adds one. The largest distance between two such sums is the sum of
the differences of their factors. This needs no solver.

A bit vector only means the exact result of a calculation if that is not too
large for it. The sums show that, too. Otherwise this refuses to say anything.

A product of two unknown numbers is an unknown number, too, which has both
names. So weights and samples can both be unknown. Such sums say too little about
their range, which is what Weighted is for. A quotient of two sums is no sum. If
a definition has one, it is an unknown number itself, see Share.

Floats have 24 bits, so each of their operations moves a number by at most half
of the last one.

terms.py checks this file with random terms and numbers.
"""
import fractions
import functools
import itertools
import math
import operator
import struct
import z3
from symbolic import constant, most, span

FINE = 1 << 80  # Real factors are rounded to multiples of 1 / FINE.


class Unclear(Exception):
    """Why nothing is known about a term"""


def root(x):
    """The square root of a fraction"""
    return fractions.Fraction(math.isqrt(int(x * FINE * FINE)), FINE)


def cosine(k, n):
    """cos(pi * k / n) for a power of two n, from the formula for half of an angle"""
    k %= 2 * n
    if k > n:
        k = 2 * n - k
    if 2 * k > n:
        return -cosine(n - k, n)
    if k == 0:
        return fractions.Fraction(1)
    if 2 * k == n:
        return fractions.Fraction(0)
    return root((1 + cosine(2 * k, n)) / 2)


def check_opposite(rows, inverse):
    """Whether two matrices belong to opposite calculations, except for the
    errors of factors which are no fractions"""
    columns = [*zip(*rows)]
    for i, row in enumerate(inverse):
        for k, column in enumerate(columns):
            if abs(sum(map(operator.mul, row, column)) - (i == k)) > fractions.Fraction(1, 1 << 60):
                raise Unclear('these factors don\'t belong to the opposite calculation')


# ---- Sums ----

NAMES = itertools.count()


class Sum:
    """start + factor * unknown + ... Each unknown number is from -1 to 1. Its
    name is a tuple, because it can be the product of two others. within is what
    else is known about the range of the sum. After all that, the number can be
    limited to the range in cut."""

    def __init__(self, start=0, parts=None, cut=None, within=None):
        self.start, self.parts, self.cut = fractions.Fraction(start), parts or {}, cut
        radius = sum(map(abs, self.parts.values()))
        low, high = self.start - radius, self.start + radius
        self.within = (max(low, within[0]), min(high, within[1])) if within else (low, high)

    def __add__(self, other):
        if not isinstance(other, Sum):
            other = Sum(other)
        if other.cut:
            self, other = other, self
        if self.cut and (other.parts or other.cut):
            raise Unclear('something is added to a limited number')
        parts = dict(self.parts)
        for name, factor in other.parts.items():
            parts[name] = parts.get(name, 0) + factor
        return Sum(self.start + other.start, parts, self.cut and tuple(x + other.start for x in self.cut),
                   tuple(map(operator.add, self.within, other.within)))

    def __mul__(self, factor):
        if factor == 0:
            return Sum()
        scaled = lambda ends: ends and tuple(sorted(x * factor for x in ends))
        return Sum(self.start * factor, {name: x * factor for name, x in self.parts.items()}, scaled(self.cut), scaled(self.within))

    def __sub__(self, other):
        return self + (other * -1 if isinstance(other, Sum) else -other)

    def times(self, other):
        """The product of two sums"""
        if self.cut or other.cut:
            raise Unclear('a limited number is multiplied')
        parts = {}
        for a, x in ((), self.start), *self.parts.items():
            for b, y in ((), other.start), *other.parts.items():
                name = tuple(sorted(a + b))
                if len(name) > 2:
                    raise Unclear('a product has three unknown numbers')
                parts[name] = parts.get(name, 0) + x * y
        ends = [x * y for x in self.within for y in other.within]
        return Sum(parts.pop(()), parts, within=(min(ends), max(ends)))

    def difference(self, other):
        """What has to be added to the other one, if that is the same for all
        inputs, or None"""
        rest = Sum(self.start, self.parts) - Sum(other.start, other.parts)
        return None if self.cut or other.cut or any(rest.parts.values()) else rest.start

    def limited(self, low=-math.inf, high=math.inf):
        """This, or the nearest number from low to high. If there is a limit
        already, the same happens to its ends."""
        least, largest = self.range()
        if low <= least and largest <= high:
            return self
        ends = self.cut or (-math.inf, math.inf)
        return Sum(self.start, self.parts, tuple(min(max(end, low), high) for end in ends), self.within)

    def range(self):
        """The least and the largest number"""
        return tuple(max(min(x, self.cut[1]), self.cut[0]) for x in self.within) if self.cut else self.within


def between(low, high, name=None):
    """An unknown number in this range"""
    low, high = fractions.Fraction(low), fractions.Fraction(high)
    return Sum((low + high) / 2, {(next(NAMES),) if name is None else name: (high - low) / 2} if high > low else {})


# ---- Terms ----

def factors_of(term):
    """The two factors of a product without extensions, in any order"""
    plain = [x.children()[0] if x.decl().kind() in (z3.Z3_OP_SIGN_EXT, z3.Z3_OP_ZERO_EXT) else x for x in term.children()]
    return tuple(sorted(x.get_id() for x in plain)) if len(plain) == 2 else None


def float_value(x):
    """A constant float as a fraction"""
    bits = constant(z3.simplify(z3.fpToIEEEBV(x)))
    if bits is None or bits >> 23 & 255 == 255:
        raise Unclear('a constant is not a finite number')
    return fractions.Fraction(struct.unpack('<f', struct.pack('<I', bits))[0])


def is_float(x):
    return abs(x) == math.inf or fractions.Fraction(struct.unpack('<f', struct.pack('<f', x))[0]) == x


def half_of_last_bit(x):
    """How far a number up to x is from the nearest float, at most"""
    if x >= 1 << 127:
        raise Unclear('a float can be infinite')
    if x < fractions.Fraction(1, 1 << 126):
        return fractions.Fraction(1, 1 << 150)
    size = x.numerator.bit_length() - x.denominator.bit_length()
    if x < fractions.Fraction(2) ** size:
        size -= 1
    return fractions.Fraction(2) ** (size - 24)


def divided(x):
    """The numbers of above * (factor / below), for floats from whole ones"""
    if x.decl().kind() == z3.Z3_OP_FPA_MUL:
        for a, b in (x.children()[1:], x.children()[:0:-1]):
            if b.decl().kind() == z3.Z3_OP_FPA_DIV and z3.is_fp_value(b.children()[1]):
                whole = [y.children()[1] for y in (a, b.children()[2]) if y.decl().kind() == z3.Z3_OP_FPA_TO_FP and
                         len(y.children()) == 2 and z3.is_bv(y.children()[1])]
                if len(whole) == 2:
                    return float_value(b.children()[1]), *whole
    return None


def positive_part(x):
    """What is limited to positive numbers here"""
    if x.decl().kind() == z3.Z3_OP_ITE and x.children()[0].decl().kind() == z3.Z3_OP_FPA_LT:
        (low, value), yes, no = x.children()[0].children(), *x.children()[1:]
        if z3.is_fp_value(low) and float_value(low) == 0 and yes.eq(value) and no.eq(low):
            return value
    return None


def flipped(term):
    """What has the opposite highest bit, and is the same otherwise"""
    def without(x):
        for a, b in (x.children(), x.children()[::-1]) if x.decl().kind() == z3.Z3_OP_BXOR and x.num_args() == 2 else ():
            if constant(b) == 1 << b.size() - 1:
                return a
        return None
    if term.decl().kind() == z3.Z3_OP_CONCAT and term.num_args() == 2:
        # Vectors are treated byte by byte.
        low, high = term.children()[1], without(term.children()[0])
        if high is not None and high.decl().kind() == low.decl().kind() == z3.Z3_OP_EXTRACT:
            whole = low.children()[0]
            if whole.eq(high.children()[0]) and high.params() == [term.size() - 1, low.size()] and low.params()[1] == 0 \
                    and whole.size() == term.size():
                return whole
    return without(term)


def zero_or(condition, yes, no):
    """x if this is x, or zero if x is zero"""
    if condition.decl().kind() == z3.Z3_OP_DISTINCT:
        yes, no = no, yes
    elif condition.decl().kind() != z3.Z3_OP_EQ:
        return None
    x, zero = condition.children()
    return no if constant(zero) == constant(yes) == 0 and smallest(x).eq(smallest(no)) else None


def summands(term):
    """The terms that make a sum or a difference, and how often each one is
    added. What is added and taken away again is not there."""
    counts, todo = {}, [(term, 1)]
    while todo:
        part, sign = todo.pop()
        kind = part.decl().kind()
        if kind in (z3.Z3_OP_BADD, z3.Z3_OP_BSUB):
            first, *others = part.children()
            todo += [(first, sign), *((x, sign if kind == z3.Z3_OP_BADD else -sign) for x in others)]
        else:
            counts.setdefault(part.get_id(), [part, 0])[1] += sign
    return [(part, count) for part, count in counts.values() if count]


def smallest(term):
    """A term that is the same number, without zeros above it"""
    while True:
        kind = term.decl().kind()
        if kind == z3.Z3_OP_ZERO_EXT or kind == z3.Z3_OP_EXTRACT and term.params()[1] == 0 and most(term.children()[0]) < 1 << term.size():
            term = term.children()[0]
        else:
            return term


def zeros_of(count, value):
    """How many of the lowest bits are certainly zero, if so many are known"""
    return (value & -value).bit_length() - 1 if value else count


class Meaning:
    """What terms mean. known has sums for some of the inputs, or for products
    of two of them, as pairs of a term and a sum. Such a product has to be large
    enough for each result: signed(a) * whole(b) with 32 bits, for example.
    learn() adds what a statement knows about sums and quotients. If one of them
    is given as `negative`, all of this is only about inputs where that sum is
    not positive."""

    def __init__(self, known=(), negative=None):
        self.terms = [term for term, _ in known]  # Keep them, because ids belong to living terms only.
        self.known = {factors_of(term) or term.get_id(): (term, meaning) for term, meaning in known}
        self.negative, self.sums, self.ranges, self.shares, self.certain = negative, {}, {}, {}, {}

    def learn(self, things):
        """Weighted sums and quotients"""
        for thing in things:
            if isinstance(thing, Weighted) and id(thing) not in self.ranges:
                whole = functools.reduce(operator.add, (self.of(weight).times(self.of(number)) for weight, number in thing.parts))
                low, high = thing.range(self)
                self.ranges[id(thing)] = thing, whole, (low, min(high, 0) if thing is self.negative else high)
            if isinstance(thing, Share) and id(thing) not in self.shares:
                self.shares[id(thing)] = thing, between(0, thing.limit)

    def of(self, term, signed=True):
        """The number that a term means"""
        meaning = self.congruent(term, signed)
        for _, whole, (low, high) in self.ranges.values():
            rest = meaning.difference(whole)
            if rest is not None:
                least, largest = meaning.within
                meaning = Sum(meaning.start, meaning.parts, within=(max(least, low + rest), min(largest, high + rest)))
        return self.fitting(meaning, term, signed)

    def fitting(self, meaning, term, signed):
        """The one of all congruent numbers that fits into the term"""
        size = 1 << term.size()
        low = -size // 2 if signed else 0
        meaning = meaning - (math.ceil(meaning.range()[0]) - low) // size * size
        # Whatever the sum allows, this is a whole number.
        least, largest = math.ceil(meaning.range()[0]), math.floor(meaning.range()[1])
        if not low <= least <= largest <= low + size - 1:
            raise Unclear(f'a number from {least} to {largest} may not fit into {term.size()} bits')
        return meaning

    def unknown(self, term, signed):
        return between(*(span(term) if signed else (0, most(term))))

    def congruent(self, term, signed):
        """A number that is the same as the term, or differs by a multiple of 2
        to the power of its size. signed says which one is preferred."""
        key = term.get_id(), signed
        if key not in self.sums:
            self.sums[key] = term, self.calculated(term, signed)
        return self.sums[key][1]

    def calculated(self, term, signed):
        kind, parts, size = term.decl().kind(), term.children(), term.size()
        if z3.is_bv_value(term):
            return Sum(term.as_signed_long() if signed else constant(term))
        if term.get_id() in self.known:
            return self.known[term.get_id()][1]
        if kind in (z3.Z3_OP_BADD, z3.Z3_OP_BSUB):
            return functools.reduce(operator.add, (self.congruent(part, signed) * count for part, count in summands(term)), Sum())
        if kind == z3.Z3_OP_BNEG:
            return self.congruent(parts[0], signed) * -1
        if kind == z3.Z3_OP_BMUL:
            numbers = [part for part in parts if z3.is_bv_value(part)]
            if len(numbers) >= len(parts) - 1:
                [other] = [part for part in parts if not z3.is_bv_value(part)] or [z3.BitVecVal(1, size)]
                return self.congruent(other, signed) * math.prod(number.as_signed_long() for number in numbers)
            return self.product(term, signed)
        if kind == z3.Z3_OP_BSHL and z3.is_bv_value(parts[1]):
            return self.congruent(parts[0], signed) * (1 << min(constant(parts[1]), size))
        if kind in (z3.Z3_OP_SIGN_EXT, z3.Z3_OP_ZERO_EXT):
            return self.of(parts[0], kind == z3.Z3_OP_SIGN_EXT)
        if kind == z3.Z3_OP_EXTRACT:
            return self.floor(self.congruent(parts[0], signed), parts[0], term.params()[1])
        if kind in (z3.Z3_OP_BASHR, z3.Z3_OP_BLSHR) and z3.is_bv_value(parts[1]):
            return self.floor(self.of(parts[0], kind == z3.Z3_OP_BASHR), parts[0], min(constant(parts[1]), size))
        if (opposite := flipped(term)) is not None:
            # The highest bit is worth as much as half of all numbers, with a sign or without one.
            return self.congruent(opposite, not signed) + (1 << size - 1)
        if kind == z3.Z3_OP_CONCAT and all(map(z3.is_bv_value, parts[1:])):
            # Constant bits below others
            low = size - parts[0].size()
            return self.congruent(parts[0], signed) * (1 << low) + constant(z3.simplify(z3.Extract(low - 1, 0, term)))
        if kind == z3.Z3_OP_FPA_TO_IEEE_BV:
            # From 2^23 to 2^24, floats are whole numbers, and their bits count them.
            meaning = self.number(parts[0])
            least, largest = meaning.range()
            if not 1 << 23 <= least <= largest < 1 << 24:
                raise Unclear(f'the bits of a float from {float(least)} to {float(largest)} are used as a number')
            return meaning - (1 << 23) + 0x4b000000
        if kind == z3.Z3_OP_ITE:
            return self.choice(term, signed)
        return self.unknown(term, signed)

    def choice(self, term, signed):
        condition, yes, no = term.children()
        if condition.decl().kind() == z3.Z3_OP_FPA_IS_NAN:
            self.number(condition.children()[0])  # If this is clear, it is a finite number.
            return self.congruent(no, signed)
        if (plain := zero_or(condition, yes, no)) is not None:
            return self.congruent(plain, signed)
        if limits := self.limits_of(term):
            value, low, high = limits
            return self.of(value).limited(low, high)
        a, b = condition.children() if condition.decl().kind() in (z3.Z3_OP_SLT, z3.Z3_OP_SGT) else (yes, yes)
        for number, limit in ((a, b), (b, a)):
            if z3.is_bv_value(limit) and {number.get_id(), limit.get_id()} == {yes.get_id(), no.get_id()}:
                # a > b chooses the larger one if it chooses a.
                larger = yes.eq(a) == (condition.decl().kind() == z3.Z3_OP_SGT)
                meaning, limit = self.of(number), limit.as_signed_long()
                return meaning.limited(low=limit) if larger else meaning.limited(high=limit)
        return self.unknown(term, signed)

    def lowest(self, term):
        """How many of the lowest bits are the same for all inputs, and their value"""
        key = term.get_id()
        if key not in self.certain:
            count, value = self.calculated_lowest(term)
            count = min(max(count, 0), term.size())
            self.certain[key] = term, (count, value & (1 << count) - 1)
        return self.certain[key][1]

    def calculated_lowest(self, term):
        kind, parts = term.decl().kind(), term.children()
        if z3.is_bv_value(term):
            return term.size(), constant(term)
        if kind in (z3.Z3_OP_BADD, z3.Z3_OP_BSUB, z3.Z3_OP_BNEG):
            known = [*map(self.lowest, parts)]
            first, *others = (value for _, value in known)
            total = -first if kind == z3.Z3_OP_BNEG else first + sum(others) if kind == z3.Z3_OP_BADD else first - sum(others)
            return min(count for count, _ in known), total
        if kind == z3.Z3_OP_BMUL:
            count, value = self.lowest(parts[0])
            for part in parts[1:]:
                more, other = self.lowest(part)
                count, value = min(count + zeros_of(more, other), more + zeros_of(count, value)), value * other
            return count, value
        if kind in (z3.Z3_OP_SIGN_EXT, z3.Z3_OP_ZERO_EXT):
            return self.lowest(parts[0])
        if kind == z3.Z3_OP_CONCAT:
            total = size = 0
            for part in parts[::-1]:
                count, value = self.lowest(part)
                total, size = total | value << size, size + count
                if count < part.size():
                    break
            return size, total
        if kind == z3.Z3_OP_EXTRACT or kind in (z3.Z3_OP_BSHL, z3.Z3_OP_BASHR, z3.Z3_OP_BLSHR) and z3.is_bv_value(parts[1]):
            (count, value), by = self.lowest(parts[0]), term.params()[1] if kind == z3.Z3_OP_EXTRACT else min(constant(parts[1]), term.size())
            return (count + by, value << by) if kind == z3.Z3_OP_BSHL else (count - by, value >> by)
        return 0, 0

    def floor(self, meaning, term, bits):
        """A whole number without its lowest bits. That is less by up to
        (2 ** bits - 1) / 2 ** bits if nothing is known about these."""
        if bits == 0:
            return meaning
        one = 1 << bits
        count, value = self.lowest(term)
        lost = Sum(-(value & one - 1)) if count >= bits else between(1 - one, 0)
        rest = (Sum(meaning.start, meaning.parts, within=meaning.within) + lost) * fractions.Fraction(1, one)
        # It doesn't matter whether a number is limited before or after this if the limits lose their lowest bits, too.
        cut = meaning.cut and tuple(end if abs(end) == math.inf else end // one for end in meaning.cut)
        return Sum(rest.start, rest.parts, cut, rest.within)

    @staticmethod
    def limits_of(term):
        """What clamp() of symbolic.py has limited, and to which range"""
        below, low, rest = term.children()
        if not (z3.is_bv_value(low) and rest.decl().kind() == z3.Z3_OP_ITE):
            return None
        above, high, value = rest.children()
        if not z3.is_bv_value(high):
            return None
        low, high = low.as_signed_long(), high.as_signed_long()
        return (value, low, high) if below.eq(value < low) and above.eq(value > high) and low <= high else None

    def product(self, term, signed):
        """Of several terms. If two of them are inputs, there may be a sum for it."""
        found = self.known.get(factors_of(term))
        if not found:
            try:
                return functools.reduce(Sum.times, [self.congruent(part, signed) for part in term.children()])
            except Unclear:
                return self.unknown(term, signed)
        exact, meaning = found
        kinds = {x.children()[0].get_id(): x.decl().kind() for x in exact.children()}
        for factor in term.children():
            kind = factor.decl().kind()
            # Only the lowest bits of a product don't depend on how its factors were extended.
            if kind in (z3.Z3_OP_SIGN_EXT, z3.Z3_OP_ZERO_EXT) and kinds[factor.children()[0].get_id()] != kind:
                return self.unknown(term, signed)
        return meaning

    # Floats

    def number(self, x):
        """What a float means"""
        key = x.get_id(), None
        if key not in self.sums:
            self.sums[key] = x, self.calculated_float(x)
        return self.sums[key][1]

    @staticmethod
    def rounded(exact):
        """The nearest float. If the number is limited to a range from one float
        to another, this does not leave it."""
        error = between(-1, 1) * half_of_last_bit(max(map(abs, exact.range())))
        if not exact.cut:
            return exact + error
        if not all(map(is_float, exact.cut)):
            raise Unclear('a limit is no float')
        return Sum(exact.start, {**exact.parts, **error.parts}, exact.cut, tuple(map(operator.add, exact.within, error.within)))

    def calculated_float(self, x):
        kind, parts = x.decl().kind(), x.children()
        if z3.is_fp_value(x):
            return Sum(float_value(x))
        if kind in (z3.Z3_OP_FPA_TO_FP, z3.Z3_OP_FPA_TO_FP_UNSIGNED) and z3.is_bv(parts[-1]) and len(parts) == 2:
            exact = self.of(parts[1], kind == z3.Z3_OP_FPA_TO_FP)
            return exact if max(map(abs, exact.range())) <= 1 << 24 else self.rounded(exact)
        if kind in (z3.Z3_OP_FPA_ADD, z3.Z3_OP_FPA_SUB):
            a, b = map(self.number, parts[1:])
            return self.rounded(a + b if kind == z3.Z3_OP_FPA_ADD else a - b)
        if kind == z3.Z3_OP_FPA_MUL:
            for a, b in (parts[1:], parts[:0:-1]):
                if z3.is_fp_value(b):
                    return self.rounded(self.number(a) * float_value(b))
            if found := divided(x):
                return self.quotient(*found)
        if kind == z3.Z3_OP_ITE and parts[0].decl().kind() == z3.Z3_OP_FPA_LT:
            return self.limited_float(*parts)
        raise Unclear(f'nothing is known about {x.decl().name()}')

    def quotient(self, factor, above, below, limit=None):
        """above * (factor / below), for floats from whole numbers. If a limit is
        given, the result is limited to a range from zero to there. Each of four
        operations rounds by up to 2 ** -24 of its result."""
        above, below = self.of(above), self.of(below)
        for share, unknown in self.shares.values():
            if share.factor == factor and (share.sure if limit is None else share.limit == limit) and \
                    above.difference(self.of(share.above.term)) == 0 and below.difference(self.of(share.below.term)) == 0:
                error = share.limit * fractions.Fraction(5, 1 << 24) + fractions.Fraction(1, 1 << 100)
                return (unknown if above.range()[1] > 0 else Sum(0)) + between(-error, error)
        raise Unclear('nothing is known about a quotient')

    def limited_float(self, condition, yes, no):
        """The larger or the smaller one of a number and a constant"""
        a, b = condition.children()
        for number, limit in ((a, b), (b, a)):
            if not z3.is_fp_value(limit) or {number.get_id(), limit.get_id()} != {yes.get_id(), no.get_id()}:
                continue
            value = float_value(limit)
            # a < b chooses the larger one if it chooses b.
            larger = yes.eq(b)
            if not larger and (positive := positive_part(number)) is not None and (found := divided(positive)):
                return self.quotient(*found, value).limited(0, value)
            meaning = self.number(number)
            return meaning.limited(low=value) if larger else meaning.limited(high=value)
        raise Unclear('nothing is known about a choice between two floats')


# ---- Statements ----

class Plain:
    """A term, which means a number with a sign"""

    def __init__(self, term):
        self.term = term

    def things(self):
        """This, and what it consists of"""
        return [self]

    def terms(self):
        return [self.term]

    def meaning(self, meanings):
        return meanings.of(self.term)

    def value(self, numbers):
        """For numbers instead of the terms, in their order"""
        [x], size = numbers, self.term.size()
        return x - (x >> size - 1 << size)

    def claims(self):
        """What has to be true for all inputs"""
        return []


class Weighted(Plain):
    """A sum of weights times numbers, which are pairs of terms with 32 bits.
    The absolute values of the weights have a sum up to `heaviest`. This says how
    large the total can be. The number of weights does not."""

    def __init__(self, parts, heaviest):
        self.parts, self.heaviest = [*parts], heaviest
        super().__init__(functools.reduce(operator.add, (weight * number for weight, number in self.parts)))

    def sorted(self):
        """The parts by their weights. Then many sums have the same claims."""
        return sorted(self.parts, key=lambda pair: pair[0].get_id())

    def claims(self):
        wide = [z3.SignExt(16, weight) for weight, _ in self.sorted()]
        return [z3.Sum([z3.If(x < 0, -x, x) for x in wide]) <= self.heaviest]

    def is_positive(self):
        return z3.Sum([weight * number for weight, number in self.sorted()]) > 0

    def range(self, meanings):
        weights, numbers = ([meanings.of(pair[i]).range() for pair in self.parts] for i in (0, 1))
        low, high = min(0, *(low for low, _ in numbers)), max(0, *(high for _, high in numbers))
        if any(least < 0 for least, _ in weights):
            low, high = -max(-low, high), max(-low, high)
        return self.heaviest * low, self.heaviest * high


class Share:
    """factor * above / below, for two weighted sums, after limiting that to the
    range from 0 to `limit`. below has to be positive."""

    def __init__(self, factor, above, below, limit):
        self.factor, self.above, self.below, self.limit = factor, above, below, limit
        self.sure = False

    def things(self):
        return [self.above, self.below, self]

    def terms(self):
        return [self.above.term, self.below.term]

    def meaning(self, meanings):
        return meanings.shares[id(self)][1]

    def value(self, numbers):
        above, below = self.above.value(numbers[:1]), self.below.value(numbers[1:])
        return min(max(fractions.Fraction(self.factor * above, below), 0), self.limit)

    def claims(self):
        return [*self.above.claims(), *self.below.claims()]

    def limits(self):
        """If these are true, the quotient is always in this range. Each number
        above is small enough for the one below with the same weight."""
        pairs = [*zip(self.above.parts, self.below.parts)]
        if len(self.above.parts) != len(self.below.parts) or not all(a[0].eq(b[0]) for a, b in pairs):
            return [z3.BoolVal(False)]
        # Smaller factors are simpler for the solver.
        shared = math.gcd(self.factor, self.limit)
        wide = lambda x, factor: z3.SignExt(32, x) * (factor // shared) if factor > shared else z3.SignExt(32, x)
        return [claim for (weight, above), (_, below) in pairs
                for claim in (weight >= 0, z3.And(above >= 0, below >= 0, wide(above, self.factor) <= wide(below, self.limit)))]


class Real:
    """A sum of terms or other things, times real factors"""

    def __init__(self, parts, start=0):
        self.parts = [(fractions.Fraction(factor), Plain(x) if z3.is_expr(x) else x) for factor, x in parts]
        self.start = start

    def things(self):
        return [thing for _, part in self.parts for thing in part.things()]

    def terms(self):
        return [term for _, part in self.parts for term in part.terms()]

    def meaning(self, meanings):
        return functools.reduce(operator.add, (part.meaning(meanings) * factor for factor, part in self.parts), Sum(self.start))

    def value(self, numbers):
        numbers, total = iter(numbers), self.start
        for factor, part in self.parts:
            total += factor * part.value([next(numbers) for _ in part.terms()])
        return total


class Near:
    """A result which is at most `error` away from a real number after that was
    limited to a range. If there is another statement `where`, this one is only
    about inputs for which the result of that is not zero."""

    def __init__(self, result, exact, error, low=0, high=255, where=None):
        self.result, self.exact, self.error = result, exact, fractions.Fraction(error)
        self.low, self.high, self.where = low, high, where

    def largest_error(self, meanings, certain):
        """For all inputs. certain() finds out whether a condition is always
        true. Limiting two numbers to the same range brings them closer to each
        other, or leaves them where they are."""
        things = self.exact.things()
        for thing in things:
            if not all(map(certain, thing.claims())):
                raise Unclear('some weights can be too large')
            if isinstance(thing, Share):
                thing.sure = all(map(certain, thing.limits()))
                if not self.hides(thing.below, certain) and not certain(thing.below.is_positive()):
                    raise Unclear('something can be divided by zero')
        meanings.learn(things)
        found = meanings.of(self.visible(certain), self.low < 0)
        names = {(name,) for product in found.parts for name in product}
        for share, unknown in meanings.shares.values():
            if not any(share is thing for thing in things) and unknown.parts.keys() & names:
                raise Unclear('the result has another quotient')
        least, largest = found.range()
        if found.cut and not found.cut[0] <= self.low <= self.high <= found.cut[1] or \
                not self.low <= math.ceil(least) <= math.floor(largest) <= self.high:
            raise Unclear(f'the result can be from {float(least):.1f} to {float(largest):.1f}')
        least, largest = (Sum(found.start, found.parts, within=found.within) - self.exact.meaning(meanings)).range()
        return max(-least, largest)

    def visible(self, certain):
        """The result if the other one is not zero"""
        result = self.result
        while self.where is not None and result.decl().kind() == z3.Z3_OP_ITE:
            condition, yes, no = result.children()
            if certain(z3.Implies(self.where.result != 0, z3.Not(condition))):
                result = no
            elif certain(z3.Implies(self.where.result != 0, condition)):
                result = yes
            else:
                break
        return result

    def hides(self, below, certain):
        """Whether the other result is zero if this sum is not positive"""
        things = self.where.exact.things() if self.where else []
        if not things or not all(certain(claim) for thing in things for claim in thing.claims()):
            return False
        meanings = Meaning(negative=below)
        meanings.learn(things)
        return math.floor(meanings.of(self.where.result, False).range()[1]) == 0

    def terms(self):
        return [self.result, *self.exact.terms(), *([] if self.where is None else [self.where.result])]

    def error_for(self, numbers):
        """For numbers instead of the terms, in the order of terms()"""
        result, *others = numbers
        if self.where is not None and others.pop() == 0:
            return 0
        if self.low < 0:
            result = Plain(self.result).value([result])
        return abs(result - min(max(self.exact.value(others), self.low), self.high))


class Assumption:
    """Sums of inputs, or of products of two of them, that have limits: each row
    has the factors for all terms, and `most` is the largest distance from zero.
    inverse gives the terms back, so that the sums can stand for them."""

    def __init__(self, terms, rows, inverse, most):
        rows, inverse = ([[fractions.Fraction(round(x * FINE), FINE) for x in row] for row in matrix] for matrix in (rows, inverse))
        check_opposite(rows, inverse)
        self.sums = [Real(zip(row, terms)) for row in rows]
        self.most, self.known = most, []
        names = [(next(NAMES),) for _ in rows]
        for term, row in zip(terms, inverse):
            # The factors have errors, but these are far too small for 100 terms with 32 bits to show them.
            tiny = between(fractions.Fraction(-1, 1 << 20), fractions.Fraction(1, 1 << 20))
            self.known.append((term, Sum(0, {name: x * most for name, x in zip(names, row)}) + tiny))

    def terms(self):
        return self.sums[0].terms()

    def holds(self, numbers):
        return all(abs(x.value(numbers)) <= self.most for x in self.sums)
