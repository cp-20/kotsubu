"""Statements that prove.py has to refuse, before it proves anything else, and
the reasons. This is the proof that it can tell right from wrong.

The functions are in faults.c. Fault 0 is always the right code, which has to be
accepted with the same formula. Some formulas are wrong instead."""
import fractions
import z3
from formulas import ABOVE, CLOSE, IN, OUT, chosen, low8, mean_color, samples, signed, whole
from reals import Assumption, Near, Real, Weighted, cosine

FAULTS = []
WRONG, STRAY, SILENT = 'is wrong for', 'which is no input', 'nothing says what'
FAR, LARGE = 'can be wrong by', 'may not fit'
# Functions with a way that no proof goes
UNSEEN = {'rare_size'}


def fault(*reasons):
    """Cases with the reasons why they are refused, or None"""
    def add(f):
        FAULTS.extend((reason, (f'{getattr(f, "title", f.__name__)}{tuple(case)}', 'FAULTS', f, case)) for *case, reason in reasons)
        return f
    return add


@fault((3, 0, None), (9, 0, None), (5, 1, None), (6, 1, WRONG), (4, 2, SILENT), (4, 3, STRAY), (4, 4, STRAY))
def running_sum(execute, n, wrong):
    """With 5 pixels, there is no difference between fault 1 and the right code."""
    def prepare(m):
        m.samples = samples(m, 'x', IN, 4 * n)
        m.margin(IN + 4 * n, 15)
        return IN, OUT, n, wrong
    for m in execute(prepare):
        out = m.read(OUT, 4 * n)
        for i, x in enumerate(out):
            yield x, m.samples[i] + out[i - 4] if i >= 4 else m.samples[i]


@fault((0, None), (1, WRONG), (2, WRONG), (3, WRONG))
def scaled(execute, wrong):
    def prepare(m):
        m.pairs = [*zip(samples(m, 'x', IN, 8), samples(m, 'k', ABOVE, 8))]
        m.margin(IN + 8, 8)
        m.margin(ABOVE + 8, 8)
        return IN, ABOVE, OUT, wrong
    for m in execute(prepare):
        for (x, k), result in zip(m.pairs, m.read(OUT, 8)):
            yield whole(result), z3.UDiv(whole(x) * whole(k) + 127, z3.BitVecVal(255, 32))


@fault((0, None), (1, WRONG), (2, WRONG))
def averages(execute, wrong):
    def prepare(m):
        m.samples = samples(m, 'x', IN, 16)
        return IN, OUT, wrong
    for m in execute(prepare):
        for i, result in enumerate(m.read(OUT, 4)):
            yield result, low8(z3.LShR(sum(map(whole, m.samples[4 * i:4 * i + 4])) + 2, 2))


@fault((0, None), (1, WRONG), (2, WRONG), (3, WRONG))
def extension(execute, wrong):
    def prepare(m):
        m.numbers = samples(m, 'x', IN, 3, 32)
        return IN, OUT, wrong
    for m in execute(prepare):
        a, b, c = m.numbers
        product = signed(low8(a)) * signed(low8(b)) * signed(low8(c))
        # z3 makes one node of these three factors.
        yield m.read(OUT, 1, 32)[0], a if wrong == 1 else z3.simplify(product) if wrong == 3 else (a & 127) + (b & 127)


@fault((0, None), (1, WRONG), (2, WRONG))
def larger(execute, wrong):
    def prepare(m):
        m.numbers = samples(m, 'x', IN, 2, 32)
        return IN, wrong
    for m in execute(prepare):
        a, b = m.numbers
        yield m.returned, z3.If(a > b, a, b)


@fault((0, None), (1, FAR), (2, FAR), (3, LARGE))
def turned(execute, wrong):
    """For reals.py"""
    def prepare(m):
        m.numbers = samples(m, 'x', IN, 8, 16, used=11)
        return IN, OUT, wrong
    for m in execute(prepare):
        for i, result in enumerate(m.read(OUT, 4)):
            a, b = m.numbers[2 * i:2 * i + 2]
            yield Near(result, Real([(cosine(1, 8), a), (cosine(3, 8), b)], 128), .6)


@fault((0, None), (1, FAR), (2, 'nothing is known about a quotient'), (3, WRONG), (4, 'some weights can be too large'),
       (5, 'something can be divided by zero'), (6, 'the result can be from'), (7, 'the result has another quotient'))
def blended(execute, wrong):
    """Quotients of sums. From 4 on, the formula is wrong instead of the code. 7:
    pixels without alpha have a color, as in 3, and one statement is about them,
    too. But they have no quotient."""
    def prepare(m):
        m.pixels = [samples(m, f'x{i}_', IN + 4 * i, 4) for i in range(4)]
        return IN, OUT, 3 if wrong == 7 else wrong
    for m in execute(prepare):
        out = m.read(OUT, 4)
        alphas = Weighted([(whole(p[3]), z3.BitVecVal(255, 32)) for p in m.pixels], 4 * 255 - (wrong == 4))
        alpha = Near(out[3], Real([(fractions.Fraction(1, 4 * 255), alphas)]), CLOSE, high=254 if wrong == 6 else 255)
        for statement in mean_color(out, alpha, [Weighted([(whole(p[3]), whole(p[c])) for p in m.pixels], 4 * 255) for c in range(3)], alphas):
            if wrong == 5 and isinstance(statement, Near):
                statement.where = None
            if wrong != 7 or isinstance(statement, Near):
                yield statement
        if wrong == 7:
            yield Near(out[0], Real([], 128), 128)


@fault((0, None), (1, LARGE), (2, 'an example is not what the proof assumes'), (3, 'nobody says which numbers are examples'))
def sums_with_limits(execute, wrong):
    """These numbers only fit because their sums and differences are small."""
    def prepare(m):
        a, b = m.numbers = samples(m, 'x', IN, 2, 16)
        rows = [[1, 1], [1, -1]]
        m.assumptions = [Assumption([a, b], rows, [[fractions.Fraction(x, 2) for x in row] for row in rows], 1 << (15 if wrong == 1 else 14))]
        if wrong != 3:
            m.choose = lambda: dict(zip(('x0', 'x1'), (12345, 6789) if wrong == 2 else (1234, 65536 - 5678)))
        return IN, OUT
    for m in execute(prepare):
        a, b = m.numbers
        yield Near(m.read(OUT, 1, 16)[0], Real([(1, a), (1, b)]), 0, -1 << 14, 1 << 14)
sums_with_limits.__name__ = 'one_sum'


@fault((0, None), (1, 'the result can be from'))
def limited_twice(execute, large):
    """The first limit only does nothing if both numbers are small."""
    def prepare(m):
        m.a, m.b = (samples(m, name, start, 4, 16, used=0 if large else 15) for name, start in (('a', IN), ('b', ABOVE)))
        return IN, ABOVE, OUT
    for m in execute(prepare):
        for result, a, b in zip(m.read(OUT, 4, 16), m.a, m.b):
            yield Near(result, Real([(1, a), (1, b)], 10000), 0, low=-32768, high=32767)


@fault(*((kind, wrong, WRONG if wrong else None) for kind in range(4) for wrong in (0, 1)))
def relaxed(execute, kind, wrong):
    """The formulas are what x86 does, also for operands with a fault."""
    def prepare(m):
        m.a, m.b, m.c = (samples(m, name, IN + 16 * i, 16 if kind == 0 or kind == 3 else 8, 8 if kind == 0 or kind == 3 else 16)
                         for i, name in enumerate('abc'))
        return IN, OUT, kind, wrong
    for m in execute(prepare):
        if kind == 0:
            places = [y & (31 if wrong else 0x8f) for y in m.b]
            yield from ((x, z3.If(y < 0, 0, chosen(y & 15, m.a))) for x, y in zip(m.read(OUT, 16), places))
        elif kind == 1:
            yield from ((x, z3.Extract(15, 0, signed(a) * signed(b if wrong else b | 1) + (1 << 14) >> 15)) for x, a, b in zip(m.read(OUT, 8, 16), m.a, m.b))
        elif kind == 2:
            masks = [z3.If(b > c, z3.BitVecVal(-1, 16), z3.BitVecVal(0, 16)) if not wrong else c for b, c in zip(m.b, m.c)]
            yield from ((x, a & y | b & ~y) for x, a, b, y in zip(m.read(OUT, 8, 16), m.a, m.b, masks))
        else:
            small = [z3.If(z3.UGT(y, 128), z3.BitVecVal(128, 8), y) if wrong else y & 127 for y in m.b]
            products = [signed(x) * whole(y) for x, y in zip(m.a, small)]
            yield from ((x, z3.Extract(15, 0, a + b)) for x, a, b in zip(m.read(OUT, 8, 16), products[::2], products[1::2]))


@fault((3, None), (31, WRONG))
def relaxed_cast(execute, power):
    """For 2^31, x86 has another result than trunc_sat."""
    def prepare(m):
        m.write(IN, [z3.BitVecVal(127 + power << 23, 32)] * 4, 32)
        return IN, OUT
    for m in execute(prepare):
        yield from ((x, z3.BitVecVal(1 << power, 32)) for x in m.read(OUT, 4, 32))


@fault((WRONG,))
def relaxed_twice(execute):
    """A CPU may do something else each time."""
    def prepare(m):
        samples(m, 'x', IN, 32)
        return IN, OUT
    for m in execute(prepare):
        yield from ((x, z3.BitVecVal(0, 8)) for x in m.read(OUT, 16))


@fault((1, STRAY))
def state(execute, wrong):
    def prepare(m):
        m.numbers = samples(m, 'x', IN, 1, 32)
        return IN, wrong
    for m in execute(prepare):
        yield m.returned, m.numbers[0]


@fault((None,))
def rare_size(execute):
    def prepare(m):
        m.numbers = samples(m, 'x', IN, 1, 32)
        return IN, 1
    for m in execute(prepare):
        yield m.returned, m.numbers[0]


# ---- Wrong formulas for right functions ----

def right_average(f):
    """A run of averages() without a fault. f gets four samples and the result
    that belongs to them."""
    def g(execute, *case):
        def prepare(m):
            m.samples = samples(m, 'x', IN, 16)
            return IN, OUT, 0
        for m in execute(prepare):
            yield from f([m.samples[4 * i:4 * i + 4] for i in range(4)], m.read(OUT, 4), *case)
    g.title, g.__name__ = f.__name__, 'averages'
    return g


@fault((3, WRONG), (1, WRONG))
@right_average
def rounding(samples, out, half):
    yield from ((x, low8(z3.LShR(sum(map(whole, four)) + half, 2))) for four, x in zip(samples, out))


@fault((SILENT,))
@right_average
def one_is_missing(samples, out):
    yield from ((x, low8(z3.LShR(sum(map(whole, four)) + 2, 2))) for four, x in [*zip(samples, out)][:3])


@fault((SILENT,))
@right_average
def nothing_about_results(samples, out):
    yield whole(samples[0][0]) <= 255
    yield whole(out[0]) <= 255


@fault(('a formula has a result which nothing has proven before',))
@right_average
def circle(samples, out):
    yield from ((x, x) for x in out)


@fault((0, 'there are more ways'), (1, 'nothing was executed'))
def few_ways(execute, nothing):
    def prepare(m):
        m.numbers = samples(m, 'x', IN, 2, 32)
        return IN, 0
    for m in execute(prepare) if not nothing else ():
        yield m.returned, z3.If(m.numbers[0] > m.numbers[1], *m.numbers)
        break
few_ways.title, few_ways.__name__ = 'few_ways', 'larger'
