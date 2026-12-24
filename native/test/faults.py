"""Statements that prove.py has to refuse, before it proves anything else, and
the reasons. This is the proof that it can tell right from wrong.

The functions are in faults.c. Fault 0 is always the right code, which has to be
accepted with the same formula. Some formulas are wrong instead."""
import z3
from formulas import ABOVE, IN, OUT, low8, samples, signed, whole

FAULTS = []
WRONG, STRAY, SILENT = 'is wrong for', 'which is no input', 'nothing says what'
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
