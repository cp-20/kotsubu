"""What the SIMD code has to compute, as plain formulas.

prove.py proves that the compiled functions of kernels.c do it, for all samples.
The solver finds each mistake in the code, but none in this file: a formula has
to say what the format prescribes.

Each function here is about the one with the same name in kernels.c, which calls
the code of the package. `prepare` puts unknown samples into memory, and returns
the arguments. After the run, the function yields pairs, a result and what it
should be, or conditions that have to be true.

Everything that a function writes needs a formula, or it is scratch(): it may
write there, but nobody looks at it. It may read inputs and margins only. These
are places behind the inputs which have to exist, whatever they contain.
"""
import z3

IN, ABOVE, MORE, OUT, LAST = 0x100000, 0x110000, 0x120000, 0x130000, 0x140000
PROOFS = []
# Ways through the code that no proof goes: the function, a part of the
# condition, and why nobody else goes there either
NEVER = [
    ('large_edges', '(i32.const 3)', 'A macroblock has 2 or 4 blocks in a row.'),
]


def proof(subject, *cases):
    """Run a function for each case. It gets what it needs to execute a
    function of the subject. It yields pairs of results and formulas, or
    conditions."""
    def add(f):
        PROOFS.extend((f'{f.__name__}{case or ""}'.replace(',)', ')'), subject, f, case) for case in cases or [()])
        return f
    return add


def samples(machine, name, address, count, bits=8, used=0, margin=0):
    """Unknown numbers in memory. used: they have less bits, with the sign.
    margin: how many bytes behind them the code may read, too."""
    values = [machine.unknown(f'{name}{i}', used or bits) for i in range(count)]
    if used:
        values = [z3.SignExt(bits - used, value) for value in values]
    machine.write(address, values, bits)
    machine.margin(address + count * bits // 8, margin)
    return values


def whole(x):
    """A sample as a number that has room for calculations"""
    return z3.ZeroExt(32 - x.size(), x) if z3.is_bv(x) else x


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


# Rows have so many bytes behind them which the reader may read and write, see
# SLACK in png-reader.c.
PNG_SLACK = 16


@proof('PNG', *((step, filter) for step in (3, 4) for filter in range(5)))
def png_row(execute, step, filter):
    """A row of RGB or RGBA with eight bits"""
    for w in range(10):
        def prepare(m):
            m.raw = samples(m, 'raw', IN, w * step, margin=PNG_SLACK)
            m.above = samples(m, 'above', ABOVE, 4 * w, margin=PNG_SLACK)
            m.scratch(OUT + 4 * w, PNG_SLACK)
            return IN, ABOVE, OUT, w, step, filter
        for m in execute(prepare):
            out = m.read(OUT, 4 * w)
            yield from zip(out, unfiltered(m.raw, m.above, step, filter, out))


@proof('PNG', (3,), (4,))
def png_two_rows(execute, step):
    for w in range(6):
        def prepare(m):
            stride = 1 + w * step
            m.rows = [samples(m, f'raw{i}_', IN + i * stride, w * step, margin=PNG_SLACK) for i in range(2)]
            m.above = samples(m, 'above', ABOVE, 4 * w, margin=PNG_SLACK)
            return IN, ABOVE, OUT, LAST, w, step
        for m in execute(prepare):
            first, second = m.read(OUT, 4 * w), m.read(LAST, 4 * w)
            yield from zip(first, unfiltered(m.rows[0], m.above, step, 4, first))
            yield from zip(second, unfiltered(m.rows[1], first, step, 4, second))


# ---- JPEG: jdcolor.c, jdsample.c and jidctint.c of libjpeg ----

def fixed(x):
    return int(x * 65536 + 0.5)


@proof('JPEG', (0,), (1,))
def jpeg_color(execute, gray):
    for n in range(18):
        def prepare(m):
            m.planes = [samples(m, name, at, n, margin=7) for name, at in (('y', IN), ('u', ABOVE), ('v', MORE))]
            return OUT, IN, 0 if gray else ABOVE, MORE, n
        for m in execute(prepare):
            out = m.read(OUT, 4 * n)
            for i, (y, u, v) in enumerate(zip(*(map(whole, plane) for plane in m.planes))):
                cb, cr, half = (0, 0, 0) if gray else (u - 128, v - 128, 1 << 15)
                yield out[4 * i], pixel(y + (fixed(1.772) * cb + half >> 16))
                yield out[4 * i + 1], pixel(y + (-fixed(0.34414) * cb - fixed(0.71414) * cr + half >> 16))
                yield out[4 * i + 2], pixel(y + (fixed(1.402) * cr + half >> 16))
                yield out[4 * i + 3], z3.BitVecVal(255, 8)


@proof('JPEG', *((wide, far, below) for wide in (0, 1) for far in (0, 1) for below in (0, 1) if wide or far))
def jpeg_enlarge(execute, wide, far, below):
    for n in (*range(18), 24, 25, 32, 33, 40):
        def prepare(m):
            m.near, m.far = samples(m, 'near', IN, n, margin=7), samples(m, 'far', ABOVE, n, margin=7)
            m.scratch(OUT + (n << wide), 16)
            # Room for sums, which the code also reads before it is full
            m.scratch(LAST, 2 * (n + 24))
            m.margin(LAST, 2 * (n + 24))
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


@proof('JPEG', (0, 0), (255, 255), (255, 0))
def jpeg_ink(execute, colors, blacks):
    """Files from Adobe have the light that remains, others have ink. color_row()
    turns YCCK into RGB, which libjpeg inverts to get CMY."""
    for n in range(10):
        def prepare(m):
            m.colors, m.black = samples(m, 'color', OUT, 4 * n), samples(m, 'black', IN, n, margin=3)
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
    for n in (*range(18), 24, 25, 32, 33, 40):
        def prepare(m):
            m.samples = samples(m, 'x', IN, n, margin=7)
            m.scratch(OUT + n, 7)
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


def differences(rows):
    """What the coefficients of a block add to its pixels. The numbers between the
    passes are stored with 16 bits, and those of all valid files fit there."""
    columns = [[short(x) for x in inverse([signed(x) for x in column])] for column in zip(*rows)]
    return [[x >> 3 for x in inverse([row[0] + 4, *row[1:]])] for row in zip(*columns)]


@proof('LOSSY')
def lossy_block(execute):
    def prepare(m):
        m.values, m.prediction = samples(m, 'c', IN, 16, 16), samples(m, 'p', ABOVE, 16)
        return IN, ABOVE, OUT
    any = signed(z3.BitVec('any', 16))
    yield any * 35468 >> 16, any * 17734 >> 15
    for m in execute(prepare):
        # Pairs of rows: 0 and 1, then 2 and 3
        rows = differences([m.values[8 * (y // 2) + y % 2:][:8:2] for y in range(4)])
        out = m.read(OUT, 16)
        yield from ((out[4 * x + y], pixel(rows[y][x] + whole(m.prediction[4 * x + y]))) for y in range(4) for x in range(4))


@proof('LOSSY', (0,), (1,))
def lossy_decoded(execute, constant):
    """The same in libwebp's decoder, where rows of pixels are 32 bytes apart"""
    def prepare(m):
        m.write(IN, [z3.BitVecVal(0, 16)] * 16, 16)
        m.values, m.pixels = samples(m, 'c', IN, 1 if constant else 16, 16), samples(m, 'p', OUT, 4 * 32)
        return IN, OUT, constant
    for m in execute(prepare):
        values = m.values + [z3.BitVecVal(0, 16)] * (16 - len(m.values))
        rows = differences([values[4 * y:][:4] for y in range(4)])
        for i, (after, before) in enumerate(zip(m.read(OUT, 4 * 32), m.pixels)):
            yield after, pixel(rows[i // 32][i % 32] + whole(before)) if i % 32 < 4 else before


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


@proof('LOSSY', *((color, mode, above, left) for color in (0, 1) for mode in range(4) for above in (0, 1) for left in (0, 1)))
def lossy_large(execute, color, mode, has_above, has_left):
    """Whole macroblocks, section 12.2: the average, TrueMotion, or a copy of
    what is above or to the left. At the edges of a picture, the encoder has 127
    or 129 there. Only the average ignores them, so the flags matter only for it."""
    size = 8 if color else 16
    def prepare(m):
        m.above, m.left = samples(m, 'above', IN, size), samples(m, 'left', ABOVE, size + 1)
        return IN, ABOVE, OUT, color, has_above, has_left, mode
    for m in execute(prepare):
        above, (corner, *left) = [*map(whole, m.above)], map(whole, m.left[::-1])
        edges = above * has_above + left * has_left
        average = z3.LShR(sum(edges) + len(edges) // 2, len(edges).bit_length() - 1) if edges else z3.BitVecVal(128, 32)
        out = m.read(OUT, size * size, 16)
        for y in range(size):
            for x in range(size):
                block, place = y // 4 * (size // 4) + x // 4, 4 * (x % 4) + y % 4
                yield whole(out[16 * block + place]), [average, whole(pixel(left[y] + above[x] - corner)), above[x], left[y]][mode]


# ---- Resizer ----

@proof('RESIZE')
def resize_half(execute):
    for n in (0, 4, 8, 12):
        def prepare(m):
            m.rows = samples(m, 'a', IN, 8 * n), samples(m, 'b', ABOVE, 8 * n)
            return IN, ABOVE, OUT, n
        for m in execute(prepare):
            for i, result in enumerate(m.read(OUT, 4 * n)):
                four = [whole(row[2 * i // 8 * 8 + i % 4 + k]) for row in m.rows for k in (0, 4)]
                yield result, low8(z3.LShR(sum(four) + 2, 2))
