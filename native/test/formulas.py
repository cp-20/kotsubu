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

Some formulas are only right for inputs that a file can lead to. relies() says
which code makes sure of that, and the proof fails when it changes.
"""
import fractions
import functools
import itertools
import operator
import random
import z3
from reals import Assumption, Near, Real, Share, Weighted, check_opposite, cosine, root
from symbolic import LANES, extended

IN, ABOVE, MORE, OUT, LAST = 0x100000, 0x110000, 0x120000, 0x130000, 0x140000
CLOSE = .5001  # How far a rounded number may be away: a tiny bit more than half, because factors or floats aren't exact
PROOFS = []
# Ways through the code that no proof goes: the functions, the way and its
# condition, where * is anything, and the reason. Whatever is behind them has no
# proof either.
PIXEL = 'A row has at least one pixel, and a pixel at least one byte.'
WEIGHT = 'At least one source pixel is below a new one.'
WHOLE = 'This only prepares numbers, or looks for the next rows. A few whole pictures go through it here, and thousands in resize.c and png.c.'
DAMAGED = 'There is no such filter. The file is damaged then, and nobody gets the pixels.'
PAIR = 'complete_rows waits until there is data and room for both rows of a pair.'
VECTORS = 'The compiler makes a loop with vectors for the last pixels, too, but there are never enough of them.'
GROUPS = 'Rows with less than one whole group of pixels go another way.'
REST = 'The compiler takes two of the last ones at a time, and there are at most three.'
NEVER = [
    ('direct_row sample_row hide_key place_row join_indices is_opaque copy_alpha', 'True: (i32.le_s * (i32.const 0))', PIXEL),
    ('paeth_rows average_rows chained_row table_row sample_pixels deep_pixels correct_row correct_deep_row half_opaque half_clear add_clear_row join_indices', 'False: (i32.gt_s * (i32.const 0))', PIXEL),
    ('sample_row', 'True: (i32.ne (local.get *) (i32.const 1))', 'A step has at least one byte.'),
    ('hide_key', 'True: (i32.lt_u (i32.add (local.get *) (i32.const 3)) *', 'Samples and pixels are in different buffers.'),
    ('decode_rows', 'True: (i32.gt_u * (i32.const 4))', DAMAGED),
    ('complete_rows', '*(call $decode_rows *', DAMAGED),
    ('complete_rows', 'True: (i32.load offset=28 *', 'An interlaced picture decodes equal rows like all others.'),
    ('decode_rows', 'True: (i32.lt_u (i32.sub (i32.load offset=1232 *', PAIR),
    ('decode_rows', 'True: (i32.eq (local.get *) (i32.const 7))', PAIR),
    ('repeats', 'True: (i32.eq * (i32.const 8192))', 'Nobody can look at 8192 equal rows here.'),
    ('repeats', 'True: (i32.ge_u (local.get *) (local.get *))', PIXEL),
    ('reader read_image_header plan_image start_rows read_rows read_image_data png_rows png_alpha', '*', WHOLE),
    ('resize_new resize_rows resize_frame resize_areas add_group area_pairs add_part shrink_new shrink_update shrink_areas', '*', WHOLE),
    ('row_kind', 'True: (i32.ge_u *', VECTORS),
    ('memcmp', '*', 'This is from the C library. It gets whole pixels, and compares single bytes only for others.'),
    ('jpeg_reduce', 'False: (v128.any_true *', 'jpeg_block goes the shorter way for blocks with few coefficients.'),
    ('copy_alpha', 'False: (i32.le_u (local.get *) (i32.const 16))', VECTORS),
    ('restore_groups restore_indices', 'False: (i32.gt_s (local.get *) (i32.const 0))', GROUPS),
    ('draw_indices', 'True: (i32.le_s (local.get *) (i32.const 0))', GROUPS),
    ('marks_join', 'False: (i32.gt_s (local.get *) (i32.const 0))', 'Nobody joins no rows.'),
    ('join_indices', 'True: (i32.gt_u *', 'All rows are in the plane.'),
    ('join_indices', 'False: (i32.le_u *', 'All rows are in the plane.'),
    ('place_row', 'False: (i32.ne * (i32.const 1))', 'Rows whose pixels stay next to each other are copied at once.'),
    ('average_canvas_row', 'True: (local.*', WEIGHT),
    ('average_canvas_row', 'False: (i32.gt_s *', WEIGHT),
    ('average_canvas_row', 'True: (i32.le_s *', PIXEL),
    ('large_edges large_errors', '*', 'A macroblock has 2 or 4 blocks in a row.'),
    ('lossy_visible', 'True: (i32.l?_s * (i32.const 0))', 'A macroblock has at least one pixel.'),
    ('add_many_columns', 'False: *', 'Two other functions are for one or two vectors.'),
    ('predict_tile whole_row halved_rows jpeg_levels put_row', 'False: (i32.gt_s (local.get *) (i32.const 0))', PIXEL),
    ('predict_tile less_green_all put_on_white pack_indexes', 'True: (i32.le_s (local.get *) (i32.const 0))', PIXEL),
    ('find_levels', 'True: (i32.eqz (local.get $1))', 'There is at least one block.'),
    ('complete_large', 'False: (local.tee * (i32.shr_u (i8x16.bitmask *', 'Only blocks with a large level get here.'),
    ('fold', 'True: (i32.eqz *', 'There are at least 16 vectors, because less bytes are added one by one.'),
    ('less_green_all add_bytes', 'True: (i32.* (local.tee * (i32.add (local.get *) (i32.const 2))) *', REST),
    ('put_row', 'False: (i32.eqz (local.*', 'At least 8 of 16 samples are behind the end of a row, so there is always a whole vector of them.'),
    ('put_row', 'True: (i32.ne (local.tee * (i32.add (local.get *) (i32.const 8))) *', 'There are at most 15 samples behind the end of a row, so there is one vector.'),
]


def proof(subject, *cases):
    """Run a function for each case. It gets what it needs to execute a
    function of the subject. It yields pairs of results and formulas, or
    conditions."""
    def add(f):
        PROOFS.extend((f'{f.__name__}{case or ""}'.replace(',)', ')'), subject, f, case) for case in cases or [()])
        return f
    return add


RELIES = []


def relies(file, text):
    """A proof is only useful as long as a file of the package has this text,
    whatever its spaces are."""
    def add(f):
        RELIES.append((f.__name__, file, text))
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


def used_later(results):
    """Results as the numbers that the code goes on with. So the solver sees that
    later results depend on nothing else."""
    return [extended(x, 32) for x in results]


def pixel(x):
    """The nearest value of a sample"""
    return z3.Extract(7, 0, z3.If(x < 0, 0, z3.If(x > 255, 255, x)))


def low8(x):
    return z3.Extract(7, 0, x)


def chosen(index, values):
    """An entry of a table. The last one belongs to all larger numbers, too."""
    result = values[-1]
    for i in range(len(values) - 1)[::-1]:
        result = z3.If(index == i, values[i], result)
    return result


def parts(x):
    """The bytes of a pixel, the lowest one first"""
    return [z3.Extract(i + 7, i, x) for i in range(0, x.size(), 8)]


# ---- PNG: https://www.w3.org/TR/png-3/ ----

GRAY, RGB, PALETTE, GRAY_ALPHA, RGBA = 0, 2, 3, 4, 6
CHANNELS = {GRAY: 1, RGB: 3, PALETTE: 1, GRAY_ALPHA: 2, RGBA: 4}
DEPTHS = {GRAY: (1, 2, 4, 8, 16), RGB: (8, 16), PALETTE: (1, 2, 4, 8), GRAY_ALPHA: (8, 16), RGBA: (8, 16)}
# Rows have so many bytes behind them which the reader may read and write
PNG_SLACK = 16
PNG_MORE = 100  # There can be more image data.
PNG_HEADER, PNG_COLORS, PNG_ALPHAS, PNG_LEVELS, PNG_DEEP_LEVELS = IN, IN + 0x100, IN + 0x800, IN + 0x1000, 0x150000
# Instead of all tables for a gamma and samples with 16 bits. Both parts of a sample
# show that the code takes the level at its place.
DEEP_LEVELS = {'gamma, low': lambda sample: sample & 255, 'gamma, high': lambda sample: sample >> 8}


def paeth(a, b, c):
    a, b, c = whole(a), whole(b), whole(c)
    distance = lambda x: z3.If(a + b - c - x < 0, x - (a + b - c), a + b - c - x)
    pa, pb, pc = distance(a), distance(b), distance(c)
    return z3.If(z3.And(pa <= pb, pa <= pc), a, z3.If(pb <= pc, b, c))


NONE, SUB, UP, AVERAGE, PAETH = range(5)
FILTERS = [
    lambda a, b, c: z3.BitVecVal(0, 32), lambda a, b, c: whole(a), lambda a, b, c: whole(b),
    lambda a, b, c: z3.LShR(whole(a) + whole(b), 1), paeth,
]


def unfiltered(raw, above, line, step, filter):
    """Section 9: the bytes of a row without their filter. Each one depends on
    those before it. So line, which has the results, is also what they need."""
    zero = z3.BitVecVal(0, 8)
    for i, x in enumerate(raw):
        left, corner = (line[i - step], above[i - step]) if i >= step else (zero, zero)
        yield x + low8(FILTERS[filter](left, above[i], corner))


def nearest_level(high, low):
    """Of 65535, as one of 255. Halves don't exist, because 257 is odd."""
    return low8(z3.UDiv(whole(z3.Concat(high, low)) + 128, z3.BitVecVal(257, 32)))


def png_pixel(type, depth, line, x, palette, hidden, levels):
    """Blue, green, red and alpha of a pixel, from the bytes of its row.
    Section 13.12: of 16 bits, this takes the nearest level with 8 bits.
    Section 11.3.2.1: pixels with the samples in tRNS are transparent. levels
    has the colors for a gamma, if there is one."""
    if depth < 8:
        # The first pixel is in the highest bits.
        low = 8 - depth - x * depth % 8
        samples = [z3.ZeroExt(8 - depth, z3.Extract(low + depth - 1, low, line[x * depth // 8]))]
        # All other bits of a sample in tRNS are ignored.
        same = [samples[0] == hidden[1] % 2 ** depth] if hidden and type == GRAY else []
    else:
        size, start = depth // 8, x * CHANNELS[type] * depth // 8
        samples = [line[start + c] if size == 1 else nearest_level(line[start + 2 * c], line[start + 2 * c + 1])
                   for c in range(CHANNELS[type])]
        same = [line[start + c * size + size - 1 - k] == hidden[2 * c + 1 - k]
                for c in range(CHANNELS[type]) for k in range(size)] if hidden and type != PALETTE else []
    if type == PALETTE:
        return parts(chosen(samples[0], palette))
    if depth < 8:
        samples = [samples[0] * (255 // (2 ** depth - 1))]
    colors = samples[2::-1] if type & RGB else samples[:1] * 3
    if callable(levels):
        colors = [low8(levels(whole(z3.Concat(*line[start + 2 * c:][:2])))) for c in ((2, 1, 0) if type & RGB else (0, 0, 0))]
    elif levels:
        colors = [chosen(color, levels) for color in colors]
    alpha = samples[-1] if type & GRAY_ALPHA else z3.If(z3.And(*same), z3.BitVecVal(0, 8), z3.BitVecVal(255, 8)) if same else z3.BitVecVal(255, 8)
    return [*colors, alpha]


def png_header(w, h, type, depth):
    return [*w.to_bytes(4, 'big'), *h.to_bytes(4, 'big'), depth, type, 0, 0, 0]


def png_cases():
    """The type, the depth, the number of the first row, its filter and those of
    the next ones, and special things. Filters only see bytes, so one type for
    each number of bytes per pixel shows all of them."""
    for type in DEPTHS:
        for depth in DEPTHS[type]:
            every = type in (RGB, RGBA) or (type, depth) in ((GRAY, 2), (GRAY, 16), (GRAY_ALPHA, 16))
            yield from ((type, depth, 1, (filter,), '') for filter in (range(5) if every else ()))
            yield from ((type, depth, 0, (filter,), '') for filter in ((UP, PAETH) if every else (NONE,)))
            # The results of a row are what is above the next one.
            yield type, depth, 1, (NONE, UP), ''
            if not type & GRAY_ALPHA:
                yield type, depth, 1, (NONE,), 'hidden'
    for type in (RGB, RGBA):
        # Two rows with the last filter are done at the same time.
        yield from ((type, 8, 1, filters, '') for filters in ((PAETH, PAETH), (PAETH,) * 3, (UP, PAETH), (PAETH, UP), (AVERAGE, AVERAGE), (AVERAGE, PAETH)))
        yield from ((type, 8, 0, (filter, filter), '') for filter in (PAETH, AVERAGE))
    # If only one of them is there, it waits for the other one.
    yield RGB, 8, 1, (PAETH,), 'waits'
    yield RGB, 8, 1, (PAETH, PAETH), 'hidden'
    # The samples of rows with even numbers are at another place.
    yield from ((type, depth, 0, (NONE,), 'hidden') for type, depth in ((GRAY, 8), (GRAY, 16), (RGB, 16)))
    # The compiler has a loop for 16 and more hidden pixels with one byte. All of
    # their ways are too many, so only three different samples are in these rows.
    yield from ((GRAY, depth, 1, (NONE,), 'repeated') for depth in (8, 16))
    # A gamma. The filters need the samples as they were then.
    yield from ((type, 8, 1, (filter,), 'gamma') for type in (RGB, RGBA) for filter in range(5))
    yield from ((type, 16, y, (NONE,), special) for type in (GRAY, RGB, GRAY_ALPHA, RGBA) for y, special in enumerate(DEEP_LEVELS))
    # The next row isn't there yet, or no row is missing.
    yield from ((RGB, 8, 1, filters, 'more') for filters in ((), (UP,)))
    yield RGB, 8, 1, (), ''
    # Through a ring of eight rows to the resizer, up to the last row. The last one
    # of the ring has the same filter as the next one, or as the one before it, too.
    yield RGB, 8, 504, (PAETH,) * 9, 'resized'
    yield RGBA, 8, 504, (UP,) + (PAETH,) * 8, 'resized'
    # Some of them can be the same as the one before.
    yield GRAY_ALPHA, 8, 504, (NONE, NONE, UP, SUB, SUB, UP, NONE, SUB, SUB), 'resized'
    # The last rows, some of which can be the same as the one before
    yield GRAY, 8, 510, (UP, NONE, NONE), 'resized'
    yield GRAY, 16, 511, (UP, NONE), 'resized'
    # The only one of a wide picture
    yield GRAY, 1, 0, (UP,), 'wide'
    # Less entries than an index can mean. Those without one are black.
    yield from ((PALETTE, depth, 1, (NONE,), 'few') for depth in DEPTHS[PALETTE])
    # Up to 16 colors have a faster way. The samples of rows have two places.
    yield from ((PALETTE, 8, y, (NONE,), 'ten') for y in (1, 2))


def png_widths(type, depth, filters, special):
    """The code repeats its steps for 4 pixels, 2 pixels, 16 or 32 bytes or one
    byte. For the filters with a chain, the compiler repeats them for four bytes."""
    count = len(filters)
    if special == 'hidden' and depth == 8 and type == RGB:
        return (1, 5) if count > 1 else (1, 2, 4, 5, 17)
    if special == 'wide':
        return 513,
    if (special, type, depth) == ('resized', GRAY, 8):
        # The data of rows is compared in groups of 64 and of four bytes.
        return 2, 7, 66
    if special or (type, depth) == (PALETTE, 8):
        # Each hidden pixel has several ways through the code.
        return (2,) if special[:5] in ('resiz', 'gamma', 'waits') else (16, 17) if special == 'repeated' or type == PALETTE and special else (1, 2)
    if depth < 8:
        return *range(1, 8 // depth + 2), 16 // depth + 1, *((8 * n // depth for n in range(4, 10)) if filters[0] in (SUB, AVERAGE, PAETH) else ())
    if count > 1:
        return 1, 2, 5
    if depth == 8 and type in (RGB, RGBA):
        return 1, 2, 3, 4, 5, 8, 9
    if depth == 16:
        return (1, 2, 3, 5) + (9, 28) * (type == GRAY)
    return 1, 2, 3, 128 // CHANNELS[type] // depth + 1


def png_colors(m, type, depth, special, level):
    """The palette of a file, and what is transparent. Returns how many entries
    the palette has."""
    m.palette, m.hidden = [], []
    if type != PALETTE:
        if special in ('hidden', 'repeated'):
            m.hidden = [0xff, 0xf0 | level] if depth < 8 else samples(m, 'hidden', PNG_ALPHAS, 2 * CHANNELS[type])
            m.write(PNG_ALPHAS, m.hidden)
        return 0
    entries = {'few': 2 ** depth * 2 // 3, 'ten': 10}.get(special, 2 ** depth)
    rgb = samples(m, 'palette', PNG_COLORS, 3 * entries)
    # tRNS has the alphas of some entries, or of all.
    m.hidden = samples(m, 'alpha', PNG_ALPHAS, entries - (special == 'few')) if special else []
    alphas = m.hidden + [z3.BitVecVal(255, 8)] * (entries - len(m.hidden))
    m.palette = [z3.Concat(alpha, *rgb[3 * i:3 * i + 3]) for i, alpha in enumerate(alphas)]
    m.palette += [z3.BitVecVal(0xff000000, 32)] * (2 ** depth - entries)
    return entries


def stored(pixels, size, step):
    """The bytes that the file has for a row of finished pixels. They begin with
    red, pixels in memory with blue."""
    return [pixels[4 * (k // step) + (2 - k % step) % 4] for k in range(size)]


@proof('PNG', *png_cases())
def png_rows(execute, type, depth, y, filters, special):
    """Pixels from the header, the palette and the decompressed rows of a file"""
    direct, channels = type in (RGB, RGBA) and depth == 8 and special != 'gamma', CHANNELS[type]
    step, count = max(channels * depth // 8, 1), len(filters)
    resized, ring = OUT + 0x8000, special in ('resized', 'wide')
    for w in png_widths(type, depth, filters, special):
        stride, size = 4 * w + ring * PNG_SLACK, (w * channels * depth + 7) // 8
        # The samples of rows with even numbers, and those with odd ones
        line = lambda y: ABOVE + y % 2 * (size + 1 + PNG_SLACK)
        # Hidden gray levels with few bits are numbers here, because the reader
        # looks them up in the table.
        for level in range(2 ** depth) if special == 'hidden' and type == GRAY and depth < 8 else (0,):
            def prepare(m):
                m.write(PNG_HEADER, png_header(w, 513 if special == 'resized' else y + count + (special in ('more', 'waits')), type, depth))
                entries = png_colors(m, type, depth, special, level)
                m.levels = samples(m, 'level', PNG_LEVELS, 256) if special == 'gamma' else DEEP_LEVELS.get(special)
                if special in DEEP_LEVELS:
                    m.table(PNG_DEEP_LEVELS, 1 << 16, m.levels)
                m.raw = []
                for i, filter in enumerate(filters):
                    m.write(MORE + i * (size + 1), [filter])
                    m.raw.append(samples(m, f'raw{i}_', MORE + i * (size + 1) + 1, size))
                    if special == 'repeated':
                        m.raw[i] = [m.raw[i][x % (3 * step)] for x in range(size)]
                        m.write(MORE + i * (size + 1) + 1, m.raw[i])
                m.margin(MORE + count * (size + 1), PNG_SLACK)
                # What is above the first row
                m.above = [z3.BitVecVal(0, 8)] * size
                if y and direct:
                    m.above = stored(samples(m, 'above', OUT + ((y - 1) % 8 if ring else y - 1) * stride, 4 * w), size, step)
                elif y:
                    m.above = samples(m, 'above', line(y - 1), size)
                if y and ring and not direct:
                    # If the next row is the same, the resizer gets this one again.
                    m.write(OUT + (y - 1) % 8 * stride, [part for x in range(w) for part in png_pixel(type, depth, m.above, x, m.palette, m.hidden, m.levels)])
                if direct:
                    # Behind a row, this is what the next ones contain so far.
                    m.margin(OUT, (8 if ring else y + count) * stride + PNG_SLACK)
                # What the reader asks for, and what it may leave behind rows
                m.scratch(LAST, 0xa000)
                for k in (0, 1) if not direct else ():
                    # The row above the first one is only zeros. Of many rows, the last two remain.
                    used = size if not ring and (y or not k) else 0
                    m.scratch(line(k) + used, size - used + 1 + PNG_SLACK)
                    m.margin(line(k) + size, 1 + PNG_SLACK)
                m.scratch(*(OUT, 8 * stride) if ring else (OUT + (y + count) * stride, PNG_SLACK))
                return (PNG_HEADER, PNG_COLORS, entries, PNG_ALPHAS, len(m.hidden), y, MORE, count, ABOVE, OUT,
                        resized if ring else 0, PNG_DEEP_LEVELS if depth == 16 and m.levels else PNG_LEVELS if m.levels else 0)
            for m in execute(prepare):
                yield m.returned, z3.BitVecVal(PNG_MORE, 32)
                if special == 'waits':
                    continue
                above = m.above
                for i, filter in enumerate(filters):
                    pixels = m.read(resized + i * 4 * w if ring else OUT + (y + i) * stride, 4 * w)
                    if direct:
                        row = stored(pixels, size, step)
                    elif ring:
                        row = []
                        for x in unfiltered(m.raw[i], above, row, step, filter):
                            row.append(x)
                    else:
                        row = m.read(line(y + i), size)
                    if direct or not ring:
                        yield from zip(row, unfiltered(m.raw[i], above, row, step, filter))
                    for x in range(w):
                        yield from zip(pixels[4 * x:4 * x + 4], png_pixel(type, depth, row, x, m.palette, m.hidden, m.levels))
                    above = row


@proof('PNG', (RGB,), (RGBA,))
def png_alpha(execute, type):
    """Whether a pixel is not opaque"""
    for w in range(1, 10):
        def prepare(m):
            m.write(IN, png_header(w, 1, type, 8))
            m.pixels = samples(m, 'x', OUT, 4 * w)
            m.scratch(LAST, 0x4000)
            return IN, OUT
        for m in execute(prepare):
            clear = z3.Or(*(alpha != 255 for alpha in m.pixels[3::4])) if type == RGBA else z3.BoolVal(False)
            yield m.returned, z3.If(clear, z3.BitVecVal(1, 32), z3.BitVecVal(0, 32))


# ---- Writing PNG: the same specification, RFC 1950 and RFC 1952 ----

def one_if(condition):
    return z3.If(condition, z3.BitVecVal(1, 32), z3.BitVecVal(0, 32))


def file_samples(kind, pixel):
    """The bytes of a pixel in the file. In a gray picture, all colors are the same."""
    return [*(pixel[2::-1] if kind & RGB else pixel[:1]), *(pixel[3:] if kind & GRAY_ALPHA else [])]


@proof('MAKE_PNG', *((kind, filter, y, w) for kind in (GRAY, RGB, GRAY_ALPHA, RGBA) for filter in range(5) for y in (0, 1)
                     for w in (*range(1, 9), 11, 12) if (y or filter in (NONE, SUB)) and (kind == RGBA or w in (1, 4, 6))))
@relies('png-writer.c', """
    w->filter = y + i ? choose_filter(row_above(w, y + i), w->stride, width, -1, 1) : SUB;
    at[0] = y + i || !w->filter ? w->filter : SUB;""")
def png_filtered(execute, kind, filter, y, w):
    """Section 9: a byte minus its prediction from the same byte of the pixel on the left,
    above, and above that one. There are zeros around the picture."""
    step = CHANNELS[kind]
    def prepare(m):
        m.rows = [samples(m, f'p{k}_', IN + 4 * w * k, 4 * w) for k in range(y + 1)]
        m.scratch(OUT + step * w, 16)
        return IN, w, y + 1, y, kind, filter, OUT
    zero = [z3.BitVecVal(0, 8)] * step
    for m in execute(prepare):
        here, above = ([*zero, *(b for x in range(w) for b in file_samples(kind, row[4 * x:][:4]))]
                       for row in (m.rows[y], m.rows[y - 1] if y else [z3.BitVecVal(0, 8)] * 4 * w))
        for i, result in enumerate(m.read(OUT, step * w)):
            yield result, here[step + i] - low8(FILTERS[filter](here[i], above[step + i], above[i]))


@proof('MAKE_PNG', *((n,) for n in (1, 2, 3, 4, 5, 6, 16, 17, 21, 32)))
def png_plain(execute, n):
    def prepare(m):
        m.pixels = samples(m, 'p', IN, 4 * n)
        return IN, n
    for m in execute(prepare):
        pixels = [m.pixels[4 * i:][:4] for i in range(n)]
        opaque, gray = z3.And(*(a == 255 for *_, a in pixels)), z3.And(*(z3.And(b == g, g == r) for b, g, r, _ in pixels))
        yield m.returned, one_if(opaque) + 2 * one_if(gray)


@proof('MAKE_PNG', *((depth, w) for depth in (1, 2, 4) for w in (1, 2, 3, 7, 8, 9, 15, 16, 17, 31, 33, 49)))
def png_packed(execute, depth, w):
    """Section 7.2: the first index is in the highest bits. What is behind the row can be
    anything here, since nobody needs the rest of the last byte."""
    size, each = (w * depth + 7) // 8, 8 // depth
    def prepare(m):
        m.indices = [z3.ZeroExt(8 - depth, m.unknown(f'i{x}', depth)) for x in range(w)]
        m.write(IN, m.indices + [z3.BitVecVal(0, 8)] * 15)
        m.scratch(OUT + size, (w + 15) // 16 * 2 * depth - size)
        return IN, w, depth, OUT
    for m in execute(prepare):
        for i, result in enumerate(m.read(OUT, size)):
            yield result, functools.reduce(operator.or_, (x << 8 - depth - depth * k for k, x in enumerate(m.indices[i * each:][:each])))


CRC = 0xedb88320  # x^0 + ... + x^26 of the polynomial. The highest bit belongs to x^0, and x^32 is the one that is left out.


def crc_step(crc):
    """The remainder after one more bit, which is zero"""
    return z3.LShR(crc, 1) ^ z3.If(crc & 1 == 1, z3.BitVecVal(CRC, 32), 0)


def crc_later(crc, bits):
    """The remainder after more zeros. This is the sum of those of its parts, because each step
    has this property. The bits above the lowest ones only move."""
    result = z3.LShR(crc, bits) if bits < 32 else z3.BitVecVal(0, 32)
    for low in range(0, bits, 4):
        remainders = [z3.BitVecVal(x << low, 32) for x in range(16)]
        for _ in range(bits):
            remainders = [z3.simplify(crc_step(x)) for x in remainders]
        result = result ^ chosen(z3.LShR(crc, low) & 15, remainders)
    return result


@proof('CHECKSUMS', (16,), (24,), (40,))
def crc_folded(execute, vectors):
    """A checksum is a remainder for P(x). In polynomials of bits, P(x^32) = P(x)^32, so
    the remainder for P(x^32) has the same one. It is a division of words of 32 bits,
    whose quotient has a word for each power of x^32."""
    powers = [31 - i for i in range(32) if CRC >> i & 1]
    # P(x)^2 = P(x^2) if 1 + 1 = 0. This checks it without that rule.
    square = 0
    for power in (32, *powers):
        for other in (32, *powers):
            square ^= 1 << power + other
    if square != sum(1 << 2 * power for power in (32, *powers)):
        raise ValueError('this is no polynomial of bits')
    def prepare(m):
        m.crc, m.words = m.unknown('crc', 32), samples(m, 'w', IN, 4 * vectors, 32)
        return m.crc, IN, vectors, OUT
    for m in execute(prepare):
        words = [m.words[0] ^ m.crc, *m.words[1:]]
        for k in range(len(words) - 32):
            for power in powers:
                words[k + 32 - power] = words[k + 32 - power] ^ words[k]
        yield from zip(m.read(OUT, 32, 32), words[-32:])


@proof('CHECKSUMS', *((n,) for n in range(10)))
def crc_bytes(execute, n):
    """RFC 1952, section 8. A byte is added to the lowest bits, and is there for 8 steps. With
    four of them, it doesn't matter whether a byte is added at its time, or as many steps
    earlier behind the ones before it."""
    a, b = z3.BitVecs('a b', 32)
    yield crc_step(a ^ b) == crc_step(a) ^ crc_step(b)
    yield z3.Implies(a & 1 == 0, crc_step(a) == z3.LShR(a, 1))
    def prepare(m):
        m.crc, m.data = m.unknown('crc', 32), samples(m, 'x', IN, n)
        return m.crc, IN, n
    for m in execute(prepare):
        crc, rest = m.crc, m.data
        while len(rest) >= 4:
            crc, rest = crc_later(crc ^ z3.Concat(*rest[3::-1]), 32), rest[4:]
        for x in rest:
            crc = crc_later(crc ^ whole(x), 8)
        yield m.returned, crc


@proof('CHECKSUMS', *((n,) for n in (0, 1, 2, 4, 5, 15, 16, 32, 48, 352, 368)))
def adler_bytes(execute, n):
    """RFC 1950, section 8.2: the sum of all bytes, and the sum of these sums. It doesn't
    matter how often one takes the remainder."""
    def prepare(m):
        m.data, m.sums = samples(m, 'x', IN, n), [m.unknown(name, 16) for name in 'ab']
        m.assumed = [z3.ULT(x, 65521) for x in m.sums]
        return z3.Concat(*m.sums[::-1]), IN, n
    s = z3.BitVec('s', 32)
    yield s * 16 == s << 4
    for m in execute(prepare):
        a, b = map(whole, m.sums)
        for start in range(0, n, 352):
            data = [*map(whole, m.data[start:start + 352])]
            first, before, rows = a, b, len(data) // 16
            for x in data:
                a = a + x
                b = b + a
            if rows:
                # The solver needs help for the sum of the sums: each byte counts as often as there are rows
                # from its own one on, times 16, but less often by its place in the row.
                often = rows * first + z3.Sum([(rows - i // 16) * x for i, x in enumerate(data)])
                less = z3.Sum([i % 16 * x for i, x in enumerate(data)])
                yield b == before - less + often * 16
                a, b = (z3.URem(x, z3.BitVecVal(65521, 32)) for x in (a, before - less + (often << 4)))
        yield m.returned, z3.URem(b, z3.BitVecVal(65521, 32)) << 16 | z3.URem(a, z3.BitVecVal(65521, 32))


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


@proof('JPEG')
def jpeg_join(execute):
    """Rows which are red, green and blue already"""
    for n in (*range(19), 31, 32, 33):
        def prepare(m):
            m.planes = [samples(m, name, at, n, margin=15) for name, at in (('r', IN), ('g', ABOVE), ('b', MORE))]
            return OUT, IN, ABOVE, MORE, n
        for m in execute(prepare):
            out = m.read(OUT, 4 * n)
            for i, (r, g, b) in enumerate(zip(*m.planes)):
                yield from zip(out[4 * i:4 * i + 4], (b, g, r, z3.BitVecVal(255, 8)))


@proof('JPEG', (0, 0), (255, 255), (255, 0))
@relies('jpeg-reader.c', 'ink_row(out, color_samples(r, 3, y), r->out_w, r->space == YCCK || !r->adobe ? 255 : 0, r->adobe ? 0 : 255)')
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


def low16(x):
    return z3.Extract(15, 0, x)


def short(x):
    """Saturate to 16 bits, as the versions of libjpeg-turbo for SIMD do."""
    return z3.If(x < -32768, z3.BitVecVal(-32768, 32), z3.If(x > 32767, z3.BitVecVal(32767, 32), x))


def is_zero(machine, values):
    """Whether this way through the code is only for zeros here"""
    solver = z3.Solver()
    solver.add(machine.condition(), z3.Or(*(x != 0 for x in values)))
    return solver.check() == z3.unsat


@proof('JPEG')
def jpeg_block(execute):
    def prepare(m):
        m.coefficients, m.steps = samples(m, 'c', IN, 64, 16), samples(m, 'q', ABOVE, 64, 16)
        return IN, ABOVE, OUT
    for m in execute(prepare):
        # Row h, column v: frequencies. This first adds up the horizontal ones.
        values = [c * q for c, q in zip(m.coefficients, m.steps)]
        # There is a shorter way if only the first 4 x 4 frequencies are used.
        others = [i for i in range(64) if i % 8 > 3 or i > 31]
        if is_zero(m, [values[i] for i in others]):
            for i in others:
                yield values[i], z3.BitVecVal(0, 16)
                values[i] = z3.BitVecVal(0, 16)
        values = [signed(x) for x in values]
        columns = [islow(values[v::8], 1 << 10, 11) for v in range(8)]
        out = m.read(OUT, 64)
        for x in range(8):
            result = islow([short(columns[v][x]) for v in range(8)], 1 << 17, 18)
            yield from ((out[8 * y + x], pixel(result[y] + 128)) for y in range(8))


def smaller_transform(n):
    """T.81 section A.3.3, for the n x n lowest frequencies of a block and as
    many samples: the factors of all frequencies (h, v) for each sample (y, x),
    and the other way round."""
    one = [[(cosine((2 * x + 1) * h, 2 * n) if h else root(fractions.Fraction(1, 2))) / 2 for h in range(n)] for x in range(n)]
    rows = [[one[x][h] * one[y][v] for h in range(n) for v in range(n)] for y in range(n) for x in range(n)]
    return rows, [[x * fractions.Fraction(8, n) ** 2 for x in column] for column in zip(*rows)]


# How far samples can be from the middle. Rounding to steps of up to 255 moves
# them away from 8 bits: by the largest sums of all errors, an encoder that
# transforms exactly gets up to 144, 231, 557 and 1018 for these sizes. In all
# other files, the numbers may wrap. inverse_row() finds them, and
# native/test/jpeg.c tests that.
FARTHEST = {1: 1023, 2: 1023, 4: 1023, 8: 1023}


def some_blocks(n, count):
    """Coefficients and steps of blocks which are not too far from the middle"""
    rows, inverse = smaller_transform(n)
    chosen = {f'q{i}': random.choice((1, 2, 3, 10, 30, 80)) for i in range(64)}
    for b in range(count):
        for reach in (random.choice((20, 128, FARTHEST[n])), 20, 5):
            block = [random.uniform(-reach, reach) for _ in range(n * n)]
            steps = [chosen[f'q{8 * h + v}'] for h in range(n) for v in range(n)]
            levels = [round(float(sum(x * y for x, y in zip(row, block))) / step) for row, step in zip(inverse, steps)]
            if n == 8:
                levels[-1] = levels[-1] or 1
            if all(abs(sum(x * level * step for x, level, step in zip(row, levels, steps))) <= FARTHEST[n] for row in rows):
                break
        chosen.update((f'c{b * n * n + i}', level) for i, level in enumerate(levels))
    return chosen


@proof('JPEG', (1, CLOSE), (2, CLOSE), (4, .721), (8, .948))
def jpeg_reduce(execute, n, error):
    """A row of blocks that become n x n samples each. They have to be near the
    numbers of the definition, not those which libjpeg calculates. For n = 8, this
    is about the longer way through the code. jpeg_block shows that the shorter one
    has the same results."""
    rows, inverse = smaller_transform(n)
    for blocks in range({1: 10, 2: 6, 4: 4, 8: 3}[n]):
        stride = blocks * n + 8
        def prepare(m):
            levels, steps = samples(m, 'c', IN, blocks * n * n, 16, margin=32), samples(m, 'q', ABOVE, 64, 16)
            m.blocks = [[signed(levels[(b * n + h) * n + v]) * whole(steps[8 * h + v]) for h in range(n) for v in range(n)]
                        for b in range(blocks)]
            m.assumptions = [Assumption(block, rows, inverse, FARTHEST[n]) for block in m.blocks]
            m.choose = lambda: some_blocks(n, blocks)
            if n == 8:
                m.assumed = [level != 0 for level in levels[63::64]]
            for y in range(n):
                m.scratch(OUT + y * stride + blocks * n, 8)
            return IN, ABOVE, blocks, OUT, stride, n
        for m in execute(prepare):
            for y in range(n):
                for x, result in enumerate(m.read(OUT + y * stride, blocks * n)):
                    yield Near(result, Real(zip(rows[y * n + x % n], m.blocks[x // n]), 128), error)


def differences_of(b, g, r):
    """JFIF 1.02, "Conversion to and from RGB": brightness, and both differences to it.
    The colors are lists of factors and terms."""
    red, green, blue = (fractions.Fraction(x, 1000) for x in (299, 587, 114))
    more_blue, more_red = 1 / (2 * (1 - blue)), 1 / (2 * (1 - red))
    for b1, g1, r1, start in ((blue, green, red, 0), ((1 - blue) * more_blue, -green * more_blue, -red * more_blue, 128),
                              (-blue * more_red, -green * more_red, (1 - red) * more_red, 128)):
        yield Real([(factor * x, term) for factor, color in ((b1, b), (g1, g), (r1, r)) for x, term in color], start)


@proof('MAKE_JPEG', (1,), (2,), (3,))
def jpeg_samples(execute, n):
    """All samples of 16 n pixels, and whether these are opaque"""
    def prepare(m):
        m.pixels = samples(m, 'p', IN, 64 * n)
        return IN, n, OUT, ABOVE, MORE
    for m in execute(prepare):
        yield m.returned, one_if(z3.And(*(x == 255 for x in m.pixels[3::4])))
        planes = [m.read(start, 16 * n) for start in (OUT, ABOVE, MORE)]
        for i in range(16 * n):
            for plane, exact in zip(planes, differences_of(*([(1, whole(x))] for x in m.pixels[4 * i:][:3]))):
                yield Near(plane[i], exact, .5134)


@proof('MAKE_JPEG', (1, 'opaque'), (2, 'opaque'), (1, 'any'), (2, 'any'))
def jpeg_halves(execute, n, alphas):
    """The same for two rows. Colors are those of the mean of 2 x 2 pixels. If a pixel
    isn't opaque, nobody uses the samples."""
    stride, y_stride = 64 * n + 16, 16 * n + 16
    def prepare(m):
        m.rows = [samples(m, f'p{y}_', IN + y * stride, 64 * n) for y in range(2)]
        if alphas == 'opaque':
            for y, row in enumerate(m.rows):
                row[3::4] = [z3.BitVecVal(255, 8)] * (16 * n)
                m.write(IN + y * stride, row)
        else:
            for start, size in (OUT, 16 * n), (OUT + y_stride, 16 * n), (ABOVE, 8 * n), (MORE, 8 * n):
                m.scratch(start, size)
        return IN, stride, n, OUT, y_stride, ABOVE, MORE
    for m in execute(prepare):
        yield m.returned, one_if(z3.And(*(x == 255 for row in m.rows for x in row[3::4])))
        if alphas == 'any':
            continue
        for y, row in enumerate(m.rows):
            for i, result in enumerate(m.read(OUT + y * y_stride, 16 * n)):
                yield Near(result, next(differences_of(*([(1, whole(x))] for x in row[4 * i:][:3]))), .5075)
        planes = [m.read(start, 8 * n) for start in (ABOVE, MORE)]
        for i in range(8 * n):
            four = [x[4 * (2 * i + k):] for x in m.rows for k in range(2)]
            for plane, exact in zip(planes, [*differences_of(*([(.25, whole(x[c])) for x in four] for c in range(3)))][1:]):
                yield Near(plane[i], exact, .5075)


@proof('MAKE_JPEG', *((n,) for n in (1, 2, 3, 4, 5, 8, 9, 17)))
def jpeg_white(execute, n):
    """The nearest colors to those in front of white"""
    def prepare(m):
        m.pixels = samples(m, 'p', IN, 4 * n)
        return IN, n
    for m in execute(prepare):
        out = m.read(IN, 4 * n)
        for i in range(0, 4 * n, 4):
            alpha = whole(m.pixels[i + 3])
            for c in range(3):
                rest = 255 * whole(out[i + c]) - whole(m.pixels[i + c]) * alpha - 255 * (255 - alpha)
                yield z3.And(-127 <= rest, rest <= 127)
            yield out[i + 3], z3.BitVecVal(255, 8)


ZIGZAG = sorted(((x, y) for x in range(8) for y in range(8)), key=lambda at: (sum(at), at[1] if sum(at) % 2 else at[0]))  # T.81, figure A.6
WAVE_STEPS = {'finest': lambda u, v: 1, 'coarsest': lambda u, v: 255, 'mixed': lambda u, v: 2 + 3 * u + 5 * v}


@proof('MAKE_JPEG', *((n, steps) for n in (1, 2) for steps in WAVE_STEPS if n == 1 or steps == 'mixed'))
def jpeg_levels(execute, n, steps):
    """T.81, A.3.3 and A.3.4: the strengths of 64 waves, divided by their steps. A bit in a
    mask says whether a level is at least 1 or 2, and another one that one is large. The
    division has two factors for each of them, whose product is the nearest one that
    16 bits allow. The code writes how large its waves are, times 32."""
    stride, across = 24, [32, 33.6683264, 24.4917396714, 33.6683264, 32, 33.6683264, 24.4917396714, 33.6683264]
    down = [1, 1.0195911582, 0.7653668647, 1.0814397330, 1, 1.0814397330, 0.7653668647, 1.0195911582]
    wave = lambda k, i: cosine((2 * i + 1) * k, 16) / 2 if k else root(fractions.Fraction(1, 8))
    def prepare(m):
        m.samples = [[samples(m, f's{i}_{y}_', IN + 8 * i + stride * y, 8) for y in range(8)] for i in range(n)]
        sizes = [across[u] * down[v] * WAVE_STEPS[steps](u, v) for u in range(8) for v in range(8)]
        more = [min(int(32767.5 / 32768 * size).bit_length() - 1, 14) for size in sizes]
        m.write(ABOVE, [z3.BitVecVal(round(32768 * 2 ** k / size), 16) for k, size in zip(more, sizes)] + [z3.BitVecVal(32768 >> k, 16) for k in more], 16)
        return IN, stride, n, ABOVE, OUT, MORE, MORE + 0x100, LAST
    for m in execute(prepare):
        large = []
        for i in range(n):
            waves, levels = m.read(LAST + 128 * i, 64, 16), m.read(OUT + 64 * i, 64)
            [mean] = m.read(MORE + 0x100 + 2 * i, 1, 16)
            for k, (u, v) in enumerate(ZIGZAG):
                step = WAVE_STEPS[steps](u, v)
                exact = Real([(wave(u, x) * wave(v, y) / step, whole(m.samples[i][y][x])) for x in range(8) for y in range(8)],
                             0 if k else -1024 / fractions.Fraction(step))
                yield Near(waves[8 * u + v], exact, .7493, -32768, 32767)
                yield Near(levels[k], exact, .7493, -128, 127) if k else Near(mean, exact, .7493, -32768, 32767)
            yield levels[0], z3.BitVecVal(0, 8)
            sizes = [z3.BitVecVal(0, 32)]
            for level in levels[1:]:
                yield level, level  # What follows is only about these.
                sizes.append(z3.If(level < 0, -signed(level), signed(level)))
            for at in range(2):
                [mask] = m.read(MORE + 8 * (n * at + i), 1, 64)
                yield from ((z3.Extract(k, k, mask), z3.If(size > at, z3.BitVecVal(1, 1), 0)) for k, size in enumerate(sizes))
            large.append(z3.Or(*(size >= 124 for size in sizes)))
        yield m.returned, z3.Sum([one_if(x) << n - 1 - i for i, x in enumerate(large)])


@proof('MAKE_JPEG', *((start, *large) for start, *large in ((0, 1), (16, 0), (32, 15), (48, 7), (0, 3, 4), (16, 0, 9, 15), (48, *range(16)), (32,))))
def jpeg_large(execute, start, *large):
    """Bytes from 124 on, whose exact levels are somewhere else, tell only their sign and
    their two lowest bits. The other ones stay as they are."""
    def prepare(m):
        m.exact = samples(m, 'e', ABOVE, 64, 16)
        m.levels = samples(m, 'l', IN, 64, used=7)
        for k in range(16):
            m.levels[start + k] = z3.BitVecVal([124, -124, 127, -128][k % 4], 8) if k in large else m.levels[start + k] if k % 3 else z3.BitVecVal([123, -123][k % 2], 8)
        m.write(IN, m.levels)
        return IN, ABOVE, start
    for m in execute(prepare):
        for k, (result, before, (u, v)) in enumerate(zip(m.read(IN, 64), m.levels, ZIGZAG)):
            level = signed(m.exact[8 * u + v])
            amount = 124 | (z3.If(level < 0, -level, level) & 3)
            yield result, low8(z3.If(level < 0, -amount, amount)) if k - start in large else before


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


@proof('LOSSLESS', *((bytes, n, d) for bytes in (1, 4) for n, d in ((1, 1), (3, 2), (17, 1), (20, 20), (33, 32), (40, 5), (50, 17), (64, 16))))
def lossless_mask(execute, bytes, n, d):
    """A bit for each byte or pixel: whether it equals the one that is d before
    it. Zeros follow, so that nobody finds a longer run."""
    def prepare(m):
        m.items = samples(m, 'x', IN, n, 8 * bytes)
        return IN, n, d, OUT, bytes
    for m in execute(prepare):
        size = 2 * max((d + 15) // 16, n // 16) + 10
        for i, eight in enumerate(m.read(OUT, size)):
            bits = [m.items[k] == m.items[k - d] if d <= k < n else z3.BoolVal(False) for k in range(8 * i, 8 * i + 8)]
            yield eight, z3.Concat(*(z3.If(bit, z3.BitVecVal(1, 1), z3.BitVecVal(0, 1)) for bit in reversed(bits)))


@proof('LOSSLESS', (1, 5), (3, 16), (20, 17), (1, 40), (4, 48))
def lossless_length(execute, distance, most):
    """How many bytes equal those which are this far before them, up to most"""
    def prepare(m):
        # The code compares up to 15 bytes more, which must not matter.
        m.bytes = samples(m, 'x', IN, distance + most + 15)
        return IN, distance, 0, most
    for m in execute(prepare):
        length = z3.BitVecVal(most, 32)
        for k in range(most)[::-1]:
            length = z3.If(m.bytes[distance + k] != m.bytes[k], z3.BitVecVal(k, 32), length)
        yield m.returned, length


@proof('LOSSLESS', *((w, h, bits) for w, h in ((1, 3), (2, 2), (15, 2), (16, 1), (18, 2), (33, 1)) for bits in (1, 2, 4)),
       (34, 1, 4), (49, 1, 2), (50, 1, 1))
def lossless_join(execute, w, h, bits):
    """Two neighbours in one byte, the left one in the lower bits. All of them have
    so few bits. An odd row ends with a single one."""
    half = (w + 1) // 2
    def prepare(m):
        m.items = [[z3.ZeroExt(8 - bits, m.unknown(f'x{y}_{x}', bits)) for x in range(w)] for y in range(h)]
        m.write(IN, sum(m.items, []))
        m.margin(IN + w * h, 32)
        m.scratch(OUT + half * h, 32)
        return IN, w, h, bits, OUT
    for m in execute(prepare):
        yield m.returned, z3.BitVecVal(half * h, 32)
        for y, row in enumerate(m.items):
            for x, result in enumerate(m.read(OUT + y * half, half)):
                yield result, row[2 * x] | (row[2 * x + 1] << bits if 2 * x + 1 < w else 0)


def lossless_prediction(mode, left, above, corner):
    """The predictions of the lossless format that the writer uses: RFC 9649, section
    4.1. Pixels are lists of four numbers."""
    average = [z3.LShR(a + b, 1) for a, b in zip(left, above)]
    limited = lambda x: whole(pixel(x))
    if mode == 11:
        # The distances of the estimate left + above - corner to both of them
        distance = lambda a, b: z3.Sum([whole(difference(low8(x), low8(y))) for x, y in zip(a, b)])
        return [z3.If(distance(above, corner) < distance(left, corner), a, b) for a, b in zip(left, above)]
    if mode == 13:
        half = lambda x: z3.If(x < 0, -(-x >> 1), x >> 1)  # rounded towards zero
        return [limited(a + half(a - c)) for a, c in zip(average, corner)]
    return {1: left, 2: above, 7: average, 12: [limited(a + b - c) for a, b, c in zip(left, above, corner)]}[mode]


def without_green(blue, green, red, alpha):
    """Section 4.3. These may be differences, whose lowest 8 bits count."""
    return map(low8, (blue - green, green, red - green, alpha))


def difference(x, y):
    """How far two bytes are from each other. lossless_tile() proves that this is the same
    as the usual formula. The solver knows this one from the code."""
    less = lambda a, b: LANES['sub_sat_u'](a, b)
    return less(x, y) | less(y, x)


LOSSLESS_MODES = 1, 2, 7, 11, 12, 13


@proof('ANY_COLORS', *((mode, rows, step) for mode in range(6) for rows, step in ((1, 21), (3, 21), (2, 50))))
@relies('vp8l-any.c', 'static const uint8_t mode_numbers[8] = { 1, 2, 7, 11, 12, 13 };')
def lossless_tile(execute, mode, rows, step):
    """A decoder that adds green, and then the prediction, gets the pixels again. The rows
    can be the next ones, or some of a tile."""
    x, y = z3.BitVecs('x y', 8)
    yield difference(x, y), z3.If(z3.ULT(x, y), y - x, x - y)
    stride, room = 21, 18
    def prepare(m):
        m.lines = {}
        for y in range(rows):
            for line in (y * step, y * step + stride):
                if line not in m.lines:
                    m.margin(IN + 4 * line, 12)
                    m.lines[line] = samples(m, f'p{line}_', IN + 4 * line + 12, 4 * 17)
        return mode, IN, stride, step, rows, OUT, room
    for m in execute(prepare):
        alphas = []
        for y in range(rows):
            above, here = ([[*map(whole, m.lines[line][4 * x:][:4])] for x in range(17)] for line in (y * step, y * step + stride))
            out = m.read(OUT + 4 * room * y, 64)
            for x in range(16):
                rest = [a - b for a, b in zip(here[x + 1], lossless_prediction(LOSSLESS_MODES[mode], here[x], above[x + 1], above[x]))]
                yield from zip(out[4 * x:], without_green(*rest))
            alphas += [x[3] for x in here[1:]]
        yield m.returned, one_if(z3.And(*(x == 255 for x in alphas)))


@proof('ANY_COLORS', *((w, h) for w in (*range(1, 10), 12, 16, 17) for h in (1, 2)))
def lossless_green(execute, w, h):
    # The pixels or the room for the results can end first.
    stride, more = w + 3, w + 3 if h > 1 else 0
    def prepare(m):
        m.rows = [samples(m, f'p{y}_', IN + 4 * stride * y, 4 * w) for y in range(h)]
        return IN, stride * (h - 1) + w + more, stride, w, OUT, w * h
    for m in execute(prepare):
        for y, row in enumerate(m.rows):
            out = m.read(OUT + 4 * w * y, 4 * w)
            for x in range(0, 4 * w, 4):
                yield from zip(out[x:], without_green(*map(whole, row[x:][:4])))
        yield m.returned, one_if(z3.And(*(x == 255 for row in m.rows for x in row[3::4])))


@proof('ANY_COLORS', *((distance, most) for distance in (1, 3, 4, 9) for most in (1, 2, 4, 5, 8, 11)))
@relies('vp8l-any.c', 'const unsigned most = n - i < LENGTH_MAX ? n - i : LENGTH_MAX, length = 4 + equal_pixels(p, i + 4, i + 4 - distance, most - 4);')
def lossless_equal(execute, distance, most):
    """How many pixels equal those which are this far before them, up to most"""
    first = 5
    def prepare(m):
        # The code compares up to three pixels more, which must not matter.
        m.pixels = samples(m, 'p', IN + 4 * first, distance + most + 3, 32)
        return IN, first + distance, first, most
    for m in execute(prepare):
        length = z3.BitVecVal(most, 32)
        for k in range(most)[::-1]:
            length = z3.If(m.pixels[distance + k] != m.pixels[k], z3.BitVecVal(k, 32), length)
        yield m.returned, length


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


def inverse(x):
    """One pass of the inverse transform, section 14.4. There, one factor is
    35468 / 65536, which is too large for 16 bits and a sign."""
    a, b = x[0] + x[2], x[0] - x[2]
    c = (x[1] * 17734 >> 15) - (x[3] + (x[3] * 20091 >> 16))
    d = x[1] + (x[1] * 20091 >> 16) + (x[3] * 17734 >> 15)
    return [a + d, b + c, b - c, a - d]


def eighths(rows):
    """What the coefficients of a block add to its pixels, times 8, and 4 for rounding.
    The numbers between the passes are stored with 16 bits, and those of all valid
    files fit there."""
    columns = [[short(x) for x in inverse([signed(x) for x in column])] for column in zip(*rows)]
    return [inverse([row[0] + 4, *row[1:]]) for row in zip(*columns)]


def differences(rows):
    return [[x >> 3 for x in row] for row in eighths(rows)]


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


def average_pass(x):
    """One pass of the inverse transform for averages, section 14.3"""
    a, b, c, d = x[0] + x[3], x[1] + x[2], x[1] - x[2], x[0] - x[3]
    return [a + b, c + d, a - b, d - c]


@proof('LOSSY')
def lossy_second(execute):
    def prepare(m):
        m.values = samples(m, 'c', IN, 16, 16)
        return IN, OUT
    for m in execute(prepare):
        columns = [average_pass([signed(x) for x in m.values[i::4]]) for i in range(4)]
        out = m.read(OUT, 16, 16)
        for y in range(4):
            row = average_pass([column[y] for column in columns])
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


@proof('DECODER', (0,), (1,))
def lossy_decoded(execute, one):
    """The same in the decoder, also if only the first coefficient isn't zero. Rows 0 and 1 are
    in pairs, and so are the other two."""
    def prepare(m):
        m.write(IN, [z3.BitVecVal(0, 16)] * 16, 16)
        m.values, m.prediction = samples(m, 'c', IN, 1 if one else 16, 16), samples(m, 'p', ABOVE, 16)
        return IN, ABOVE, OUT, one
    for m in execute(prepare):
        values = m.values + [z3.BitVecVal(0, 16)] * (16 - len(m.values))
        rows = differences([[values[y // 2 * 8 + 2 * x + y % 2] for x in range(4)] for y in range(4)])
        out = m.read(OUT, 16)
        yield from ((out[4 * x + y], pixel(rows[y][x] + whole(m.prediction[4 * x + y]))) for y in range(4) for x in range(4))
        yield from ((x, z3.BitVecVal(0, 8)) for x in m.read(IN, 32))


@proof('DECODER', *((colors, mode, above, left, changed) for colors in (0, 1) for mode in range(4) for above in (0, 1) for left in (0, 1)
                    for changed in (0, 1) if above and left or mode == 0 and not changed))
def lossy_drawn(execute, colors, mode, has_above, has_left, changed):
    """Section 12.2 again. Here, colors are 16 bytes behind brightness in each structure,
    where v follows u. Its blocks are behind those of u. The changes are what the inverse
    transform gives, a number with 16 bits divided by 8. They are zero again afterwards."""
    def prepare(m):
        m.above, m.left = samples(m, 'above', IN, 32), samples(m, 'left', ABOVE, 32)
        m.corner = samples(m, 'corner', MORE, 3)
        m.changes = samples(m, 'change', LAST, 16 * 25, 16, used=13) if changed else [z3.BitVecVal(0, 16)] * (16 * 25)
        return IN, ABOVE, MORE, OUT, LAST if changed else 0, colors, mode, has_above, has_left
    size, n = (8, 2) if colors else (16, 4)
    for m in execute(prepare):
        for plane in (1, 2) if colors else (0,):
            first = 8 + 8 * plane if plane else 0
            above, left = ([*map(whole, x[first:][:size])] for x in (m.above, m.left))
            corner, edges = whole(m.corner[plane]), above * has_above + left * has_left
            average = z3.LShR(sum(edges) + len(edges) // 2, len(edges).bit_length() - 1) if edges else z3.BitVecVal(128, 32)
            out = m.read(OUT + (64 * plane + 192 if plane else 0), size * size)
            for y in range(size):
                for x in range(size):
                    block, place = y // 4 * n + x // 4, 4 * (x % 4) + y % 4
                    predicted = [average, whole(pixel(left[y] + above[x] - corner)), above[x], left[y]][mode]
                    change = m.changes[16 * ([1, 17, 21][plane] + block) + place]
                    yield out[16 * block + place], pixel(predicted + signed(change)) if changed else low8(predicted)
        if changed:
            first, count = (17, 8) if colors else (1, 16)
            yield from ((x, z3.BitVecVal(0, 16)) for x in m.read(LAST + 32 * first, 16 * count, 16))


@proof('DECODER', (((0, 2),), 0), (((0, 1),), 0), (((3, 2), (5, 1), (11, 1), (14, 2)), 0), (((1, 1), (15, 2)), 0), (((2, 2), (16, 1), (23, 2)), 1))
def lossy_changes(execute, kinds, color):
    """Section 14: levels times their steps, and the inverse transform. What is known about
    a block takes two bits: 1 if only the first level can be something else than zero.
    Changes beyond 4095 make a pixel 0 or 255, however large they are."""
    steps, count = (6, 9), 32 if color else 16
    def prepare(m):
        m.blocks = [samples(m, f'c{i}_', IN + 32 * i, 16, 16) if (i, 2) in kinds else [z3.BitVecVal(0, 16)] * 16 for i in range(count)]
        for i, kind in kinds:
            if kind == 1:
                m.blocks[i] = [*samples(m, f'c{i}_', IN + 32 * i, 1, 16, used=12), *m.blocks[i][1:]]
        m.write(IN, [x for block in m.blocks for x in block], 16)
        found = sum(kind << 2 * i for i, kind in kinds)
        return IN, found & 0xffffffff, found >> 32, *steps
    for m in execute(prepare):
        for i, block in enumerate(m.blocks):
            levels = [x * steps[k > 0] for k, x in enumerate(block)]
            rows = eighths([[levels[y // 2 * 8 + 2 * x + y % 2] for x in range(4)] for y in range(4)])
            out = m.read(IN + 32 * i, 16, 16)
            yield from ((out[4 * x + y], low16(short(rows[y][x]) >> 3)) for y in range(4) for x in range(4))


@proof('DECODER')
def lossy_sides(execute):
    """The last row and column of a macroblock are above and on the left of the next ones.
    The corner is what was above its last column."""
    def prepare(m):
        m.blocks, m.above = samples(m, 'b', IN, 384), samples(m, 'above', ABOVE, 32)
        return IN, ABOVE, OUT, MORE
    for m in execute(prepare):
        planes = (0, 0, 4), (256, 16, 2), (320, 24, 2)  # where their blocks and borders are, and how many blocks are in a row
        for corner, (first, at, n) in zip(m.read(MORE, 3), planes):
            sample = lambda y, x: m.blocks[first + 16 * (y // 4 * n + x // 4) + 4 * (x % 4) + y % 4]
            last = 4 * n - 1
            yield corner, m.above[at + last]
            yield from zip(m.read(ABOVE + at, 4 * n), (sample(last, x) for x in range(4 * n)))
            yield from zip(m.read(OUT + at, 4 * n), (sample(y, last) for y in range(4 * n)))


@proof('DECODER', (0,), (1,))
def lossy_turned(execute, color):
    """Rows become columns. Those of the two colors are side by side."""
    n = 8 if color else 16
    def prepare(m):
        m.lines = samples(m, 'x', IN, 16 * n)
        return IN, color
    for m in execute(prepare):
        yield from zip(m.read(IN, 16 * n), (m.lines[16 * (k % n) + k // n * n + i] for i in range(n) for k in range(16)))


@proof('DECODER', (3, 160), (0, 9))
def lossy_columns(execute, place, apart):
    """Four columns with 16 rows, half of which are somewhere else, and back to a plane"""
    stride = 19
    def prepare(m):
        m.rows = [samples(m, f'x{y}_', IN + place + y // 8 * apart + y % 8 * stride, 4) for y in range(16)]
        return IN, OUT, place, apart, stride, MORE
    for m in execute(prepare):
        yield from zip(m.read(MORE, 64), (m.rows[y][x] for x in range(4) for y in range(16)))
        for y, row in enumerate(m.rows):
            yield from zip(m.read(OUT + place + y // 8 * apart + y % 8 * stride, 4), row)


@proof('DECODER', *((sharpness, 0) for sharpness in range(8)), (0, 1), (5, 1))
def lossy_limits(execute, sharpness, simple):
    """Section 15.2, 15.3 and 9.6. The code asks whether differences are at least as large as
    the last one, and the format whether they are larger than a number that is less by
    one. The simple filter only has the first two limits."""
    def prepare(m):
        m.level = m.unknown('level', 6)
        return z3.ZeroExt(26, m.level), sharpness, simple, OUT
    for m in execute(prepare):
        level = z3.ZeroExt(2, m.level)
        interior = z3.LShR(level, 2 if sharpness > 4 else 1 if sharpness else 0)
        if sharpness:
            interior = z3.If(z3.UGT(interior, 9 - sharpness), 9 - sharpness, interior)
        interior = z3.If(interior == 0, z3.BitVecVal(1, 8), interior)
        rough = z3.If(z3.UGE(level, 40), z3.BitVecVal(2, 8), z3.If(z3.UGE(level, 15), z3.BitVecVal(1, 8), z3.BitVecVal(0, 8)))
        limits = 2 * (level + 2) + interior, 2 * level + interior, *((z3.BitVecVal(255, 8), z3.BitVecVal(0, 8)) if simple else (interior, rough + 1))
        yield from zip(m.read(OUT, 64), (limit for limit in limits for _ in range(16)))


@proof('DECODER', *((moved,) for moved in (0, 1, 3, 7, 8, 9, 14)))
def lossy_split(execute, moved):
    """Section 7.3: a bool with this chance, for eight ranges after any bools before it that
    have moved the bits by so many places. `least` is where an interval starts in the
    next 16 bits, whose highest 8 are what the range counts at first."""
    def prepare(m):
        m.least = samples(m, 'l', IN, 8, 16)
        m.range = [z3.ZeroExt(8, z3.Concat(z3.BitVecVal(1, 1), m.unknown(f'r{i}', 7))) for i in range(8)]
        m.write(IN + 16, m.range, 16)
        m.write(IN + 32, [z3.BitVecVal(moved, 16)] * 8 + [z3.BitVecVal(256 >> moved, 16)] * 8, 16)
        m.chance = m.unknown('p', 8)
        return IN, whole(m.chance), OUT
    for m in execute(prepare):
        for i in range(8):
            size = 1 + z3.LShR((whole(m.range[i]) - 1) * whole(m.chance), 8)
            for bool, exact in enumerate((size, whole(m.range[i]) - size)):
                least, range_, moves, unit = (m.read(OUT + 64 * bool + 16 * k, 8, 16)[i] for k in range(4))
                yield least, low16(whole(m.least[i]) + (size * (256 >> moved) if bool else 0))
                # As long as the range is less than 128, one bit more comes in.
                more = z3.BitVecVal(0, 32)
                for bit in range(7):
                    more = z3.If(z3.ULT(exact, 128 >> bit), z3.BitVecVal(bit + 1, 32), more)
                yield range_, low16(exact << more)
                yield moves, low16(moved + more)
                yield unit, low16(z3.LShR(z3.BitVecVal(256 >> moved, 32), more))


def next_bool(state, chance):
    """Section 7.3 for an interval of the next 16 bits: its first value, the range that
    counts 128 to 255 of a unit, how many bits have gone, and the unit. Returns the
    intervals for zero and one."""
    least, range_, moves, unit = state
    size = 1 + z3.LShR((range_ - 1) * whole(chance), 8)
    for first, exact in ((least, size), (least + size * unit, range_ - size)):
        more = z3.BitVecVal(0, 32)
        for bit in range(7):
            more = z3.If(z3.ULT(exact, 128 >> bit), z3.BitVecVal(bit + 1, 32), more)
        yield first, exact << more, moves + more, z3.LShR(unit, more)


def fresh(x):
    return z3.BitVecVal(0, 32), whole(x), z3.BitVecVal(0, 32), z3.BitVecVal(256, 32)


def answers_of(m, start, i, distance):
    """Both halves of the four answers for a range"""
    words = m.read(start + distance * i, 8, 16)
    return list(zip(words[::2], words[1::2]))


def ranges_and_chances(m, chances):
    """Any ranges, and chances of zero in 256 parts. lossy_split() is about all of them."""
    m.ranges = [z3.Concat(z3.BitVecVal(1, 9), m.unknown(f'r{i}', 7)) for i in range(8)]
    m.write(IN, m.ranges, 16)
    m.chances = [z3.BitVecVal(x, 8) for x in chances]
    m.write(ABOVE, m.chances)


@proof('DECODER', (0, 1, (253, 136, 254)), (1, 0, (0, 1, 98)), (2, 1, (1, 255, 128)), (1, 1, (128, 0, 0)), (0, 0, (0, 255, 255)))
def lossy_answers(execute, context, can_end, chances):
    """The tree of section 13.2 up to the first levels, for all ranges. An answer holds from
    its first value on. The next row is for the half of the range after a sign, or
    has the range and the context if more questions follow."""
    def prepare(m):
        ranges_and_chances(m, chances)
        return IN, ABOVE, OUT, context, can_end
    for m in execute(prepare):
        for i, state in enumerate(map(fresh, m.ranges)):
            if can_end:
                _, state = next_bool(state, m.chances[0])
            zero, more = next_bool(state, m.chances[1])
            one, large = next_bool(more, m.chances[2])
            plus = z3.LShR(one[1] + 1, 1)  # a bool with a chance of 128
            exact = one[3] != 0
            answers = answers_of(m, OUT, i, 16)
            yield answers[0][0], low16(zero[1] - 128 << 5 | zero[2])
            yield answers[0][1], low16(zero[0])
            for (low, least), level, half, first in ((answers[1], 1, plus, one[0]), (answers[2], -1, one[1] - plus, one[0] + plus * one[3])):
                yield low, low16((level & 3) << 14 | 64 + half << 5 | one[2] + 1)
                yield least, low16(z3.If(exact, first, more[0]))
            state, mark = [z3.If(exact, a, b) for a, b in zip(large, more)], z3.If(exact, z3.BitVecVal(0, 32), z3.BitVecVal(1 << 15, 32))
            yield answers[3][0], low16(mark | context << 11 | state[1] - 128 << 4 | state[2])
            yield answers[3][1], low16(state[0])


@proof('DECODER', (255, 254, 128), (128, 86, 140), (1, 255, 255), (0, 0, 0), (223, 1, 255))
def lossy_answers2(execute, *chances):
    """The levels 2, 3 and 4, and whatever is larger"""
    def prepare(m):
        ranges_and_chances(m, (0, 0, 0, *chances))
        return IN, ABOVE, OUT
    for m in execute(prepare):
        for i, state in enumerate(map(fresh, m.ranges)):
            small, huge = next_bool(state, m.chances[3])
            two, more = next_bool(small, m.chances[4])
            three, four = next_bool(more, m.chances[5])
            exact = more[3] != 0
            answers = answers_of(m, OUT, i, 16)
            for (low, least), level, state in zip(answers, (2, 3, 4), (two, three, four)):
                yield low, low16(level << 13 | state[1] - 128 << 5 | state[2])
                yield least, low16(state[0])
            yield answers[3][0], low16(z3.If(exact, huge[1] - 128 << 5 | huge[2], 1 << 15 | whole(m.ranges[i]) - 128 << 5))
            yield answers[3][1], low16(z3.If(exact, huge[0], 0))


def video_color(y, u, v):
    """Blue, green and red of ITU-R BT.601 as sums of brightness and both colors,
    whose usual ranges are 16 to 235 and 16 to 240. They are pairs of a factor and a
    term each. RFC 6386, section 9.2, has rounded factors for the same colors."""
    f = fractions.Fraction
    red, green, blue = f('0.299'), f('0.587'), f('0.114')
    light, more_blue, more_red = f(255, 219), f(255, 224) * 2 * (1 - blue), f(255, 224) * 2 * (1 - red)
    for a, b in (0, more_blue), (-more_red * red / green, -more_blue * blue / green), (more_red, 0):
        yield Real([*((light * x, term) for x, term in y), *((b * x, term) for x, term in u), *((a * x, term) for x, term in v)],
                   -16 * light - 128 * (a + b))


@proof('DECODER', *((w, 16, 5, 0, 0) for w in (*range(1, 19), 31, 32, 33, 34, 35, 49)),
       # The first and the last row of pictures with an even or an odd number of rows, rows behind the end of the ring, and alphas
       (19, 16, 0, 0, 0), (19, 16, 15, 0, 0), (19, 15, 14, 0, 0), (19, 1, 0, 0, 0), (19, 24, 16, 14, 1), (19, 24, 23, 14, 1), (17, 24, 18, 8, 1), (16, 24, 15, 8, 1), (33, 16, 6, 0, 1))
def lossy_pixels(execute, w, h, y, first, has_alpha):
    """A sample of a color is in the middle of 2 x 2 pixels. Between them, colors change
    linearly in both directions, as in libwebp. At the edges, the last sample goes on."""
    STRIDE, U, V = 128, 2048, 2560
    near, last = y // 2, (h + 1) // 2 - 1
    far = min(max(near + (1 if y % 2 else -1), 0), last)
    wide = (w + 1) // 2
    def prepare(m):
        m.margin(IN, V + 512 + STRIDE)
        m.light = samples(m, 'y', IN + (y - first) % 16 * STRIDE, w)
        m.colors = [{row: samples(m, f'{name}{row}_', IN + plane + (row - first // 2) % 8 * STRIDE // 2, wide) for row in {near, far}}
                    for name, plane in (('u', U), ('v', V))]
        m.alphas = samples(m, 'alpha', MORE, w) if has_alpha else [z3.BitVecVal(255, 8)] * w
        return IN, w, h, y, first, MORE if has_alpha else 0, OUT
    for m in execute(prepare):
        out = m.read(OUT, 4 * w)
        for x in range(w):
            at, side = x // 2, min(max(x // 2 + (1 if x % 2 else -1), 0), wide - 1)
            u, v = ([(fractions.Fraction(a * b, 16), whole(rows[row][column])) for row, a in ((near, 3), (far, 1)) for column, b in ((at, 3), (side, 1))]
                    for rows in m.colors)
            for result, exact in zip(out[4 * x:], video_color([(1, whole(m.light[x]))], u, v)):
                yield Near(result, exact, .54)
            yield out[4 * x + 3], m.alphas[x]


@proof('DECODER', (0,), (1,))
def lossy_seam(execute, outer):
    """The loop filter, section 15. In 15.2, `rough` is hev(), with a threshold that is less by one.
    The largest limit for the difference at the edge is 2 * 63 + 63 + 4."""
    def prepare(m):
        m.lines, (edge, *others) = samples(m, 'line', IN, 12 * 16), samples(m, 'limit', MORE, 3)
        m.limits = [z3.If(z3.ULT(edge, 193), edge, 193), *others]
        m.write(MORE, m.limits)
        return IN, MORE, ABOVE, outer
    c = lambda x: z3.If(x < -128, -128, z3.If(x > 127, 127, x))
    magnitude = lambda x: z3.If(x < 0, -x, x)
    first = 0 if outer else 4
    for m in execute(prepare):
        edge, interior, threshold = (z3.ZeroExt(8, x) for x in m.limits)
        out, seen = m.read(IN, 12 * 16), m.read(ABOVE, 3 * 16)
        yield from ((out[i], m.lines[i]) for i in range(12 * 16) if not first <= i // 16 < first + 8)
        for lane in range(16):
            old = [z3.SignExt(8, x ^ 128) for x in m.lines[16 * first + lane:][:8 * 16:16]]
            p3, p2, p1, p0, q0, q1, q2, q3 = old
            near = [magnitude(p1 - p0), magnitude(q1 - q0)]
            others = [magnitude(p3 - p2), magnitude(p2 - p1), magnitude(q3 - q2), magnitude(q2 - q1)]
            used, rough, change = seen[lane::16]
            fine = z3.And(magnitude(p0 - q0) * 2 + (magnitude(p1 - q1) >> 1) <= edge, *(x <= interior for x in near + others))
            hev = z3.Or(*(x >= threshold for x in near))
            yield from ((x, z3.If(y, z3.BitVecVal(255, 8), z3.BitVecVal(0, 8))) for x, y in ((used, fine), (rough, hev)))
            yield change, low8(c((c(p1 - q1) & (-1 if outer else z3.SignExt(8, rough))) + 3 * (q0 - p0))) & used
            # The numbers for rough edges, and for the others. If one of them isn't 0, the other one is.
            here, there = z3.SignExt(8, change & rough), z3.SignExt(8, change & ~rough)
            a = here if outer else z3.SignExt(8, change)
            down, up = c(a + 4) >> 3, c(a + 3) >> 3
            parts = [27 * there + 63 >> 7, 18 * there + 63 >> 7, 9 * there + 63 >> 7] if outer else [0, (down + 1 >> 1) & ~z3.SignExt(8, rough), 0]
            by = [0, parts[2], parts[1], up + parts[0], -down - parts[0], -parts[1], -parts[2], 0]
            yield from ((x, low8(c(before + more)) ^ 128) for x, before, more in zip(out[16 * first + lane::16], old, by))


# ---- Resizer ----
def surroundings(m, name):
    """The 13 pixels around a block, in the order that the encoder uses"""
    m.left, m.above = samples(m, f'left{name}', IN, 4), samples(m, f'above{name}', IN, 8)
    m.corner = m.unknown(f'corner{name}', 8)
    m.write(IN, [m.left[3], *m.left[::-1], m.corner, *m.above, m.above[7], m.above[7]])


def predictions(m):
    """All predictions from them, for the bytes of blocks"""
    for mode in MODES:
        block = subblock(mode, [*map(whole, m.left)], whole(m.corner), [*map(whole, m.above)])
        yield [low8(block[i % 4][i // 4]) for i in range(16)]


@proof('LOSSY', *((mode,) for mode in MODES))
def lossy_prediction(execute, mode):
    def prepare(m):
        surroundings(m, '')
        return IN, OUT, MODES.index(mode)
    for m in execute(prepare):
        yield from zip(m.read(OUT, 16), [*predictions(m)][MODES.index(mode)])


def smaller(a, b):
    return z3.If(a < b, a, b)


def squares(a, b):
    """The sum of squared differences between samples"""
    return z3.Sum([(whole(x) - whole(y)) * (whole(x) - whole(y)) for x, y in zip(a, b)])


@proof('LOSSY')
def lossy_submode(execute):
    """The mode with the smallest error, which also has a price for each one.
    The four lowest bits of these numbers are the mode."""
    def prepare(m):
        surroundings(m, '')
        m.source = samples(m, 's', ABOVE, 16)
        m.prices = [z3.Concat(m.unknown(f'price{mode}', 24), z3.BitVecVal(mode, 4)) for mode in range(10)]
        m.prices = [z3.ZeroExt(4, price) for price in m.prices]
        m.write(MORE, [*m.prices, 1 << 30, 1 << 30], 32)
        return IN, ABOVE, MORE, OUT
    for m in execute(prepare):
        blocks = [used_later(m.read(OUT + 16 * mode, 16)) for mode in range(10)]
        for block, exact in zip(blocks, predictions(m)):
            yield from zip(block, map(whole, exact))
        costs = [(squares(m.source, block) << 4) + price for block, price in zip(blocks, m.prices)]
        # The smallest one, in the order of the code: the solver finds it hard to see that others are the same.
        a, b, c, d = (functools.reduce(smaller, costs[k::4]) for k in range(4))
        yield m.returned, smaller(smaller(a, c), smaller(b, d))


@proof('LOSSY', (2,), (4,))
def lossy_errors(execute, n):
    """The errors of the average, TrueMotion, and copies of the pixels above and
    to the left"""
    size = 4 * n
    places = [(4 * (block // n) + i % 4, 4 * (block % n) + i // 4) for block in range(n * n) for i in range(16)]
    def prepare(m):
        m.above, m.left = samples(m, 'above', IN, size), samples(m, 'left', ABOVE, size + 1)
        m.source = [m.unknown(f's{i}', 8) for i in range(size * size)]
        m.write(MORE, [z3.ZeroExt(8, x) for x in m.source], 16)
        return IN, ABOVE, MORE, OUT, LAST, n
    for m in execute(prepare):
        corner, *left = m.left[::-1]
        average = z3.LShR(z3.Sum([*map(whole, m.above + left)]) + size, size.bit_length())
        averages, motion = used_later(m.read(OUT, 8, 16)), used_later(m.read(OUT + 16, size * size, 16))
        yield from ((x, average) for x in averages)
        for (y, x), result in zip(places, motion):
            yield result, whole(pixel(whole(left[y]) + whole(m.above[x]) - whole(corner)))
        rows, columns = [left[y] for y, _ in places], [m.above[x] for _, x in places]
        for result, prediction in zip(m.read(LAST, 4, 32), (averages[:1] * len(places), motion, columns, rows)):
            yield result, squares(m.source, prediction)


@proof('LOSSY')
def lossy_choice(execute):
    """The first one of four modes with the smallest sum. The errors of 256 pixels
    are below 2^24, and set_scores() makes even smaller prices from 16 bits."""
    def prepare(m):
        m.errors, m.prices = samples(m, 'error', IN, 4, 32, used=28), samples(m, 'price', ABOVE, 4, 32, used=28)
        return IN, ABOVE, OUT
    for m in execute(prepare):
        sums = [*map(operator.add, m.errors, m.prices)]
        least = functools.reduce(smaller, sums)
        yield m.read(OUT, 1, 32)[0], least
        first = z3.BitVecVal(3, 32)
        for i in (2, 1, 0):
            first = z3.If(sums[i] == least, z3.BitVecVal(i, 32), first)
        yield m.returned, first


def video(channel):
    """How much of blue, green and red is in brightness, from 16 to 235, or in
    the colors Cb and Cr, from 16 to 240 (BT.601), and what is added"""
    light = [fractions.Fraction(x, 1000) for x in (114, 587, 299)]
    if channel == 0:
        return [x * 219 / 255 for x in light], 16
    own = 0 if channel == 1 else 2
    return [((i == own) - x) * 224 / (2 * (1 - light[own]) * 255) for i, x in enumerate(light)], 128


@proof('LOSSY', (80, 0), (48, 1))
@relies('vp8/encoder.c', 'const int visible = s->alpha ? visibility(s->alpha + 16 * column, s->width, w, h) : 2;')
@relies('webp.c', 'return vp8_add(l->vp8, bgra, stride, w, h, l->opaque ? NULL : l->plane) ? 0 : 413;')
def lossy_import(execute, stride, planar):
    """The blocks of a macroblock: those of brightness in rows, then half as many
    in each direction for both colors. Their bytes are in columns. All pixels are
    opaque, or they have been made so."""
    def prepare(m):
        if planar:
            m.planes = [[samples(m, f'{name}{y}_', start + y * row, size) for y in range(size)]
                        for name, start, row, size in (('y', IN, stride, 16), ('u', ABOVE, stride // 2, 8), ('v', MORE, stride // 2, 8))]
            return IN, stride, OUT, ABOVE, MORE
        m.rows = [samples(m, f'x{y}_', IN + y * stride, 64) for y in range(16)]
        for y, row in enumerate(m.rows):
            m.write(IN + y * stride, [z3.BitVecVal(255, 8) if i % 4 == 3 else x for i, x in enumerate(row)])
        return IN, stride, OUT, 0, 0
    for m in execute(prepare):
        results = zip(m.read(OUT, 384), m.read(OUT + 384, 384, 16))
        for plane, n in enumerate((4, 2, 2)):
            for block, i in itertools.product(range(n * n), range(16)):
                y, x = 4 * (block // n) + i % 4, 4 * (block % n) + i // 4
                result, same = next(results)
                # One color is for two by two pixels.
                cells = [(y, x)] if plane == 0 else [(2 * y + i, 2 * x + k) for i in (0, 1) for k in (0, 1)]
                factors, start = video(plane)
                yield (result, m.planes[plane][y][x]) if planar else Near(result, Real([
                    (factor / len(cells), whole(m.rows[row][4 * column + c])) for row, column in cells for c, factor in enumerate(factors)], start), .5081)
                yield same, z3.ZeroExt(8, result)


@proof('LOSSY', *((16, h) for h in (1, 2, 16)), (1, 1), (5, 3), (8, 2), (15, 2))
def lossy_visible(execute, w, h):
    width = w + 5
    def prepare(m):
        m.alphas = [x for y in range(h) for x in samples(m, f'a{y}_', IN + y * width, w)]
        return IN, width, w, h
    for m in execute(prepare):
        number = lambda n: z3.BitVecVal(n, 32)
        yield m.returned, z3.If(z3.And(*(x == 255 for x in m.alphas)), number(2), z3.If(z3.Or(*(x != 0 for x in m.alphas)), number(1), number(0)))


@proof('LOSSY', (0,), (1,))
@relies('vp8/encoder.c', """
    vec *const near = &NEAR(m, i & 3, i >> 2);
    const vec e = edge_of(near);""")
@relies('vp8/encoder.c', """
    put_sides(m, NEAR(m, 3, 0), NEAR(m, 3, 1), NEAR(m, 3, 2), NEAR(m, 3, 3));
    m->left.y[16] = m->above_y[15];
    wasm_v128_store(m->above_y, bottom_row(&NEAR(m, 0, 3)));""")
def lossy_edges(execute, last):
    """What is around each block of a macroblock, section 12.3, and what is
    around the next macroblocks"""
    def prepare(m):
        m.line, m.left = samples(m, 'line', IN, 16 if last else 20), samples(m, 'left', ABOVE, 17)
        m.blocks = samples(m, 'x', MORE, 256)
        m.scratch(m.module.variables['current'].start, len(m.module.variables['current']))
        return IN, ABOVE, MORE, last, OUT, LAST
    for m in execute(prepare):
        *left, corner = m.left
        frame = {(-1, -1): corner, **{(-1, x): value for x, value in enumerate(m.line)}, **{(15 - i, -1): value for i, value in enumerate(left)}}
        frame |= {(4 * (block // 4) + i % 4, 4 * (block % 4) + i // 4): m.blocks[16 * block + i] for block in range(16) for i in range(16)}
        # The pixels to the upper right are always above the whole macroblock.
        # If there is no other one, they repeat its last pixel.
        right = [m.line[15]] * 4 if last else m.line[16:]
        for block in range(16):
            top, start = 4 * (block // 4), 4 * (block % 4)
            above = [frame[top - 1, start + i] for i in range(4)] + ([frame[top - 1, start + 4 + i] for i in range(4)] if start < 12 else right)
            side = [frame[top + i, start - 1] for i in range(4)]
            yield from zip(m.read(OUT + 16 * block, 16), [side[3], *side[::-1], frame[top - 1, start - 1], *above, above[7], above[7]])
        yield from zip(m.read(IN, 16), [frame[15, x] for x in range(16)])
        yield from zip(m.read(LAST, 16), [frame[15 - i, 15] for i in range(16)])


def exact_transform():
    """The inverse transform of section 14.4 with exact factors, which are
    sqrt(2) * cos(pi / 8) and sqrt(2) * sin(pi / 8): those of all coefficients
    for each pixel. Then the opposite."""
    c, s = (root(2) * cosine(k, 8) for k in (1, 3))
    one = [[1, c, 1, s], [1, s, -1, -c], [1, -s, -1, c], [1, -c, 1, -s]]
    rows = [[one[y][v] * one[x][h] / 8 for v in range(4) for h in range(4)] for y in range(4) for x in range(4)]
    inverse = [[x * 4 for x in column] for column in zip(*rows)]
    check_opposite(rows, inverse)
    return rows, inverse


# How large the coefficients of a transform can be, with their two fractional bits
FORWARD_MOST = 8162


@proof('LOSSY')
def lossy_forward(execute):
    """What the inverse transform makes the difference between two blocks from.
    Rows 0 and 1 are in pairs, and so are the other two."""
    _, inverse = exact_transform()
    def prepare(m):
        m.source, m.prediction = samples(m, 's', IN, 16), samples(m, 'p', ABOVE, 16)
        return IN, ABOVE, OUT
    for m in execute(prepare):
        out = m.read(OUT, 16, 16)
        for v, h in itertools.product(range(4), range(4)):
            row = inverse[4 * v + h]
            exact = [(sign * 4 * row[4 * (i % 4) + i // 4], whole(block[i])) for sign, block in ((1, m.source), (-1, m.prediction)) for i in range(16)]
            yield Near(out[8 * (v // 2) + 2 * h + v % 2], Real(exact), 2.08, -FORWARD_MOST, FORWARD_MOST)


@proof('LOSSY')
@relies('vp8/encoder.c', 'dc[i] = wasm_i16x8_extract_lane(c[0], 0);')
def lossy_averages(execute):
    """What the inverse transform of section 14.3 makes the averages from, and
    without their fractional bits"""
    one = [*zip(*(average_pass([int(i == k) for i in range(4)]) for k in range(4)))]
    check_opposite(one, [[fractions.Fraction(x, 4) for x in column] for column in zip(*one)])
    def prepare(m):
        m.values = samples(m, 'c', IN, 16, 16)
        m.assumed = [z3.And(-FORWARD_MOST <= signed(x), signed(x) <= FORWARD_MOST) for x in m.values]
        return IN, OUT
    for m in execute(prepare):
        out = m.read(OUT, 16, 16)
        for v, h in itertools.product(range(4), range(4)):
            # The inverse divides by 8, and twice by 4 less than it is multiplied here.
            total = z3.Sum([one[y][v] * one[x][h] * signed(m.values[4 * y + x]) for y in range(4) for x in range(4)])
            yield signed(out[4 * v + h]), total + 4 >> 3


# Section 14.1
DC_STEPS = [
    4, 5, 6, 7, 8, 9, 10, 10, 11, 12, 13, 14, 15, 16, 17, 17, 18, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 25, 25, 26, 27, 28, 29,
    30, 31, 32, 33, 34, 35, 36, 37, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58,
    59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88,
    89, 91, 93, 95, 96, 98, 100, 101, 102, 104, 106, 108, 110, 112, 114, 116, 118, 122, 124, 126, 128, 130, 132, 134, 136, 138,
    140, 143, 145, 148, 151, 154, 157]
AC_STEPS = [*range(4, 59), *range(60, 117, 2), *range(119, 174, 3), *range(177, 230, 4), 234, 239, 245, *range(249, 285, 5)]


def level_of(size, inverse, zone):
    """How many steps a coefficient of this size gets. The inverse of a step has
    15 fractional bits."""
    return (size - zone) * inverse + (1 << 14) >> 15


@proof('LOSSY')
@relies('vp8/encoder.c', """
    return reconstruct(wasm_i16x8_mul(l[0], q->step[0]), wasm_i16x8_mul(l[1], q->step[1]), predicted[0], predicted[1]);""")
@relies('vp8/encoder.c', """
    wasm_v128_store(wide, wasm_i16x8_mul(l[0], m->second.step[0]));
    wasm_v128_store(wide + 8, wasm_i16x8_mul(l[1], m->second.step[1]));""")
def lossy_quantize(execute):
    """What remains of the coefficients of a block, for tables with any steps,
    inverses and dead zones. lossy_steps() says what is in the real ones."""
    def prepare(m):
        # One more bit than FORWARD_MOST, for the averages
        m.values = samples(m, 'c', OUT, 16, 16, used=15)
        m.table = [[z3.ZeroExt(2, m.unknown(f'{name}{i}', 14)) for i in range(16)] for name in ('step', 'inverse', 'zone')]
        m.write(ABOVE, sum(m.table, []), 16)
        # Half of the examples only have small coefficients.
        m.choose = lambda bits=random.choice((4, 15)): {f'c{i}': random.getrandbits(bits) for i in range(16)}
        return OUT, ABOVE
    for m in execute(prepare):
        levels = []
        for value, step, inverse, zone, result in zip(m.values, *m.table, m.read(OUT, 16, 16)):
            levels.append(z3.Extract(15, 0, level_of(whole(z3.If(value < 0, -value, value)), whole(inverse), whole(zone))))
            yield result, z3.If(value < 0, -levels[-1], levels[-1]) * step
        yield m.returned, z3.If(z3.Or(*(level != 0 for level in levels)), z3.BitVecVal(1, 32), z3.BitVecVal(0, 32))


PLAIN_SCAN = 0, 1, 4, 8, 5, 2, 3, 6, 9, 12, 13, 10, 7, 11, 14, 15


def places_of_levels(paired):
    """Rows 0 and 1 can be in pairs, and then the other two."""
    return [x // 8 * 8 + 2 * (x % 4) + x // 4 % 2 if paired else x for x in PLAIN_SCAN]


def symbol(bits, row, vector):
    number = z3.BitVecVal(0, 32)
    return number + bits | (number + row) << 8 | (number + vector) << 24


# Section 13.2: the smallest level of each category from 7 on, and how many bits follow
CATEGORIES = (7, 2), (11, 3), (19, 4), (35, 5), (67, 11)


@proof('LOSSY', (1, 3, 0), (1, 2, 1), (0, 1, 2), (1, 0, 0), (1, 0, 2))
def lossy_symbols(execute, paired, kind, context):
    """Section 13: which questions a block answers, with which chances. A symbol has the
    number of its bits, a row that stands for the answers, and the vector of its
    chances. Each one is for a level, its sign, and whether others follow. For large
    ones it only has the category, and lossy_categories() is about the rest."""
    first = int(kind == 0)  # The first level is elsewhere.
    def prepare(m):
        m.levels = [z3.ZeroExt(4, m.unknown(f'l{n}', 12)) if n >= first else z3.BitVecVal(0, 16) for n in range(16)]
        m.signs = [m.unknown(f's{n}', 1) for n in range(16)]
        # Many examples have small levels, and zeros at the end.
        m.choose = lambda bits=random.choice((0, 1, 2, 3, 4, 8, 12)), end=random.randrange(17): {f'l{n}': random.getrandbits(bits) if first <= n < end else 0 for n in range(first, 16)}
        for level, sign, place in zip(m.levels, m.signs, places_of_levels(paired)):
            m.write(IN + 2 * place, [z3.If(sign == 1, -level, level)], 16)
        m.scratch(OUT, 4 * (1 + 16 * 5 + 32))
        m.scratch(m.module.variables['ending_row'].start, len(m.module.variables['ending_row']))
        m.added = z3.BitVecVal(0, 32)
        def complete_large(s, *_):
            m.added = whole(m.unknown('added', 7))  # The proofs about memory know that there are at most 64.
            return m.added
        m.replaced['complete_large'] = complete_large
        return IN, OUT, paired, kind, context
    for m in execute(prepare):
        number = lambda x: z3.BitVecVal(x, 32)
        levels, count = list(map(whole, m.levels)), number(0)
        for n, level in enumerate(levels):
            count = z3.If(level != 0, number(n + 1), count)
        some = z3.If(count != 0, number(1), number(0))
        words = m.read(OUT, 17 - first, 32)
        yield words[0], symbol(1, 64 + 4 * context + 2 * some, 192 + 3 * kind)
        before = number(context)
        for word, level, sign, n in zip(words[1:], levels[first:], m.signs[first:], range(first, 16)):
            # 1, 2, 4, 5, 5, 6 and 6 questions about a small level, one about the sign, and one about others. The last place needs none.
            bits, category = number(1), level
            for size, total in enumerate((4, 6, 7, 7, 8, 8), 1):
                bits = z3.If(level == size, number(total - (n == 15)), bits)
            for i, (smallest, _) in enumerate(CATEGORIES):
                bits, category = (z3.If(z3.UGE(level, smallest), number(x), y) for x, y in ((5 if i == 0 else 6, bits), (7 + i, category)))
            ending = z3.If(count == n + 1, number(96 if n == 15 else 32), number(0))
            yield z3.Implies(z3.ULT(number(n), count), word == symbol(bits, 2 * category + z3.If(level == 0, number(0), whole(sign)) + ending, 3 * (16 * kind + n) + before))
            before = z3.If(z3.UGT(level, 2), number(2), level)
        added = z3.If(z3.Or(*(z3.UGE(level, 7) for level in levels)), m.added, number(0))
        yield m.returned, (1 + count - (some if first else 0) + added) << 1 | some


@proof('LOSSY', (1, 0, {1: 4, 9: 0}, 12), (0, 0, {0: 1, 1: 2, 7: 3, 15: 4}, 15), (1, 0, {n: (n + n // 5) % 5 for n in range(16)}, 15),
       (1, 0, {n: 4 for n in range(16)}, 15), (1, 1, {15: 0}, 15), (0, 0, {0: 3, 3: 1}, 3))
def lossy_categories(execute, paired, first, large, last):
    """Section 13.2: after the category of a level come its last bits, then its sign and
    whether others follow. The other symbols stay in their order."""
    def prepare(m):
        levels = [CATEGORIES[large[n]][0] + z3.ZeroExt(16 - CATEGORIES[large[n]][1], m.unknown(f'l{n}', CATEGORIES[large[n]][1])) if n in large
                  else z3.ZeroExt(14, m.unknown(f'l{n}', 2)) for n in range(16)]
        m.levels = levels
        for level, place in zip(levels, places_of_levels(paired)):
            m.write(ABOVE + 2 * place, [level], 16)
        # What lossy_symbols() is about, for the levels from the first one on
        m.signs, m.vectors, m.symbols = [m.unknown(f's{n}', 1) for n in range(16)], samples(m, 'v', MORE, 16), []
        for n in range(first, 16):
            row = [z3.BitVecVal(0 if n != last else 3 if n == 15 else 1, 3), z3.BitVecVal(7 + large[n], 4) if n in large else m.unknown(f'c{n}', 4), m.signs[n]]
            m.symbols.append(z3.Concat(m.vectors[n], z3.BitVecVal(0, 8), *row, m.unknown(f'b{n}', 8)))
        # Something is behind them.
        m.write(IN, [*m.symbols, m.unknown('behind', 32)][:16], 32)
        m.scratch(IN + 4 * len(m.symbols), 4 * (16 * 5 + 32 - len(m.symbols)))
        return IN, ABOVE, paired, first
    for m in execute(prepare):
        exact = []
        for n, old in enumerate(m.symbols, first):
            exact.append(old)
            if n in large:
                more, rest = CATEGORIES[large[n]][1], whole(m.levels[n]) - CATEGORIES[large[n]][0]
                exact += [symbol(more, 165 + (1 << more) + rest, 204 + large[n])] if more < 11 else \
                    [symbol(4, 181 + z3.LShR(rest, 7), 208), symbol(4, 181 + (z3.LShR(rest, 3) & 15), 209), symbol(3, 173 + (rest & 7), 210)]
                exact.append(symbol(1 if n == 15 else 2, 24 + 2 * (2 if n == 15 else n == last) + whole(m.signs[n]), whole(m.vectors[n])))
        yield m.returned, z3.BitVecVal(len(exact) - len(m.symbols), 32)
        yield from zip(m.read(IN, len(exact), 32), exact)


def good_numbers(step, part, most):
    """The inverse and the dead zone for a step, which is a part of it. With them,
    every coefficient up to this size gets a level that the format has (section
    13.2), and is at most half a step away from it, and the dead zone more where
    that makes it smaller. Both numbers are rounded, which adds a bit."""
    inverse, zone = (int(x + fractions.Fraction(1, 2)) for x in (fractions.Fraction(1 << 15, step), part * step))
    limit = int(((part + fractions.Fraction(1, 2)) * step + fractions.Fraction(1, 2)) * 65536)
    first = 0
    while first <= most:
        # The sizes from the first to the last one have the same level. If these two are near enough, all between them are.
        level = level_of(first, inverse, zone)
        last = min(zone + ((level + 1 << 15) - (1 << 14) - 1) // inverse, most)
        for size in (first, last):
            if not (0 <= level <= 2114 and level_of(size, inverse, zone) == level and abs(size - level * step) * 65536 <= limit + size * step):
                raise ValueError(f'a coefficient of {size} gets the level {level} with a step of {step}')
        first = last + 1
    return inverse, zone


@proof('LOSSY', *((first,) for first in range(0, 128, 16)))
def lossy_steps(execute, first):
    """The steps of section 14.1 for each quality, and good numbers for them. The
    dead zones are 1/8 for averages, 1/20 for other coefficients of brightness,
    and 6/100 for colors."""
    eighth, twentieth, colors = fractions.Fraction(1, 8), fractions.Fraction(1, 20), fractions.Fraction(6, 100)
    for index in range(first, first + 16):
        def prepare(m):
            m.scratch(LAST, 1 << 15)
            costs = m.module.variables['submode_cost']  # They have nothing to do with steps.
            m.write(costs.start, [0] * len(costs))
            return LAST, index, OUT
        dc, ac = DC_STEPS[index], AC_STEPS[index]
        light = [(dc, eighth), (ac, twentieth)]
        # Averages of averages have no fractional bits, others have two. The step for colors can be a bit smaller.
        averages = [(2 * dc, eighth), (max(ac * 155 // 100, 8), eighth)]
        blocks = [(light, 4), (light, 4), (averages, 1), ([(min(DC_STEPS[max(index - 2, 0)], 132), colors), (ac, colors)], 4)]
        for m in execute(prepare):
            for kind, (steps, scale) in enumerate(blocks):
                rows = [(step, *good_numbers(scale * step, part, 2 * FORWARD_MOST if scale == 1 else FORWARD_MOST)) for step, part in steps]
                if kind == 1:
                    rows[0] = 0, 0, rows[0][2]  # code_large() has these averages elsewhere.
                # The step of the average, and 15 times the other one. Then the inverses and the dead zones
                for result, (first, others) in zip(m.read(OUT + 96 * kind, 3, 256), zip(*rows)):
                    yield result, z3.BitVecVal(sum(x << 16 * i for i, x in enumerate([first] + [others] * 15)), 256)


@proof('WEBP', (1, 1), (5, 3), (8, 1), (10, 1), (16, 2), (25, 1), (35, 1))
def webp_opaque(execute, w, h):
    stride = 4 * w + 8
    def prepare(m):
        m.rows = [samples(m, f'x{y}_', IN + y * stride, 4 * w) for y in range(h)]
        return IN, stride, w, h
    for m in execute(prepare):
        opaque = z3.And(*(alpha == 255 for row in m.rows for alpha in row[3::4]))
        yield m.returned, z3.If(opaque, z3.BitVecVal(1, 32), z3.BitVecVal(0, 32))


@proof('WEBP', (1, 1), (5, 3), (8, 1), (10, 1), (16, 2), (35, 2))
def webp_alpha(execute, w, h):
    stride = 4 * w + 8
    def prepare(m):
        m.rows = [samples(m, f'x{y}_', IN + y * stride, 4 * w) for y in range(h)]
        return IN, stride, w, h, OUT
    for m in execute(prepare):
        yield from zip(m.read(OUT, w * h), (alpha for row in m.rows for alpha in row[3::4]))


@proof('WEBP', (0,), (1,))
def webp_visible(execute, none):
    """The opaque pixels among 16, or nothing. The result has a bit for each opaque one."""
    def prepare(m):
        m.row = samples(m, 'x', IN, 16, 32)
        return OUT, IN, none
    for m in execute(prepare):
        opaque = [z3.Extract(31, 24, x) == 255 for x in m.row]
        zero = z3.BitVecVal(0, 32)
        yield from zip(m.read(OUT, 16, 32), (zero if none else z3.If(o, x, zero) for x, o in zip(m.row, opaque)))
        yield m.returned, z3.ZeroExt(16, z3.Concat(*(z3.If(o, z3.BitVecVal(1, 1), z3.BitVecVal(0, 1)) for o in opaque[::-1])))


# ---- GIF: https://www.w3.org/Graphics/GIF/spec-gif89a.txt ----

def marks_of(pairs):
    """marks.h: a bit for each pixel that differs, the first one in the lowest bit"""
    return z3.Concat(*(z3.If(new != old, z3.BitVecVal(1, 1), z3.BitVecVal(0, 1)) for new, old in list(pairs)[::-1]))


@proof('GIF_ROWS', (0,), (1,))
def gif_blend(execute, same):
    """Section 23: a pixel with the transparent index leaves what is below it. These
    pixels are zero here, and all others are opaque. The row below can be the one
    that changes."""
    def prepare(m):
        m.row, m.old = samples(m, 'x', IN, 16, 32), samples(m, 'old', OUT, 16, 32)
        m.base = m.old if same else samples(m, 'base', ABOVE, 16, 32)
        return OUT, OUT if same else ABOVE, IN, LAST
    for m in execute(prepare):
        new = [z3.If(x == 0, below, x) for x, below in zip(m.row, m.base)]
        yield from zip(m.read(OUT, 16, 32), new)
        yield m.read(LAST, 1, 16)[0], marks_of(zip(new, m.old))


def restored(execute, groups, bits):
    n = 16 * groups
    def prepare(m):
        m.old, m.base = samples(m, 'old', OUT, n, bits), samples(m, 'base', ABOVE, n, bits)
        return OUT, ABOVE, LAST, groups
    for m in execute(prepare):
        yield from zip(m.read(OUT, n, bits), m.base)
        for i, marks in enumerate(m.read(LAST, groups, 16)):
            yield marks, marks_of(list(zip(m.base, m.old))[16 * i:16 * i + 16])


@proof('GIF_ROWS', (1,), (2,))
def gif_restore(execute, groups):
    """The row becomes the one without the last frame."""
    yield from restored(execute, groups, 32)


@proof('GIF_ROWS', (1,), (3,))
def gif_restore_indices(execute, groups):
    yield from restored(execute, groups, 8)


@proof('GIF_ROWS', *((groups, transparent, same) for groups in (1, 4, 5) for transparent in (-1, 0, 7, 255) for same in (0, 1)))
def gif_indices(execute, groups, transparent, same):
    """The same as gif_blend() for a canvas of indices"""
    n = 16 * groups
    def prepare(m):
        m.row, m.old = samples(m, 'x', IN, n), samples(m, 'old', OUT, n)
        m.base = m.old if same else samples(m, 'base', ABOVE, n)
        return OUT, OUT if same else ABOVE, IN, LAST, groups, transparent
    for m in execute(prepare):
        new = [z3.If(x == transparent, below, x) if transparent >= 0 else x for x, below in zip(m.row, m.base)]
        yield from zip(m.read(OUT, n), new)
        for i, marks in enumerate(m.read(LAST, groups, 16)):
            yield marks, marks_of(list(zip(new, m.old))[16 * i:16 * i + 16])


@proof('GIF_ROWS', *((*span, transparent, same) for span in ((3, 19), (0, 20), (5, 32), (7, 45), (8, 24)) for transparent in (-1, 7) for same in (0, 1)))
def gif_index_ends(execute, x, end, transparent, same):
    """The same for the first and the last 16 pixels from x to `end`, except where they
    begin or end with a group. Pixels which are the same already don't lose their marks."""
    n, words = end - x, (end + 15) // 16
    parts = [i for i in range(n) if x % 16 and i < 16 or end % 16 and i >= n - 16]
    def prepare(m):
        m.row, m.old, m.marks = samples(m, 'x', IN, n), samples(m, 'old', OUT + x, n), samples(m, 'mark', LAST, words, 16)
        m.base = m.old if same else samples(m, 'base', ABOVE + x, n)
        return OUT, OUT if same else ABOVE, IN, x, end, LAST, transparent
    for m in execute(prepare):
        new = [z3.If(i == transparent, below, i) if transparent >= 0 else i for i, below in zip(m.row, m.base)]
        yield from ((result, new[i] if i in parts else m.old[i]) for i, result in enumerate(m.read(OUT + x, n)))
        for word, marks in enumerate(m.read(LAST, words, 16)):
            for bit in range(16):
                i = 16 * word + bit - x
                changed = new[i] != m.old[i] if i in parts else z3.BoolVal(False)
                yield z3.Extract(bit, bit, marks), z3.If(changed, z3.BitVecVal(1, 1), z3.Extract(bit, bit, m.marks[word]))


@proof('MARKS', *((rows, end + 1, start, end) for rows in (1, 2, 3, 5, 6, 8, 9, 11) for start, end in ((0, 1), (1, 6), (0, 8), (2, 11), (0, 17), (2, 2))),
       *((rows, 1, 0, 1) for rows in (1, 3, 4, 5, 8, 11, 12, 15)))
def marks_join(execute, rows, stride, start, end):
    """marks.c: a mark in any of the rows. Other words stay as they are."""
    def prepare(m):
        m.rows = [samples(m, f'x{y}_', IN + 2 * y * stride, end, 16) for y in range(rows)]
        m.old = samples(m, 'old', OUT, end, 16)
        return IN, stride, rows, start, end, OUT
    for m in execute(prepare):
        for i, result in enumerate(m.read(OUT, end, 16)):
            yield result, functools.reduce(lambda a, b: a | b, (row[i] for row in m.rows)) if i >= start else m.old[i]


# ---- Resizer: resize.c ----
#
# A new pixel is a weighted mean of the pixels below it. Where these are
# translucent, the weight of a color is also its alpha. Pixels without any alpha
# have no color. Results are the nearest numbers, except that floats can be wrong
# by some millionths, which only matters between two of them.

TOP, OPAQUE_MOST, LANCZOS_ONE = 1 << 15, 257, 1 << 14


def mean_color(out, alpha, colors, alphas, error=CLOSE):
    """Statements about the three colors of a pixel: means whose weights are
    alphas, all of them as Weighted. The first one is only about its alpha."""
    yield alpha
    for result, color in zip(out, colors):
        yield Near(result, Real([(1, Share(255, color, alphas, 255))]), error, where=alpha)
        yield z3.Or(out[3] != 0, result == 0)


@proof('RESIZE', (0, 0, 'opaque', 'opaque', 'opaque'), (0, 1, 'opaque'), (1, 0, 'opaque', 'opaque'), (1, 1, 'hidden'), (1, 0, 'any'),
       (1, 1, 'any', 'opaque'), (1, 0, 'hidden', 'any'))
def resize_half(execute, clear, held, *groups):
    """Each new pixel is the mean of two by two. Four of them make a group:
    opaque, invisible, or neither of both. The first row can be a held one."""
    n = 4 * len(groups)
    def prepare(m):
        rows = samples(m, 'a', IN, 8 * n), samples(m, 'b', ABOVE, 8 * n)
        for start, row in zip((IN, ABOVE), rows):
            for x in range(2 * n):
                if groups[x // 8] != 'any':
                    row[4 * x + 3] = z3.BitVecVal(255 if groups[x // 8] == 'opaque' else 0, 8)
            m.write(start, row)
        m.pixels = [[row[8 * i + 4 * k:][:4] for row in rows for k in (0, 1)] for i in range(n)]
        for i, group in enumerate(groups):
            if group == 'any':
                alphas = [p[3] for pixel in m.pixels[4 * i:4 * i + 4] for p in pixel]
                m.assumed += [z3.Or(*(a != 255 for a in alphas)), z3.Or(*(a != 0 for a in alphas))]
        return *((ABOVE, IN, 0) if held else (IN, 0, ABOVE - IN)), OUT, n, clear
    for m in execute(prepare):
        for i, four in enumerate(m.pixels):
            out = m.read(OUT + 4 * i, 4)
            alphas = Weighted([(whole(p[3]), z3.BitVecVal(255, 32)) for p in four], 4 * 255)
            alpha = Near(out[3], Real([(fractions.Fraction(1, 4 * 255), alphas)]), CLOSE)
            if groups[i // 4] == 'any':
                yield from mean_color(out, alpha, [Weighted([(whole(p[3]), whole(p[c])) for p in four], 4 * 255) for c in range(3)], alphas)
                continue
            yield alpha
            for c in range(3):
                yield Near(out[c], Real([(.25, whole(p[c])) for p in four]), CLOSE) if groups[i // 4] == 'opaque' else (out[c], z3.BitVecVal(0, 8))


@proof('RESIZE', *((n, start) for n in (1, 2, 4) for start in (0, 1)))
def resize_add(execute, n, start):
    """Rows times weights, in sums of 16 bits from -32768 on. These don't
    overflow as long as all weights of rows together are at most 257."""
    for w in (0, 4, 8):
        def prepare(m):
            m.rows, m.weights = samples(m, 'x', IN, n * 4 * w), samples(m, 'w', ABOVE, n, 16)
            m.sums = samples(m, 'sum', OUT, 4 * w, 16) if not start else [z3.BitVecVal(TOP, 16)] * (4 * w)
            return IN, 4 * w, ABOVE, n, OUT, w, start
        for m in execute(prepare):
            for i, (result, before) in enumerate(zip(m.read(OUT, 4 * w, 16), m.sums)):
                yield result, before + z3.Sum([weight * z3.ZeroExt(8, x) for weight, x in zip(m.weights, m.rows[i::4 * w])])


def weighted_channel(row, i, weight):
    """Part of the sum for a channel, which gets multiplied by alpha"""
    return Real([(fractions.Fraction(weight, 255), whole(row[i | 3]) * (255 if i % 4 == 3 else whole(row[i])))])


@proof('RESIZE', *((least, start) for least in range(1, 255, 32) for start in (0, 1)))
def resize_add_clear(execute, least, start):
    """A row with colors times alpha, and alpha itself times 255, all divided by
    255. One weight at a time. The errors are why the weights have a sum of 254
    at most: with 254 rows, sums are up to 254 * 256.5 < 65536."""
    for weight, w in [*((1, 8) for _ in range(least == 1)), *((weight, 4) for weight in range(least, min(least + 32, 255)))]:
        def prepare(m):
            m.row = samples(m, 'x', IN + 80, 4 * w)
            m.write(ABOVE, [weight], 16)
            m.sums = samples(m, 'sum', OUT, 4 * w, 16) if not start else [z3.BitVecVal(TOP, 16)] * (4 * w)
            return IN, 80, ABOVE, OUT, w, start
        for m in execute(prepare):
            for i, (result, before) in enumerate(zip(m.read(OUT, 4 * w, 16), m.sums)):
                yield Near(result - before, weighted_channel(m.row, i, weight), 1.5, high=65535)


@proof('RESIZE', *((least, start) for least in range(1, 255, 32) for start in (0, 1)))
def resize_add_clear_again(execute, least, start):
    """The same row again and again adds that many times what it adds once, with
    the same errors."""
    for weight, w in [*((1, w) for w in (0, 8) if least == 1), *((weight, 4) for weight in range(least, min(least + 32, 255)))]:
        def prepare(m):
            m.row = samples(m, 'x', IN, 4 * w)
            m.write(ABOVE, [weight], 16)
            m.sums = samples(m, 'sum', OUT, 4 * w, 16) if not start else [z3.BitVecVal(TOP, 16)] * (4 * w)
            m.again = m.unknown('again', 32)
            m.assumed = [m.again >= 1, m.again <= 254 // weight]
            return IN, ABOVE, OUT, OUT + 64, w, start, m.again
        for m in execute(prepare):
            for i, (result, before, once) in enumerate(zip(m.read(OUT, 4 * w, 16), m.sums, m.read(OUT + 64, 4 * w, 16))):
                once -= z3.BitVecVal(TOP, 16)
                yield Near(once, weighted_channel(m.row, i, weight), 1.5, high=65535)
                yield result, before + z3.Extract(15, 0, m.again) * once


@proof('RESIZE')
def resize_kind(execute):
    """Whether all pixels are opaque, some are zero, or others are neither"""
    for w in range(10):
        def prepare(m):
            m.pixels = samples(m, 'x', IN, w, 32)
            return IN, w
        for m in execute(prepare):
            opaque = [z3.UGE(x, 0xff000000) for x in m.pixels]
            plain = [z3.Or(a, x == 0) for a, x in zip(opaque, m.pixels)]
            yield m.returned, z3.If(z3.And(*opaque), z3.BitVecVal(0, 32), z3.If(z3.And(*plain), z3.BitVecVal(1, 32), z3.BitVecVal(2, 32)))


@proof('RESIZE')
def resize_same(execute):
    """Whether all pixels of two rows are the same"""
    for w in (1, 3, 16, 18):
        def prepare(m):
            m.last, m.row = samples(m, 'last', IN, w, 32), samples(m, 'x', IN + 4 * w + 8, w, 32)
            return IN, 4 * w + 8, w
        for m in execute(prepare):
            yield m.returned, z3.If(z3.And(*(a == b for a, b in zip(m.row, m.last))), z3.BitVecVal(1, 32), z3.BitVecVal(0, 32))


def padded(n):
    """The number of new pixels in a table"""
    return (n + 3) // 4 * 4


def pairs_of(m, each, n, negative):
    """A table of weights at ABOVE. Each of n new pixels takes them in another
    order, for other pixels of the source, which have 8 bytes. Returns the weights
    and the numbers of these pixels for each new one."""
    used = 16 if negative else 15
    weights = [m.unknown(f'w{i}', used) for i in range(2 * each)]
    stored = weights if negative else [z3.ZeroExt(1, x) for x in weights]
    m.weights = [signed(x) if negative else whole(x) for x in weights]
    table = []
    for x in range(n):
        order = [(2 * i + k + x) % (2 * each) for i in range(each) for k in (0, 1)]
        places = [(3 * x + 2 * i) % (2 * each + 5) + k for i in range(each) for k in (0, 1)]
        for i in range(each):
            at = ABOVE + 8 * (x * each + i)
            m.write(at, [8 * places[2 * i]], 32)
            m.write(at + 4, [stored[k] for k in order[2 * i:2 * i + 2]], 16)
        table.append([(m.weights[k], place) for k, place in zip(order, places)])
    return table


def some_weights(count, total):
    """Random whole numbers with this sum"""
    cuts = sorted(random.randint(0, total) for _ in range(count - 1))
    return [b - a for a, b in zip([0, *cuts], [*cuts, total])]


@proof('RESIZE', *((clear, *case) for clear in (0, 1) for case in ((1, 0), (2, 0), (5, 0), (1, 1))))
@relies('resize.c', 'COLUMNS_MOST = 1 << 14, OPAQUE_MOST = 257, CLEAR_MOST = 254')
@relies('test/weights.c', 'if (sum < 1 || sum > most || (exact && sum != areas_sum(&axis)))')
def resize_finish(execute, clear, each, points):
    """Sums of columns, divided by all weights. These are not negative, and have
    the same sum for each new pixel. Each sum of rows is at most 255 times their
    weights if all of them were opaque. If a new pixel only takes some points of the
    source, the code gets the sum of weights in another way."""
    for n in (0, 4, 7) if each == 1 and not points else (4,):
        def prepare(m):
            m.table = pairs_of(m, each, padded(n), False)[:n]
            m.scratch(OUT + 4 * n, 4 * (-n % 4))
            m.sums = [m.unknown(f'sum{i}', 16) for i in range(4 * (2 * each + 6))]
            m.write(IN, [x ^ TOP for x in m.sums], 16)
            m.down, m.across = m.unknown('down', 9), z3.Sum(m.weights)
            m.down = z3.ZeroExt(23, m.down)
            m.assumed = [m.down >= 1, m.down <= OPAQUE_MOST, m.across >= 1, m.across <= 1 << 14]
            m.assumed += [whole(x) <= 255 * m.down for x in m.sums] if not clear else []
            def choose():
                down, total = random.randint(1, 257), random.randint(1, 1 << 14)
                return {'down': down, **{f'w{i}': x for i, x in enumerate(some_weights(2 * each, total))},
                        **{f'sum{i}': random.choice((0, 255 * down, random.randint(0, 255 * down))) for i in range(len(m.sums))}}
            m.choose = choose
            return IN, ABOVE, each, m.down, m.across, points, OUT, n, clear
        for m in execute(prepare):
            for x, places in enumerate(m.table):
                out = m.read(OUT + 4 * x, 4)
                sums = [Weighted([(weight, whole(m.sums[4 * at + c])) for weight, at in places], 1 << 14) for c in range(4)]
                all = Weighted([(weight, m.down) for weight, _ in places], 1 << 14)
                means = [Near(x, Real([(1, Share(1, total, all, 255))]), CLOSE) for x, total in zip(out, sums)]
                if clear:
                    yield from mean_color(out, means[3], sums[:3], sums[3])
                else:
                    yield from means[:3]
                    yield out[3], z3.BitVecVal(255, 8)


@proof('RESIZE', (0,), (1,))
def resize_widen(execute, alpha):
    """Colors with 16 bits, or colors times alpha minus 32768. An alpha itself
    counts as 255 then."""
    for w in range(10):
        def prepare(m):
            m.pixels = samples(m, 'x', IN, 4 * w)
            m.scratch(OUT + 8 * w, 8 * (-w % 4))
            return IN, OUT, w, alpha
        for m in execute(prepare):
            for i, (result, x) in enumerate(zip(m.read(OUT, 4 * w, 16), m.pixels)):
                x = z3.BitVecVal(255, 16) if i % 4 == 3 else z3.ZeroExt(8, x)
                yield result, x * z3.ZeroExt(8, m.pixels[i | 3]) - TOP if alpha else x


@relies('test/weights.c', 'if (all > 2 * ONE)')
def lanczos_weights(m, count):
    """Weights as in the tables of lanczos.c, some of which are negative. Their
    absolute values have a sum of at most 2^15, so no sum of products overflows.
    The kernel itself leads to 1.59 * 2^14 at most, at any place."""
    def choose():
        total = random.randint(LANCZOS_ONE, 2 * LANCZOS_ONE)
        return {f'w{i}': random.choice((1, 1, -1)) * x for i, x in enumerate(some_weights(count, total))}
    m.choose = choose
    m.assumed = [z3.Sum([z3.If(x < 0, -x, x) for x in m.weights]) <= 2 * LANCZOS_ONE]


@proof('RESIZE', *((alpha, each) for alpha in (0, 1) for each in (1, 2, 5)))
def resize_columns(execute, alpha, each):
    """Sums of columns with weights whose own sum is 2^14. The results have 6
    more bits than colors, or a quarter of the products with alpha, for which the
    weights take 2^14 * 32768 away."""
    for n in (0, 2, 3) if each == 1 else (2,):
        def prepare(m):
            m.table = pairs_of(m, each, padded(n), True)[:n]
            m.scratch(OUT + 8 * n, 8 * (n % 2))
            m.pixels = samples(m, 'x', IN, 4 * (2 * each + 6), 16)
            lanczos_weights(m, 2 * each)
            return IN, ABOVE, each, OUT, n, alpha
        for m in execute(prepare):
            for x, places in enumerate(m.table):
                for c, result in enumerate(m.read(OUT + 8 * x, 4, 16)):
                    total = Weighted([(weight, signed(m.pixels[4 * at + c])) for weight, at in places], 2 * LANCZOS_ONE)
                    exact = Real([(fractions.Fraction(1, 65536 if alpha else 256), total)], fractions.Fraction(TOP * LANCZOS_ONE, 65536) if alpha else 0)
                    yield Near(result, exact, .5, low=-32768, high=32767)


@proof('RESIZE', *((alpha, each) for alpha in (0, 1) for each in (1, 2, 3)))
def resize_down(execute, alpha, each):
    """Sums of rows from resize_columns(), for new pixels"""
    for n in (0, 4, 7) if each == 1 else (4,):
        def prepare(m):
            pairs_of(m, each, 1, True)
            m.rows = [samples(m, f'row{j}_', IN + 8 * j * padded(n), 4 * padded(n), 16) for j in range(2 * each)]
            m.scratch(OUT + 4 * n, 4 * (-n % 4))
            lanczos_weights(m, 2 * each)
            return IN, ABOVE, each, OUT, n, alpha
        for m in execute(prepare):
            for x in range(n):
                out = m.read(OUT + 4 * x, 4)
                sums = [Weighted([(weight, signed(row[4 * x + c])) for weight, row in zip(m.weights, m.rows)], 2 * LANCZOS_ONE) for c in range(4)]
                if alpha:
                    yield from mean_color(out, Near(out[3], Real([(fractions.Fraction(1, 255 * 4096), sums[3])]), .501), sums[:3], sums[3])
                else:
                    yield from (Near(result, Real([(fractions.Fraction(1, 1 << 20), total)]), .5) for result, total in zip(out[:3], sums))
                    yield out[3], z3.BitVecVal(255, 8)


def surrounding(rect, changes):
    """The smallest rectangle around all pixels which have changed. It is zero
    if there are none. Each change has a column, a row and a condition."""
    zero = z3.BitVecVal(0, 32)
    def end(axis, last):
        result = zero
        for place in sorted(changes, key=lambda change: change[axis], reverse=not last):
            result = z3.If(place[2], z3.BitVecVal(place[axis], 32), result)
        return result
    for axis in (0, 1):
        yield rect[axis], end(axis, False)
        yield rect[axis + 2], z3.If(z3.Or(*(x[2] for x in changes)), end(axis, True) - end(axis, False) + 1, zero)


def oriented(orientation, x, y, w, h):
    """Where the pixel in column x and row y belongs, for each value of the tag
    Orientation in EXIF, and the size of the picture"""
    left, up = w - 1 - x, h - 1 - y
    return {1: (x, y), 2: (left, y), 3: (left, up), 4: (x, up), 5: (y, x), 6: (up, x), 7: (up, left), 8: (y, left)}[orientation], \
        (h, w) if orientation >= 5 else (w, h)


@proof('RESIZE', *((orientation, w, ()) for orientation in range(1, 9) for w in ((1, 2, 5, 8) if orientation == 1 else (1, 3))),
       (2, 8, ()), (1, 3, (1, 0, 1, 1)), (6, 3, (0, 2, 3, 1)))
def resize_place(execute, orientation, w, changed):
    """A row goes to its place, and the smallest rectangle around all pixels
    which have changed so far is noted."""
    h, y = 3, 1
    def prepare(m):
        m.row, m.old = samples(m, 'x', IN, w, 32), samples(m, 'old', OUT, w * h, 32)
        m.write(LAST, changed or [0] * 4, 32)
        return IN, OUT, w, h, y, orientation, LAST
    for m in execute(prepare):
        out, places = m.read(OUT, w * h, 32), {}
        for x, new in enumerate(m.row):
            (column, row), (width, _) = oriented(orientation, x, y, w, h)
            places[row * width + column] = new
        for i, (result, old) in enumerate(zip(out, m.old)):
            yield result, places.get(i, old)
        # Two opposite corners stand for what has changed before.
        corners = [(changed[0], changed[1]), (changed[0] + changed[2] - 1, changed[1] + changed[3] - 1)] if changed else []
        yield from surrounding(m.read(LAST, 4, 32), [(i % width, i // width, m.old[i] != new) for i, new in places.items()] +
                               [(*corner, z3.BoolVal(True)) for corner in corners])


def share_of_area(i, j, source, new):
    """How much of new sample i lies over source sample j"""
    return fractions.Fraction(max(0, min((i + 1) * source, (j + 1) * new) - max(i * source, j * new)), source)


@proof('RESIZE', (3, 3, 2, 2, 1, CLOSE), (5, 4, 3, 3, 1, CLOSE), (7, 2, 4, 1, 1, CLOSE), (4, 5, 1, 2, 6, CLOSE), (9, 3, 2, 2, 7, CLOSE),
       (2, 131, 1, 3, 1, CLOSE), (1, 509, 1, 8, 1, 1.85))
def resize_areas(execute, w, h, new_w, new_h, orientation, error):
    """The mean of the area below each new pixel, with the tables of weights. If
    a new row has more than 257 different places in the source, its weights are
    rounded."""
    def prepare(m):
        m.pixels = samples(m, 'x', IN, 4 * w * h)
        m.write(IN, [z3.BitVecVal(255, 8) if i % 4 == 3 else x for i, x in enumerate(m.pixels)])
        m.scratch(LAST, 0x8000)
        return IN, OUT, w, h, new_w, new_h, orientation
    for m in execute(prepare):
        yield m.returned, z3.BitVecVal(1, 32)
        for y in range(new_h):
            for x in range(new_w):
                (column, row), (width, _) = oriented(orientation, x, y, new_w, new_h)
                out = m.read(OUT + 4 * (row * width + column), 4)
                across, down = ([(j, share) for j in range(source) if (share := share_of_area(i, j, source, new))]
                                for i, source, new in ((x, w, new_w), (y, h, new_h)))
                for c in range(3):
                    yield Near(out[c], Real([(a * b, whole(m.pixels[4 * (k * w + j) + c])) for j, a in across for k, b in down]), error)
                yield out[3], z3.BitVecVal(255, 8)


# ---- Resizer for animations: shrink.c ----
#
# All pixels are opaque or zero here. So a sum of colors is never larger than the
# one of alphas.

def pixel_of(x):
    """The four bytes of a pixel as one number"""
    return z3.Concat(*reversed(x))


def words_of_marks(pairs):
    """The marks of a row with these new and old pixels"""
    same = (z3.BitVecVal(0, 32),) * 2
    pairs = [*pairs]
    pairs += [same] * (-len(pairs) % 16)
    return [marks_of(pairs[i:i + 16]) for i in range(0, len(pairs), 16)]


def more_marks(m, x, pairs):
    """The marks for pixels from x on come to those that are there."""
    before = [(z3.BitVecVal(0, 32),) * 2] * x
    for result, old, new in zip(m.read(LAST, len(m.marks), 16), m.marks, words_of_marks([*before, *pairs])):
        yield result, old | new


@proof('CANVAS', (0, 0, 9, 1), (1, 0, 6, 2), (2, 1, 3, 2), (0, 1, 4, 1), (0, 0, 0, 0), (3, 1, 0, 2))
def shrink_copy(execute, x, y, columns, rows):
    w, h = 9, 3
    def prepare(m):
        m.new, m.old = samples(m, 'x', IN, w * h, 32), samples(m, 'old', OUT, w * h, 32)
        return IN, OUT, w, x, y, columns, rows, LAST
    for m in execute(prepare):
        places = [k * w + i for k in range(y, y + rows) for i in range(x, x + columns)]
        for i, result in enumerate(m.read(OUT, w * h, 32)):
            yield result, m.new[i] if i in places else m.old[i]
        yield from surrounding(m.read(LAST, 4, 32), [(i % w, i // w, m.new[i] != m.old[i]) for i in places])


@proof('CANVAS', (0, 4), (4, 8), (0, 8), (0, 1), (0, 6), (4, 7))
def shrink_half(execute, x, end):
    """The mean color of the opaque ones of four pixels, and their share. Both
    are the nearest numbers."""
    w = 2 * end + 2
    def prepare(m):
        m.seen, m.pixels = [], []
        for name, start in (('a', IN), ('b', IN + 4 * w)):
            seen = [m.unknown(f'seen_{name}{i}', 1) == 1 for i in range(2 * x, 2 * end)]
            colors = [m.unknown(f'{name}{i}', 24) for i in range(2 * x, 2 * end)]
            pixels = [z3.If(yes, z3.Concat(z3.BitVecVal(255, 8), color), z3.BitVecVal(0, 32)) for yes, color in zip(seen, colors)]
            m.write(start + 8 * x, pixels, 32)
            m.seen.append(seen)
            m.pixels.append(pixels)
        m.old = samples(m, 'old', OUT + 4 * x, end - x, 32)
        m.marks = samples(m, 'mark', LAST, (end + 15) // 16, 16)
        return IN, w, OUT, x, end, LAST
    for m in execute(prepare):
        out = m.read(OUT + 4 * x, end - x, 32)
        for i, result in enumerate(out):
            four = [(row[2 * i + k], seen[2 * i + k]) for row, seen in zip(m.pixels, m.seen) for k in (0, 1)]
            count = z3.Sum([z3.If(yes, z3.BitVecVal(1, 32), z3.BitVecVal(0, 32)) for _, yes in four])
            *colors, alpha = map(whole, parts(result))
            for c, color in enumerate(colors):
                distance = count * color - z3.Sum([whole(parts(p)[c]) for p, _ in four])
                yield z3.If(count == 0, color == 0, z3.And(-count <= 2 * distance, 2 * distance <= count))
            distance = 4 * alpha - 255 * count
            yield z3.And(-2 <= distance, distance <= 2)
        yield from more_marks(m, x, zip(out, m.old))


@proof('CANVAS', (0,), (1,))
def shrink_add(execute, first):
    """The same sums as in resize_add(), of two rows"""
    for n in (0, 4, 8):
        def prepare(m):
            m.rows = samples(m, 'a', IN, 4 * n), samples(m, 'b', ABOVE, 4 * n)
            m.weights = samples(m, 'w', MORE, 2, 16)
            m.sums = samples(m, 'sum', OUT, 4 * n, 16) if not first else [z3.BitVecVal(TOP, 16)] * (4 * n)
            return IN, (ABOVE - IN) // 4, MORE, OUT, n, first
        for m in execute(prepare):
            for result, before, a, b in zip(m.read(OUT, 4 * n, 16), m.sums, *m.rows):
                yield result, before + m.weights[0] * z3.ZeroExt(8, a) + m.weights[1] * z3.ZeroExt(8, b)


@proof('CANVAS', (1, 0, 8), (1, 4, 6), (1, 0, 1), (2, 0, 5), (5, 0, 5))
@relies('shrink.c', 'COLUMNS_MOST = 1 << 14, ROWS_MOST = 257')
@relies('test/weights.c', 'if (sum < 1 || sum > most || (exact && sum != areas_sum(&axis)))')
def shrink_finish(execute, each, x, end):
    """Like resize_finish(), for some pixels of a row"""
    def prepare(m):
        m.table = pairs_of(m, each, padded(end), False)
        m.sums = [m.unknown(f'sum{i}', 16) for i in range(4 * (2 * each + 6))]
        m.write(IN, [value ^ TOP for value in m.sums], 16)
        m.old = samples(m, 'old', OUT + 4 * x, end - x, 32)
        m.marks = samples(m, 'mark', LAST, (end + 15) // 16, 16)
        m.down, m.across = z3.ZeroExt(23, m.unknown('down', 9)), z3.Sum(m.weights)
        m.assumed = [m.down >= 1, m.down <= OPAQUE_MOST, m.across >= 1, m.across <= 1 << 14]
        m.assumed += [whole(value) <= (255 * m.down if i % 4 == 3 else whole(m.sums[i | 3])) for i, value in enumerate(m.sums)]
        def choose():
            down, total = random.randint(1, 257), random.randint(1, 1 << 14)
            chosen = {'down': down, **{f'w{i}': value for i, value in enumerate(some_weights(2 * each, total))}}
            for i in range(0, len(m.sums), 4):
                alpha = random.choice((0, 255 * down, 255 * random.randint(0, down)))
                chosen.update({f'sum{i + c}': random.choice((0, alpha, random.randint(0, alpha))) for c in range(3)}, **{f'sum{i + 3}': alpha})
            return chosen
        m.choose = choose
        return IN, ABOVE, each, m.across, m.down, OUT, x, end, LAST
    for m in execute(prepare):
        for i in range(x, end):
            out = m.read(OUT + 4 * i, 4)
            sums = [Weighted([(weight, whole(m.sums[4 * at + c])) for weight, at in m.table[i]], 1 << 14) for c in range(4)]
            all = Weighted([(weight, m.down) for weight, _ in m.table[i]], 1 << 14)
            yield from mean_color(out, Near(out[3], Real([(1, Share(1, sums[3], all, 255))]), CLOSE), sums[:3], sums[3])
        yield from more_marks(m, x, zip(m.read(OUT + 4 * x, end - x, 32), m.old))


@proof('CANVAS', (5, 3, 3, 2, 0, 0, 5, 3), (13, 4, 11, 3, 6, 1, 2, 1), (7, 5, 6, 2, 6, 4, 1, 1), (39, 2, 27, 1, 36, 1, 2, 1), (39, 1, 20, 1, 0, 0, 3, 1))
def shrink_areas(execute, w, h, new_w, new_h, x, y, columns, rows):
    """All new pixels which are at least partly above 16 pixels with a mark, and
    more on both sides, which make their columns multiples of four. The marks
    are those of a rectangle."""
    words, new_words = (w + 15) // 16, (new_w + 15) // 16
    marked = [any(16 * i <= j < 16 * i + 16 for j in range(x, x + columns)) for i in range(words)]
    def prepare(m):
        m.pixels = samples(m, 'x', IN, 4 * w * h, margin=16)
        m.write(IN, [z3.BitVecVal(255, 8) if i % 4 == 3 else value for i, value in enumerate(m.pixels)])
        m.old = samples(m, 'old', OUT, new_w * new_h, 32)
        m.scratch(LAST + 16, 0x4000)
        m.scratch(LAST, 0x4000)
        bits = [sum(1 << i for i in range(16) if x <= 16 * word + i < x + columns) for word in range(words)]
        m.write(MORE, [z3.BitVecVal(value, 32) for value in (x, y, columns, rows)], 32)
        m.write(ABOVE, [z3.BitVecVal(value if y <= k < y + rows else 0, 16) for k in range(h) for value in bits], 16)
        return IN, OUT, w, h, new_w, new_h, MORE, ABOVE, MORE + 16
    above = [any(share_of_area(i, j, w, new_w) for j in range(w) if marked[j // 16]) for i in range(new_w)]
    places = [(i, k) for k in range(new_h) for i in range(new_w)
              if any(share_of_area(k, j, h, new_h) for j in range(y, y + rows)) and any(above[i // 4 * 4:i // 4 * 4 + 4])]
    for m in execute(prepare):
        yield m.returned, z3.BitVecVal(1, 32)
        whole_out = m.read(OUT, new_w * new_h, 32)
        for i, k in [(i, k) for k in range(new_h) for i in range(new_w)]:
            out = m.read(OUT + 4 * (k * new_w + i), 4)
            if (i, k) not in places:
                yield pixel_of(out), m.old[k * new_w + i]
                continue
            across, down = ([(j, share) for j in range(source) if (share := share_of_area(at, j, source, new))]
                            for at, source, new in ((i, w, new_w), (k, h, new_h)))
            for c in range(3):
                yield Near(out[c], Real([(a * b, whole(m.pixels[4 * (row * w + j) + c])) for j, a in across for row, b in down]), CLOSE)
            yield out[3], z3.BitVecVal(255, 8)
        changed = m.read(MORE + 16, new_h * new_words, 16)
        for k in range(new_h):
            pairs = [(whole_out[k * new_w + i], m.old[k * new_w + i]) if (i, k) in places else (z3.BitVecVal(0, 32),) * 2 for i in range(new_w)]
            yield from zip(changed[k * new_words:], words_of_marks(pairs))


# ---- Resizer for planes: planes.c ----

LUMA_ONE, COLOR_ONE = 14071, 14392


@proof('PLANES', (1,), (2,), (3,))
def planes_down(execute, each):
    """Sums of rows with any weights, as in resize_columns(). They have six more
    bits than samples."""
    for n in (0, 16, 32, 5) if each == 1 else (16,):
        stride = (n + 15) // 16 * 16 + 8
        def prepare(m):
            pairs_of(m, each, 1, True)
            m.rows = [samples(m, f'row{j}_', IN + j * stride, n, margin=-n % 16) for j in range(2 * each)]
            m.scratch(OUT + 2 * n, 2 * (-n % 16))
            lanczos_weights(m, 2 * each)
            return IN, stride, ABOVE, each, OUT, n
        for m in execute(prepare):
            for x, result in enumerate(m.read(OUT, n, 16)):
                total = Weighted([(weight, whole(row[x])) for weight, row in zip(m.weights, m.rows)], 2 * LANCZOS_ONE)
                yield Near(result, Real([(fractions.Fraction(1, 256), total)]), .5, low=-32768, high=32767)


@proof('PLANES', *((vectors, kind) for vectors in (1, 2, 3, 6) for kind in (0, 1, 2)))
@relies('planes.h', 'JPEG_RANGE, WEBP_BRIGHTNESS, WEBP_COLORS')
@relies('planes.c', 'LUMA_ONE = 14071, COLOR_ONE = 14392')
def planes_across(execute, vectors, kind):
    """Sums of columns. JPEG files use all values. WebP files have the range of
    video: brightness above 16, and colors around 128, for which the weights
    have a sum of 14392."""
    webp_color = 128 - fractions.Fraction(128 * 64 * COLOR_ONE, 1 << 20)
    middle, least, most = ((0, 0, 255), (16, 16, 235), (webp_color, 0, 255))[kind]
    for n in (0, 13):
        def prepare(m):
            m.samples = samples(m, 'x', IN, 8 * vectors + 2 * n, 16)
            m.scratch(OUT + n, -n % 8)
            places = [(5 * i + 3) % (2 * n + 1) for i in range(n + -n % 8)]
            m.write(ABOVE, [2 * place for place in places], 32)
            weights = [m.unknown(f'w{i}', 16) for i in range(8 * vectors)]
            m.weights = [*map(signed, weights)]
            m.table = []
            for i, place in enumerate(places):
                # Another order for each column
                order = [(i + k) % len(weights) for k in range(len(weights))]
                m.write(MORE + 16 * vectors * i, [weights[k] for k in order], 16)
                m.table.append([(m.weights[k], signed(m.samples[place + j])) for j, k in enumerate(order)])
            m.margin(IN, 2 * len(m.samples))
            lanczos_weights(m, len(weights))
            return IN, ABOVE, MORE, vectors, OUT, n, kind
        for m in execute(prepare):
            for products, result in zip(m.table, m.read(OUT, n)):
                exact = Real([(fractions.Fraction(1, 1 << 20), Weighted(products, 2 * LANCZOS_ONE))], middle)
                yield Near(result, exact, .5, least, most)


@proof('PLANES')
def planes_turn(execute):
    """Eight rows become columns."""
    for n in (8, 24):
        stride = 11
        def prepare(m):
            m.lines = samples(m, 'x', IN, 8 * n)
            return IN, OUT, stride, n
        for m in execute(prepare):
            for x in range(n):
                yield from zip(m.read(OUT + x * stride, 8), m.lines[x::n])
