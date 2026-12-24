"""A writer for lossless pictures and containers of WebP. It takes random decisions, so its files use everything that the
format allows, also what no encoder writes. The numbers of sections are those of RFC 9649."""
import itertools
import random
from collections import Counter

import numpy as np

rng = random.Random(9649)
used = Counter()          # how often the files have each feature


# ---- Bits and prefix codes ----

class Bits:
    """A stream of bits. The lowest bit of a number comes first."""

    def __init__(self):
        self.bits = []

    def put(self, value, count):
        self.bits += [value >> i & 1 for i in range(count)]

    def bytes(self):
        return np.packbits(np.array(self.bits, np.uint8), bitorder="little").tobytes()


class Code:
    """A prefix code, from the lengths of its codes. A single symbol takes no bits."""

    def __init__(self, lengths):
        self.lengths = lengths
        self.symbols = sorted(lengths)
        self.codes = {}
        code = last = 0
        for length, symbol in sorted((length, symbol) for symbol, length in lengths.items()):
            code <<= length - last
            # The highest bit of a code comes first.
            self.codes[symbol] = [code >> i & 1 for i in reversed(range(length))] if len(lengths) > 1 else []
            code, last = code + 1, length

    @staticmethod
    def random(symbols, most=15):
        """A complete code for these symbols"""
        lengths = [0]
        while len(lengths) < len(symbols):
            i = rng.randrange(len(lengths))
            if lengths[i] < most:
                lengths[i] += 1
                lengths.append(lengths[i])
        rng.shuffle(lengths)
        return Code(dict(zip(symbols, lengths)) if len(symbols) > 1 else {symbols[0]: 1})

    def put(self, bits, symbol):
        bits.bits += self.codes[symbol]

    def write(self, bits, size):
        """Write the lengths of all codes of an alphabet, in one of many possible ways."""
        if self.symbols[-1] < 256 and set(self.lengths.values()) == {1} and rng.random() < 0.5:
            write_simple(bits, self.symbols)
            return
        numbers = shorten([self.lengths.get(s, 0) for s in range(size)])
        most = None
        if rng.random() < 0.5:
            # Zeros at the end aren't needed if the file says how many numbers there are.
            shorter = numbers[:]
            while len(shorter) > 2 and shorter[-1][0] in (0, 17, 18):
                shorter.pop()
            most = len(shorter) if len(shorter) < len(numbers) else rng.randint(len(numbers), size)
            numbers = shorter
        others = rng.sample(range(19), rng.choice([0, 0, 1, 3]))
        write_lengths(bits, numbers, most, Code.random(sorted({n for n, _, _ in numbers} | set(others)), 7))


def write_simple(bits, symbols):
    wide = symbols[0] > 1 or rng.random() < 0.3
    bits.put(1, 1)
    bits.put(len(symbols) - 1, 1)
    bits.put(wide, 1)
    bits.put(symbols[0], 8 if wide else 1)
    for symbol in symbols[1:]:
        bits.put(symbol, 8)


def shorten(lengths):
    """Numbers for these lengths, each with its extra bits and their count: 16 repeats the last length that isn't 0,
    and 17 and 18 are several zeros."""
    numbers, last = [], 8
    for length, same in itertools.groupby(lengths):
        left = len(list(same))
        while left:
            choices = [(length, 0, 0, 1)]
            for number, least, extra_bits, repeated in ((17, 3, 3, 0), (18, 11, 7, 0), (16, 3, 2, last)):
                if length == repeated and left >= least:
                    count = rng.randint(least, min(left, least + 2 ** extra_bits - 1))
                    choices.append((number, count - least, extra_bits, count))
            number, extra, extra_bits, count = choices[-1] if rng.random() < 0.8 else rng.choice(choices)
            numbers.append((number, extra, extra_bits))
            last = length or last
            left -= count
    return numbers


ORDER = [17, 18, 0, 1, 2, 3, 4, 5, 16, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]


def write_lengths(bits, numbers, most, code):
    """A normal prefix code. `most` is max_symbol or None, and `code` is the one for the numbers."""
    count = rng.randint(max(4, max(ORDER.index(s) for s in code.symbols) + 1), 19)
    bits.put(0, 1)
    bits.put(count - 4, 4)
    for symbol in ORDER[:count]:
        bits.put(code.lengths.get(symbol, 0), 3)
    bits.put(most is not None, 1)
    if most is not None:
        size = rng.randint(next(k for k in range(8) if most - 2 < 4 << 2 * k), 7)
        bits.put(size, 3)
        bits.put(most - 2, 2 + 2 * size)
    for number, extra, extra_bits in numbers:
        code.put(bits, number)
        bits.put(extra, extra_bits)


# ---- 3.6.2: Lengths and distances ----

def smallest(prefix):
    """The smallest value of a prefix code for lengths and distances, and the number of its extra bits"""
    if prefix < 4:
        return prefix + 1, 0
    extra_bits = (prefix - 2) // 2
    return (2 + prefix % 2 << extra_bits) + 1, extra_bits


def split(value):
    """The prefix code of a length or a distance, and the extra bits with their count"""
    prefix = max(p for p in range(40) if smallest(p)[0] <= value)
    least, extra_bits = smallest(prefix)
    return prefix, value - least, extra_bits


# The closest pixel is the first one. Equally close ones are in the order of their columns, first left and then right.
NEAR = sorted(((x, y) for y in range(8) for x in range(-7, 9) if y or x > 0),
              key=lambda p: (p[0] ** 2 + p[1] ** 2, abs(p[0]), p[0] < 0))


def distance(code, w):
    """How many pixels back a copy begins, in a picture with w columns"""
    if code > 120:
        return code - 120
    x, y = NEAR[code - 1]
    return max(1, x + y * w)


# ---- 3.7.2.3: Pixels ----

EMPTY_CACHE = "a color from a place of the cache that nobody has written"
BUNDLED = "a predictor above bundled pixels that looks to the upper right"


class Pixels:
    """The pixels of an image so far, as numbers of 32 bits, and its color cache"""

    def __init__(self, w, h, cache_bits):
        self.w, self.h, self.cache_bits = w, h, cache_bits
        self.done = []
        self.cache = [0] * (1 << cache_bits if cache_bits else 0)

    def left(self):
        return self.w * self.h - len(self.done)

    def add(self, pixel):
        self.done.append(pixel)
        if self.cache:
            self.cache[(0x1e35a7bd * pixel & 0xffffffff) >> 32 - self.cache_bits] = pixel


def write_copy(bits, group, pixels):
    """Write a copy of earlier pixels, if we find one that stays inside of the picture."""
    lengths = [s for s in group[0].symbols if 256 <= s < 280 and smallest(s - 256)[0] <= pixels.left()]
    if not lengths:
        return False
    s = rng.choice(lengths)
    least, extra_bits = smallest(s - 256)
    length = rng.randint(least, min(least + 2 ** extra_bits - 1, pixels.left()))
    for _ in range(4):
        prefix = rng.choice(group[4].symbols)
        first, more_bits = smallest(prefix)
        code = first + rng.randrange(1 << more_bits)
        far = distance(code, pixels.w)
        if far <= len(pixels.done):
            group[0].put(bits, s)
            bits.put(length - least, extra_bits)
            group[4].put(bits, prefix)
            bits.put(code - first, more_bits)
            used["copy from " + ("nearby" if code <= 120 else "far away")] += 1
            used["overlapping copy"] += far < length
            for _ in range(length):
                pixels.add(pixels.done[-far])
            return True
    return False


def write_next(bits, group, pixels):
    """Write a copy, a color from the cache, or a pixel."""
    kind = rng.random()
    if kind < 0.3 and write_copy(bits, group, pixels):
        return
    places = [s - 280 for s in group[0].symbols if s >= 280]
    if kind < 0.6 and places:
        place = rng.choice(places)
        group[0].put(bits, 280 + place)
        used["color from the cache"] += 1
        used[EMPTY_CACHE] += place > 0 and pixels.cache[place] == 0 and pixels.cache[0] != 0
        pixels.add(pixels.cache[place])
        return
    green = rng.choice([s for s in group[0].symbols if s < 256])
    red, blue, alpha = (rng.choice(code.symbols) for code in group[1:4])
    for code, symbol in zip(group, (green, red, blue, alpha)):
        code.put(bits, symbol)
    pixels.add(alpha << 24 | red << 16 | green << 8 | blue)


# ---- 3.8.3: Images ----

def blocks(n, bits):
    """How many blocks with a side of 2^bits pixels cover n pixels"""
    return -(-n >> bits)


def some(symbols):
    symbols = list(symbols)
    return sorted(rng.sample(symbols, min(len(symbols), rng.choice([1, 1, 2, 3, 10, 40, 256]))))


def write_group(bits, cache, needed, green, red, others):
    """Codes for green with lengths and the cache, for red, blue, alpha, and distances. A group that nobody needs is short."""
    symbols = [some(green) + some(range(256, 280)) + some(range(280, 280 + cache)), some(red), some(others), some(others),
               some(range(40))]
    group = [Code.random(s) if needed else Code({rng.randrange(40): 1}) for s in symbols]
    for code, size in zip(group, (280 + cache, 256, 256, 256, 40)):
        code.write(bits, size)
    return group


def write_image(bits, w, h, main=False, green=range(256), red=range(256), others=range(256)):
    """An image with random pixels of these components. The main one can have different codes for its parts. The result
    has the pixels as numbers of 32 bits."""
    cache_bits = rng.choice([0, 0, rng.randint(1, 11)])
    bits.put(cache_bits > 0, 1)
    if cache_bits:
        bits.put(cache_bits, 4)
        used[f"cache of {cache_bits} bits"] += 1
    pixels = Pixels(w, h, cache_bits)
    block, numbers = 14, [0]          # a single block, which has the group 0
    several = main and rng.random() < 0.5
    if main:
        bits.put(several, 1)
    if several:
        block = rng.randint(2, 9)
        bits.put(block - 2, 3)
        # Red is the higher part of the number of a group.
        image = write_image(bits, blocks(w, block), blocks(h, block), green=range(rng.choice([1, 2, 5, 30])),
                            red=[0] if rng.random() < 0.9 else [0, 1])
        numbers = [p >> 8 & 0xffff for p in image]
        used["several groups"] += 1
    groups = [write_group(bits, len(pixels.cache), n in numbers, green, red, others) for n in range(max(numbers) + 1)]
    while pixels.left():
        x, y = len(pixels.done) % w, len(pixels.done) // w
        write_next(bits, groups[numbers[(y >> block) * blocks(w, block) + (x >> block)]], pixels)
    return pixels.done


def write_stream(bits, w, h, flat=False):
    """An image-stream with random transforms. A flat one is like alpha: only its green component matters."""
    kinds = rng.choice([[], [3]]) if flat else rng.sample(range(4), rng.choice([0, 1, 1, 2, 3, 4]))
    components = {"red": [0], "others": [0]} if flat else {}
    whole = w
    for kind in kinds:
        bits.put(1, 1)
        bits.put(kind, 2)
        if kind < 2:
            block = rng.randint(2, 9)
            bits.put(block - 2, 3)
            image = write_image(bits, blocks(w, block), blocks(h, block), green=range(14) if kind == 0 else range(256))
            if kind == 0:
                modes = {p >> 8 & 255 for p in image}
                used.update(f"mode {mode}" for mode in modes)
                used[BUNDLED] += w < whole and bool(modes & {3, 5, 9, 10})
        elif kind == 3:
            colors = rng.choice([1, 2, 3, 4, 5, 16, 17, 256, rng.randint(1, 256)])
            bits.put(colors - 1, 8)
            write_image(bits, colors, 1, **components)
            w = blocks(w, 3 if colors <= 2 else 2 if colors <= 4 else 1 if colors <= 16 else 0)
        used[f"transform {kind}"] += 1
    bits.put(0, 1)
    write_image(bits, w, h, main=True, **components)


# ---- 3.4: Pictures ----

def header(bits, w, h, hint=1):
    bits.put(0x2f, 8)
    bits.put(w - 1, 14)
    bits.put(h - 1, 14)
    bits.put(hint, 1)
    bits.put(0, 3)


def random_picture(w, h):
    """The data of a VP8L chunk"""
    bits = Bits()
    header(bits, w, h)
    write_stream(bits, w, h)
    return bits.bytes()


def plain(pixels, hint=1):
    """The data of a VP8L chunk with these pixels. All codes have 8 bits, and are the numbers themselves."""
    bits = Bits()
    h, w = pixels.shape[:2]
    header(bits, w, h, hint)
    bits.put(0, 3)
    for size in (280, 256, 256, 256):
        write_lengths(bits, [(8, 0, 0)] * 256 + [(0, 0, 0)] * (size - 256), None, Code({0: 1, 8: 1}))
    write_simple(bits, [0])
    for r, g, b, a in pixels.reshape(-1, 4).tolist():
        for value in (g, r, b, a):
            bits.put(int(f"{value:08b}"[::-1], 2), 8)
    return bits.bytes()


def with_codes(w, h, *codes):
    """The start of a picture without transforms, up to these five codes. The rest has to follow."""
    bits = Bits()
    header(bits, w, h)
    bits.put(0, 3)
    for code, size in zip(codes, (280, 256, 256, 256, 40)):
        code.write(bits, size)
    return bits


def with_bits(w, h, *numbers):
    """A file with a picture whose data are these numbers, each with its count of bits"""
    bits = Bits()
    header(bits, w, h)
    for value, count in numbers:
        bits.put(value, count)
    return riff(chunk(b"VP8L", bits.bytes()))


def only(*symbols):
    """A simple code for one or two symbols, as such numbers"""
    return [(1, 1), (len(symbols) - 1, 1), (1, 1), *((s, 8) for s in symbols)]


def normal(*lengths, most=None):
    """A normal code, as such numbers. The codes for its lengths have 4 bits. The numbers 16 to 18 have none."""
    bits = Bits()
    write_lengths(bits, [(length, 0, 0) for length in lengths], most, Code(dict.fromkeys(range(16), 4)))
    return [(bit, 1) for bit in bits.bits]


# ---- 2: The container ----

ANIMATION, XMP, EXIF, ALPHA, ICC = 2, 4, 8, 16, 32          # flags of VP8X


def chunk(name, data):
    return name + len(data).to_bytes(4, "little") + data + b"\0" * (len(data) % 2)


def riff(*chunks):
    data = b"WEBP" + b"".join(chunks)
    return b"RIFF" + len(data).to_bytes(4, "little") + data


def chunks(data):
    """The names and payloads of chunks"""
    found, i = [], 0
    while i + 8 <= len(data):
        size = int.from_bytes(data[i + 4:i + 8], "little")
        found.append((data[i:i + 4], data[i + 8:i + 8 + size]))
        i += 8 + size + size % 2
    return found


def number(value):
    return value.to_bytes(3, "little")


def vp8x(flags, w, h, more=b""):
    return chunk(b"VP8X", bytes([flags, 0, 0, 0]) + number(w - 1) + number(h - 1) + more)


def anim(plays=0):
    return chunk(b"ANIM", b"\x10\x20\x30\x40" + plays.to_bytes(2, "little"))


def anmf(x, y, w, h, time, flags, *content):
    head = b"".join(map(number, (x // 2, y // 2, w - 1, h - 1, time)))
    return chunk(b"ANMF", head + bytes([flags]) + b"".join(content))


def exif(orientation, mark=b"", big=False):
    order = "big" if big else "little"
    numbers = [(42, 2), (8, 4), (1, 2), (274, 2), (3, 2), (1, 4), (orientation, 2), (0, 6)]
    return chunk(b"EXIF", mark + (b"MM" if big else b"II") + b"".join(n.to_bytes(size, order) for n, size in numbers))


def icc(size, space=b"RGB "):
    """A color profile whose header is right"""
    data = bytearray(rng.randbytes(size))
    data[:4], data[8], data[16:20], data[36:40] = size.to_bytes(4, "big"), 2, space, b"acsp"
    return chunk(b"ICCP", bytes(data))
