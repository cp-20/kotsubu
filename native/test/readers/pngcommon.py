"""Small writers for zlib streams and PNG files of all kinds, and what their pixels
look like"""
import io
import struct
import zlib

import numpy as np

SIGNATURE = b"\x89PNG\r\n\x1a\n"
# The depths for each type of color, and the samples of a pixel
DEPTHS = {0: [1, 2, 4, 8, 16], 2: [8, 16], 3: [1, 2, 4, 8], 4: [8, 16], 6: [8, 16]}
SAMPLES = {0: 1, 2: 3, 3: 1, 4: 2, 6: 4}
# The first row and column of each pass, and the steps to the next ones
ADAM7 = [(0, 0, 8, 8), (0, 4, 8, 8), (4, 0, 8, 4), (0, 2, 4, 4), (2, 0, 4, 2), (0, 1, 2, 2), (1, 0, 2, 1)]


def chunk(kind, data=b""):
    body = kind.encode("latin1") + data
    return struct.pack(">I", len(data)) + body + struct.pack(">I", zlib.crc32(body))


def pack(chunks):
    """A file from pairs of a type and data"""
    return SIGNATURE + b"".join(chunk(kind, data) for kind, data in chunks)


def unpack(data):
    """The pairs of a file up to IEND, and what is behind that"""
    chunks, at = [], 8
    while at < len(data) and ("IEND", b"") not in chunks:
        size = int.from_bytes(data[at:at + 4], "big")
        chunks.append((data[at + 4:at + 8].decode("latin1"), data[at + 8:at + 8 + size]))
        at += size + 12
    return chunks, data[at:]


def ihdr(w, h, depth, kind, interlaced=False):
    return "IHDR", struct.pack(">IIBBBBB", w, h, depth, kind, 0, 0, interlaced)


# ---- Image data ----

def row_bytes(samples, depth, rng):
    """The samples of a row in bytes. Bits which are left at the end can have any value."""
    if depth == 16:
        return samples.astype(">u2").tobytes()
    bits = np.unpackbits(samples.astype(np.uint8)[:, None], axis=1)[:, 8 - depth:].reshape(-1)
    rest = rng.integers(0, 2, -len(bits) % 8, np.uint8)
    return np.packbits(np.concatenate([bits, rest])).tobytes()


def filtered(row, above, step, kind):
    """What a filter makes of a row"""
    zeros = np.zeros(step, int)
    left, corner = (np.concatenate([zeros, r])[:len(row)] for r in (row, above))
    pa, pb, pc = (abs(left + above - corner - v) for v in (left, above, corner))
    paeth = np.where((pa <= pb) & (pa <= pc), left, np.where(pb <= pc, above, corner))
    return (row - [0, left, above, (left + above) // 2, paeth][kind]) % 256


def scanlines(samples, depth, interlaced, rng, filters=(0, 1, 2, 3, 4)):
    """The data of a picture before compression. Each row has one of these filters."""
    result = b""
    for row0, column0, down, right in ADAM7 if interlaced else [(0, 0, 1, 1)]:
        part = samples[row0::down, column0::right]
        above = None
        for row in part if part.shape[1] else []:
            data = np.frombuffer(row_bytes(row.reshape(-1), depth, rng), np.uint8).astype(int)
            above = np.zeros(len(data), int) if above is None else above
            kind, step = int(rng.choice(filters)), max(1, samples.shape[2] * depth // 8)
            result += bytes([kind]) + filtered(data, above, step, kind).astype(np.uint8).tobytes()
            above = data
    return result


def compress(data, level=6, bits=15, strategy=0):
    c = zlib.compressobj(level, zlib.DEFLATED, bits, 9, strategy)
    return c.compress(data) + c.flush()


def split(data, kind, rng, most=4):
    """Chunks with parts of this data. Some of them are empty."""
    cuts = sorted(rng.integers(0, len(data) + 1, rng.integers(0, most)))
    return [(kind, data[a:b]) for a, b in zip([0, *cuts], [*cuts, len(data)])]


# ---- What they look like ----

def light(colors):
    """Colors with alpha as the definitions have them: multiplied with alpha, up to 255"""
    colors = np.asarray(colors, float)
    return np.concatenate([colors[..., :3] * colors[..., 3:] / 255, colors[..., 3:]], axis=-1)


def looks(samples, depth, kind, palette=None, alphas=b"", key=None, exponent=1):
    """The light of pixels with these samples, by the formulas of the document"""
    most = 2 ** depth - 1
    colors = np.full((*samples.shape[:2], 4), 255.)
    if kind == 3:
        table = np.zeros((256, 4))
        table[:, 3] = 255
        table[:len(palette), :3] = palette
        table[:len(alphas), 3] = list(alphas)
        colors[:] = table[samples[..., 0]]
    else:
        colors[..., :3] = samples[..., :3 if kind & 2 else 1] * 255 / most
        if kind & 4:
            colors[..., 3] = samples[..., -1] * 255 / most
        elif key is not None:
            colors[..., 3] = np.where((samples == key).all(axis=-1), 0, 255)
    colors[..., :3] = 255 * (colors[..., :3] / 255) ** exponent
    return light(colors)


def straight(light):
    """The colors before they were multiplied with alpha"""
    alpha = light[..., 3:]
    colors = np.divide(255 * light[..., :3], alpha, out=np.zeros_like(light[..., :3]), where=alpha > 0)
    return np.concatenate([colors, alpha], axis=-1)


def apart(colors, want, each=False):
    """How far colors are from those that this light needs, and alpha from the right one. Nobody sees the color of a
    transparent pixel. (`Color.stands` in Light.lean) `each` is for all distances instead of the largest one."""
    d = abs(colors - straight(want))
    d[..., :3] *= colors[..., 3:] > 0
    return d if each else d.max()


def difference(p, q):
    """How much the light of two pictures differs in front of something black or white (`near` in Light.lean)"""
    d = p - q
    return max(abs(d[..., :3]).max(), abs(d[..., :3] - d[..., 3:]).max())


def levels(light, depth):
    """The levels that our package chooses for this light: the upper byte of 16 bits, or else the nearest ones"""
    exact = straight(light)
    return np.floor(exact * 257 / 256 + 1e-6 if depth == 16 else exact + 0.5).astype(np.uint8)


def over(top, below):
    """Colors in front of others, with 8 bits for each number again (`Color.over` in Light.lean)"""
    top, below = top.astype(int), below.astype(int)
    alpha, rest = 255 * top[..., 3:], (255 - top[..., 3:]) * below[..., 3:]
    both = np.maximum(alpha + rest, 1)
    colors = (2 * (top[..., :3] * alpha + below[..., :3] * rest) + both) // (2 * both)
    mixed = np.concatenate([colors, (2 * both + 255) // 510], axis=-1)
    return np.where(alpha > 0, mixed, below).astype(np.uint8)


# ---- Other decoders ----

def with_pillow(im):
    """The colors of the current frame of a picture from Pillow, from 0 to 255"""
    if im.mode.startswith("I"):
        gray = np.asarray(im).astype(float)
        alpha = np.where(gray == im.info.get("transparency", -1), 0, 255)
        return np.stack([gray / 257] * 3 + [alpha], axis=-1)
    return np.asarray(im.convert("RGBA")).astype(float)


def pam(data):
    """The pictures in the format of ffmpeg which says what its samples are, with colors from 0 to 255"""
    file, pictures = io.BytesIO(data), []
    while file.readline() == b"P7\n":
        fields = {}
        while (line := file.readline()) != b"ENDHDR\n":
            name, value = line.split()
            fields[name] = value
        w, h, n, most = (int(fields[k]) for k in (b"WIDTH", b"HEIGHT", b"DEPTH", b"MAXVAL"))
        kind = ">u2" if most > 255 else np.uint8
        values = np.frombuffer(file.read(w * h * n * np.dtype(kind).itemsize), kind).astype(float).reshape(h, w, n) * 255 / most
        alpha = values[..., -1:] if n in (2, 4) else np.full((h, w, 1), 255.)
        pictures.append(np.concatenate([np.broadcast_to(values[..., :3 if n > 2 else 1], (h, w, 3)), alpha], axis=-1))
    return pictures


# ---- Deflate, bit by bit ----

# The extra bits and the smallest value of each symbol for a length or a distance, by
# the rule behind the tables in RFC 1951, 3.2.5
def values(bits, first):
    result = []
    for n in bits:
        result.append((n, first))
        first += 2 ** n
    return result


LENGTHS = dict(enumerate(values([0] * 4 + [n for n in range(6) for _ in range(4)], 3), 257)) | {285: (0, 258)}
DISTANCES = dict(enumerate(values([0, 0] + [n for n in range(14) for _ in range(2)], 1)))
FIXED = [8] * 144 + [9] * 112 + [7] * 24 + [8] * 8, [5] * 32
# Lengths for the codes of all 19 symbols which describe lengths
USUAL = [4] * 13 + [5] * 6
ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15]


def codes(lengths):
    """The code of each symbol, as a number and how many bits it has (3.2.2)"""
    result, code = {}, 0
    for n in range(1, 16):
        for symbol, length in enumerate(lengths):
            if length == n:
                result[symbol] = code, n
                code += 1
        code *= 2
    return result


class Bits:
    def __init__(self):
        self.bits = []

    def number(self, value, n):
        """The lowest bit comes first."""
        self.bits += [value >> i & 1 for i in range(n)]

    def code(self, value, n):
        """The highest bit comes first."""
        self.bits += [value >> i & 1 for i in reversed(range(n))]

    def data(self):
        return np.packbits(np.array(self.bits, np.uint8), bitorder="little").tobytes()


def pair(length, distance):
    """The symbols and extra bits for a copy of earlier bytes"""
    s = max(s for s, (_, first) in LENGTHS.items() if first <= length)
    d = max(d for d, (_, first) in DISTANCES.items() if first <= distance)
    return s, length - LENGTHS[s][1], d, distance - DISTANCES[d][1]


def write_symbols(bits, items, lengths):
    """Literals are numbers, like 256 for the end. Copies are what `pair` gives."""
    literals, distances = map(codes, lengths)
    for item in items:
        if isinstance(item, int):
            bits.code(*literals[item])
        else:
            s, extra, d, more = item
            bits.code(*literals[s])
            bits.number(extra, LENGTHS[s][0] if s in LENGTHS else 0)
            bits.code(*distances[d])
            bits.number(more, DISTANCES[d][0] if d in DISTANCES else 0)


def fixed(bits, items, last=True):
    bits.number(last + 2, 3)
    write_symbols(bits, items, FIXED)


def dynamic(bits, items, lengths, last=True, runs=None, first=USUAL, counts=None, listed=19):
    """A block with its own codes. `runs` can describe the lengths with repetitions, as pairs of a symbol and extra bits.
    `first` has the lengths of the codes for that."""
    bits.number(last + 4, 3)
    literals, distances = counts or map(len, lengths)
    bits.number(literals - 257, 5)
    bits.number(distances - 1, 5)
    bits.number(listed - 4, 4)
    for symbol in ORDER[:listed]:
        bits.number(first[symbol], 3)
    table = codes(first)
    for run in runs or lengths[0] + lengths[1]:
        symbol, extra = run if isinstance(run, tuple) else (run, 0)
        bits.code(*table[symbol])
        bits.number(extra, {16: 2, 17: 3, 18: 7}.get(symbol, 0))
    write_symbols(bits, items, lengths)


def stored(bits, data, last=True, wrong=0):
    bits.number(last, 3)
    bits.number(0, -len(bits.bits) % 8)
    bits.number(len(data), 16)
    bits.number(len(data) ^ 0xffff ^ wrong, 16)
    for byte in data:
        bits.number(byte, 8)


def expand(items, data=b""):
    """The bytes that these symbols mean, after those that are there"""
    for item in items:
        if isinstance(item, int):
            data += bytes([item] if item < 256 else [])
        else:
            s, extra, d, more = item
            for _ in range(LENGTHS[s][1] + extra):
                data += data[-DISTANCES[d][1] - more:][:1]
    return data


def zlib_stream(deflated, data, start=b"\x78\x9c"):
    return start + deflated + struct.pack(">I", zlib.adler32(data))
