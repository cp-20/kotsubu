"""JPEG files byte by byte (ITU-T T.81), also those that no encoder writes"""
import collections
import re

import numpy as np

# Figure A.6: the levels of a square in the order of a file. Every second diagonal goes up.
ZIGZAG = sorted(range(64), key=lambda i: (i // 8 + i % 8, i // 8 if (i // 8 + i % 8) % 2 else i % 8))
# A.3.3: what the waves of 8 levels (columns) add to 8 samples (rows)
WAVES = np.cos((2 * np.arange(8)[:, None] + 1) * np.arange(8) * np.pi / 16) / 2 * np.where(np.arange(8) == 0, 0.5 ** 0.5, 1)


def ceil(n, d):
    return -(-n // d)


# ---- Segments (annex B) ----

def segment(marker, data=b""):
    return bytes([0xff, marker]) + (len(data) + 2).to_bytes(2, "big") + bytes(data)


def steps_segment(number, steps, wide=False):
    """DQT, from 64 steps in rows"""
    return segment(0xdb, bytes([wide << 4 | number]) + b"".join(steps[i].to_bytes(1 + wide, "big") for i in ZIGZAG))


def frame_header(picture, process):
    header = bytes([picture.bits]) + picture.h.to_bytes(2, "big") + picture.w.to_bytes(2, "big") + bytes([len(picture.parts)])
    return segment(0xc0 + process, header + b"".join(bytes([p.name, p.across << 4 | p.down, p.table]) for p in picture.parts))


JFIF = segment(0xe0, b"JFIF\0\1\1\0\0\1\0\1\0\0")


def adobe(transform, size=12):
    return segment(0xee, (b"Adobe\0\x64\0\0\0\0" + bytes([transform]) + b"more")[:size])


def exif(orientation, order="big", tag=274, kind=3, name=b"Exif\0\0"):
    """APP1 with a TIFF file that only has the orientation"""
    n = lambda size, *values: b"".join(v.to_bytes(size, order) for v in values)
    start = (b"MM" if order == "big" else b"II") + n(2, 42) + n(4, 8)
    return segment(0xe1, name + start + n(2, 1, tag, kind) + n(4, 1) + n(2, orientation) + bytes(6))


def icc(profile, numbers, count, name=b"ICC_PROFILE\0"):
    """APP2 for these parts of a profile. Their numbers begin with 1."""
    size = ceil(len(profile), count)
    return b"".join(segment(0xe2, name + bytes([n, count]) + profile[(n - 1) * size:n * size]) for n in numbers)


# ---- Codes (annex C, F.1.2 and G.1.2) ----

def codes_of(counts, values):
    """The bits for each value (Figures C.1 and C.2)"""
    code, result, values = 0, {}, iter(values)
    for bits, count in enumerate(counts, 1):
        for _ in range(count):
            result[next(values)] = format(code, f"0{bits}b")
            code += 1
        code *= 2
    return result


def random_code(rng, values):
    """Counts and values of a code: a tree that gets branches at random places, or more often at its deepest one"""
    lengths, deep = [1, 1], rng.choice([0, 0.5])
    while len(lengths) < len(values) + 1:
        at = -1 if rng.random() < deep else int(rng.integers(len(lengths)))
        if lengths[at] < 16:
            lengths[at] += 1
            lengths.append(lengths[at])
    # The last of the longest codes only has ones, and isn't used.
    lengths.remove(max(lengths))
    return [lengths.count(n) for n in range(1, 17)], [int(v) for v in rng.permutation(sorted(values))]


def bits_of(v):
    """How many bits a level has, and these bits (F.1.2.1)"""
    n = abs(v).bit_length()
    return n, format(v if v > 0 else v + (1 << n) - 1, f"0{n}b") if n else ""


def end_code(squares, bits=""):
    """EOBn for so many squares, and bits for their other levels"""
    n = squares.bit_length() - 1
    return n << 4, (format(squares - (1 << n), f"0{n}b") if n else "") + bits


def first_codes(squares, first, last, low, breaks):
    """The codes of the levels first to last in their first scan: (value, bits behind it)"""
    ended = 0
    for z in squares:
        zeros = 0
        for v in z[first:last + 1]:
            v = int(v)
            v = abs(v) >> low if v > 0 else -(abs(v) >> low)
            if v == 0:
                zeros += 1
                continue
            if ended:
                yield end_code(ended)
                ended = 0
            while zeros > 15:
                yield 0xf0, ""
                zeros -= 16
            n, bits = bits_of(v)
            yield zeros << 4 | n, bits
            zeros = 0
        if zeros:
            ended += 1
            if breaks():
                yield end_code(ended)
                ended = 0
    if ended:
        yield end_code(ended)


def later_codes(squares, first, last, low, breaks):
    """The same for one more bit (Figure G.7)"""
    ended, waiting = 0, ""
    for z in squares:
        levels = [(int(v), abs(int(v)) >> low) for v in z[first:last + 1]]
        end = max((k for k, (_, size) in enumerate(levels) if size == 1), default=-1)
        zeros, bits = 0, ""
        for k, (v, size) in enumerate(levels):
            if size == 0:
                zeros += 1
                continue
            while zeros > 15 and k <= end:
                if ended:
                    yield end_code(ended, waiting)
                    ended, waiting = 0, ""
                yield 0xf0, bits
                zeros, bits = zeros - 16, ""
            if size > 1:
                bits += str(size & 1)
                continue
            if ended:
                yield end_code(ended, waiting)
                ended, waiting = 0, ""
            yield zeros << 4 | 1, ("1" if v > 0 else "0") + bits
            zeros, bits = 0, ""
        if zeros or bits:
            ended, waiting = ended + 1, waiting + bits
            if breaks():
                yield end_code(ended, waiting)
                ended, waiting = 0, ""
    if ended:
        yield end_code(ended, waiting)


# ---- Pictures and scans (annexes A.2, F and G) ----

class Part:
    """A component. Its levels are in zigzag order: rows, columns, 64. They include the squares that only complete the last
    MCUs."""

    def __init__(self, name, across, down, table, levels=None):
        self.name, self.across, self.down, self.table, self.levels = name, across, down, table, levels


class Picture:
    def __init__(self, w, h, bits, parts):
        self.w, self.h, self.bits, self.parts = w, h, bits, parts
        self.across, self.down = max(p.across for p in parts), max(p.down for p in parts)

    def size(self, p):
        """The columns and rows of squares with a part of the picture"""
        return ceil(ceil(self.w * p.across, self.across), 8), ceil(ceil(self.h * p.down, self.down), 8)

    def full_size(self, p):
        """The same for whole MCUs"""
        return ceil(self.w, 8 * self.across) * p.across, ceil(self.h, 8 * self.down) * p.down

    def units(self, numbers):
        """The squares of each MCU: (number in the scan, row, column)"""
        if len(numbers) == 1:
            w, h = self.size(self.parts[numbers[0]])
            return [[(0, y, x)] for y in range(h) for x in range(w)]
        return [[(i, y * self.parts[n].down + dy, x * self.parts[n].across + dx)
                 for i, n in enumerate(numbers) for dy in range(self.parts[n].down) for dx in range(self.parts[n].across)]
                for y in range(ceil(self.h, 8 * self.down)) for x in range(ceil(self.w, 8 * self.across))]


Scan = collections.namedtuple("Scan", "parts first last high low")


def scan_codes(picture, scan, units, breaks):
    """The codes of a restart interval: (class and number in the scan, value, bits), or only bits"""
    parts = [picture.parts[n].levels for n in scan.parts]
    before = [0] * len(parts)
    codes = []
    for i, y, x in (square for unit in units for square in unit):
        z = parts[i][y, x]
        if scan.first == 0 and scan.high:
            codes.append((None, None, str(int(z[0]) >> scan.low & 1)))
        elif scan.first == 0:
            level = int(z[0]) >> scan.low
            codes.append(((0, i), *bits_of(level - before[i])))
            before[i] = level
            if scan.last:
                codes += [((1, i), *c) for c in first_codes([z], 1, scan.last, 0, lambda: True)]
    if scan.first:
        squares = [parts[0][y, x] for unit in units for _, y, x in unit]
        make = later_codes if scan.high else first_codes
        codes += [((1, 0), *c) for c in make(squares, scan.first, scan.last, scan.low, breaks)]
    return codes


def coded_bytes(bits, fill="1"):
    data = int(bits + fill * (-len(bits) % 8), 2).to_bytes(ceil(len(bits), 8), "big") if bits else b""
    return data.replace(b"\xff", b"\xff\0")


def write_scan(picture, scan, rng, interval=0, numbers=4, fill="1"):
    """DHT, SOS and the data. The codes are random, and their numbers are below `numbers`."""
    units = picture.units(scan.parts)
    pieces = [units[i:i + interval] for i in range(0, len(units), interval)] if interval else [units]
    pieces = [scan_codes(picture, scan, piece, lambda: rng.random() < 0.2) for piece in pieces]
    # Encoders write number 0 for codes that the scan doesn't need.
    chosen, used = collections.defaultdict(int), collections.defaultdict(set)
    for key, value, _ in (code for piece in pieces for code in piece):
        if key:
            if key not in chosen:
                chosen[key] = int(rng.integers(numbers))
            used[key[0], chosen[key]].add(value)
    out, known = b"", {}
    for (kind, number), values in used.items():
        counts, values = random_code(rng, values)
        out += segment(0xc4, bytes([kind << 4 | number, *counts, *values]))
        known[kind, number] = codes_of(counts, values)
    header = [len(scan.parts)]
    for i, n in enumerate(scan.parts):
        header += [picture.parts[n].name, chosen[0, i] << 4 | chosen[1, i]]
    out += segment(0xda, bytes(header + [scan.first, scan.last, scan.high << 4 | scan.low]))
    for i, piece in enumerate(pieces):
        if i:
            out += bytes([0xff, 0xd0 + (i - 1) % 8])
        out += coded_bytes("".join((known[key[0], chosen[key]][value] if key else "") + bits for key, value, bits in piece), fill)
    return out


# ---- Random files ----

def sequential_scans(rng, picture):
    """All components, in one or more scans"""
    numbers, scans = list(range(len(picture.parts))), []
    while numbers:
        chosen = sorted(int(n) for n in rng.choice(numbers, rng.integers(1, len(numbers) + 1), replace=False))
        if len(chosen) > 1 and sum(picture.parts[n].across * picture.parts[n].down for n in chosen) > 10:
            continue
        scans.append(Scan(chosen, 0, 63, 0, 0))
        numbers = [n for n in numbers if n not in chosen]
    return scans


def progressive_scans(rng, picture, complete=True, most=13):
    """A random progression (G.1.1.1), and how many bits are missing at its end for each component and level. Without
    `complete`, it may end early. The first scans leave out at most `most` bits."""
    state = [[None] * 64 for _ in picture.parts]
    scans = []
    while any(low != 0 for levels in state for low in levels):
        # The definition wants more of the first levels than their signs.
        if not complete and rng.random() < 0.15 and all(low[0] is not None and low[0] <= picture.bits + 2 for low in state):
            break
        n = int(rng.integers(len(state)))
        first = 0 if state[n][0] is None else int(rng.integers(64)) if rng.random() < 0.7 else 0
        high = state[n][first]
        if high == 0:
            continue
        low = high - 1 if high else min(most, int(rng.choice([0, 0, 1, 2, 3]) if rng.random() < 0.97 else rng.integers(4, 14)))
        chosen, last = [n], first
        if first == 0:
            others = [i for i in range(len(state)) if i != n and state[i][0] == high and rng.random() < 0.7]
            if sum(picture.parts[i].across * picture.parts[i].down for i in [n, *others]) <= 10:
                chosen = sorted([n, *others])
        else:
            while first > 1 and state[n][first - 1] == high:
                first -= 1
            while last < 63 and state[n][last + 1] == high:
                last += 1
            if rng.random() < 0.3:
                first, last = sorted(int(k) for k in rng.integers(first, last + 1, 2))
        scans.append(Scan(chosen, first, last, high or 0, low))
        for i in chosen:
            state[i][first:last + 1] = [low] * (last + 1 - first)
    return scans, state


def last_bits(picture, scans):
    """For each component and level (in rows), does it get its last bit from a scan of its own?"""
    result = [[False] * 64 for _ in picture.parts]
    for scan in scans:
        for n in scan.parts if scan.first and scan.high == 1 else []:
            for k in range(scan.first, scan.last + 1):
                result[n][ZIGZAG[k]] = True
    return result


def expected_levels(picture, state):
    """What a decoder has to read, in rows"""
    result = []
    for i, p in enumerate(picture.parts):
        w, h = picture.size(p)
        levels = p.levels[:h, :w].copy()
        for k, low in enumerate(state[i] if state else []):
            v = levels[..., k]
            levels[..., k] = 0 if low is None else v >> low << low if k == 0 else np.sign(v) * (abs(v) >> low << low)
        rows = np.empty_like(levels)
        rows[..., ZIGZAG] = levels
        result.append(rows.reshape(-1, 64).tolist())
    return result


def random_steps(rng, bits, baseline, drawn):
    """64 steps in rows, and whether each of them has two bytes"""
    most = 2 ** bits - 1 if drawn or baseline else 65535
    steps = [int(v) for v in rng.integers(1, 1 + int(rng.choice([3, 30, most])), 64)]
    return steps, max(steps) > 255 or (not baseline and rng.random() < 0.2)


def random_levels(rng, h, w, bits):
    """Levels of any size, mostly zeros. No picture has most of them."""
    most = 2 ** (bits + 2) - 1
    levels = rng.integers(-most, most + 1, (h, w, 64)) >> rng.integers(0, bits + 3, (h, w, 64))
    levels[rng.random((h, w, 64)) < rng.choice([0.3, 0.8, 0.95, 0.99])] = 0
    levels[rng.random((h, w)) < 0.3, 1:] = 0
    levels[..., 0] = rng.integers(-most - 1, most + 1, (h, w)) >> rng.integers(0, bits + 3)
    return levels


def drawn_levels(rng, h, w, bits, steps):
    """The nearest levels for a plane with waves and an edge"""
    y, x = np.mgrid[:8 * h, :8 * w]
    a, b, c, d = rng.random(4)
    plane = 0.3 * np.sin(a * x + b * y) + np.where(c * x > d * y, 0.2, -0.2) + rng.normal(0, 0.02, x.shape)
    squares = (2 ** bits * plane.clip(-0.5, 0.499)).reshape(h, 8, w, 8).swapaxes(1, 2)
    return np.rint((WAVES.T @ squares @ WAVES).reshape(h, w, 64) / steps).astype(int)[..., ZIGZAG]


USUAL = [[(1, 1)] * 4, [(2, 1), (1, 1), (1, 1), (2, 1)], [(2, 2), (1, 1), (1, 1), (2, 2)], [(1, 2), (1, 1), (1, 1), (1, 2)],
    [(4, 1), (1, 1), (1, 1), (4, 1)]]


def random_factors(rng, count):
    """Any sampling factors that are divisors of the largest ones"""
    while True:
        factors = [[int(f) for f in rng.integers(1, 5, count)] for _ in range(2)]
        if all(max(some) % f == 0 for some in factors for f in some):
            return list(zip(*factors))


def random_picture(rng, w, h, bits):
    """A picture with one, three or four components. It has no levels yet."""
    count = int(rng.choice([1, 3, 3, 3, 4]))
    factors = USUAL[rng.integers(5)] if rng.random() < 0.6 else random_factors(rng, count)
    names = [int(n) for n in rng.choice(256, 4, replace=False)]
    return Picture(w, h, bits, [Part(names[i], *factors[i], int(rng.integers(4))) for i in range(count)])


def filler(rng):
    """Segments and bytes that mean nothing"""
    data = rng.bytes(int(rng.integers(20)))
    return [b"", b"", b"\xff" * 3, segment(0xfe, data), segment(0xe5, data), segment(0xe0, b"JFXX\0" + data)][rng.integers(6)]


def random_file(rng, w, h, drawn):
    """A valid file with any features, and what is in it. If it's `drawn`, its levels come from a picture."""
    process = int(rng.integers(3))
    baseline = process == 0
    bits = 12 if not baseline and rng.random() < 0.3 else 8
    picture, state = random_picture(rng, w, h, bits), None
    if process == 2:
        scans, state = progressive_scans(rng, picture, rng.random() < 0.8)
    else:
        scans = sequential_scans(rng, picture)
    tables = {number: random_steps(rng, bits, baseline, drawn) for number in {p.table for p in picture.parts}}
    segments = [steps_segment(number, *table) + filler(rng) for number, table in tables.items()]
    # Tables can come before or behind the header.
    segments.insert(int(rng.integers(len(segments) + 1)), frame_header(picture, process))
    out, steps, interval = b"\xff\xd8" + filler(rng) + b"".join(segments), {}, 0
    for scan in scans:
        if rng.random() < 0.3:
            interval = int(rng.choice([0, 1, 2, 3, 7, 20]))
            out += segment(0xdd, interval.to_bytes(2, "big"))
        if process < 2 and rng.random() < 0.3:
            # Another table for the components that come now or later
            number = picture.parts[scan.parts[0]].table
            tables[number] = random_steps(rng, bits, baseline, drawn)
            out += steps_segment(number, *tables[number])
        for p in (picture.parts[n] for n in scan.parts):
            if p not in steps:
                steps[p] = tables[p.table][0]
                columns, rows = picture.full_size(p)
                p.levels = drawn_levels(rng, rows, columns, bits, steps[p]) if drawn else random_levels(rng, rows, columns, bits)
        out += filler(rng) + write_scan(picture, scan, rng, interval, 2 if baseline else 4, str(rng.integers(2)))
    out += b"\xff" * int(rng.integers(3)) + b"\xff\xd9" + rng.bytes(int(rng.choice([0, 9])))
    return out, {"w": w, "h": h, "bits": bits, "baseline": baseline, "progressive": process == 2, "scans": len(scans),
        "components": [{"across": p.across, "down": p.down, "steps": steps[p], "squares": list(picture.size(p)), "levels": levels,
            "refined": refined} for p, levels, refined in zip(picture.parts, expected_levels(picture, state), last_bits(picture, scans))]}


# ---- Files with certain features ----

def fixed_picture(factors, bits=8, names=(1, 2, 3, 4), w=40, h=24):
    """A picture that is always the same, and its tables of steps"""
    rng = np.random.default_rng(len(factors))
    picture = Picture(w, h, bits, [Part(names[i], *f, min(i, 1)) for i, f in enumerate(factors)])
    steps = [[2 + k // 4 + k % 3 for k in range(64)], [3 + k // 3 for k in range(64)]][:len(factors)]
    for p in picture.parts:
        columns, rows = picture.full_size(p)
        p.levels = drawn_levels(rng, rows, columns, bits, steps[p.table])
    return picture, steps


def fixed_file(picture, steps, process, scans, interval=0):
    """This picture with these scans"""
    rng = np.random.default_rng(1)
    out = segment(0xdd, interval.to_bytes(2, "big")) if interval else b""
    out += b"".join(steps_segment(i, s) for i, s in enumerate(steps)) + frame_header(picture, process)
    return b"\xff\xd8" + out + b"".join(write_scan(picture, Scan(*scan), rng, interval, 2) for scan in scans) + b"\xff\xd9"


SEQUENTIAL = [([0, 1, 2], 0, 63, 0, 0)]
PROGRESSIVE = [([0, 1, 2], 0, 0, 0, 1), ([0], 1, 5, 0, 2), ([2], 1, 63, 0, 1), ([1], 1, 63, 0, 1), ([0], 6, 63, 0, 2),
    ([0], 1, 63, 2, 1), ([0, 1, 2], 0, 0, 1, 0), ([2], 1, 63, 1, 0), ([1], 1, 63, 1, 0), ([0], 1, 63, 1, 0)]


def by_hand(process, *scans, w=8, bits=8):
    """A gray file with 8 rows. Each scan has its band (Ss, Se, Ah, Al) and its codes: (0 for first levels or 1 for others,
    value, bits behind it), or (None, None, bits). All codes have 8 bits."""
    out = b"\xff\xd8" + steps_segment(0, [1] * 64) + frame_header(Picture(w, 8, bits, [Part(1, 1, 1, 0)]), process)
    for band, codes in scans:
        values = [sorted({c[1] for c in codes if c[0] == kind}) for kind in (0, 1)]
        for kind in (0, 1):
            if values[kind]:
                out += segment(0xc4, bytes([kind << 4] + [0] * 7 + [len(values[kind])] + [0] * 8 + values[kind]))
        out += segment(0xda, bytes([1, 1, 0, band[0], band[1], band[2] << 4 | band[3]]))
        out += coded_bytes("".join((format(values[kind].index(value), "08b") if value is not None else "") + bits for kind, value, bits in codes))
    return out + b"\xff\xd9"


# ---- Changes ----

def split(data):
    """The segments of a file, with their markers. Those of scans end with their coded data. The file has no fill bytes."""
    found, at = [data[:2]], 2
    while data[at + 1] != 0xd9:
        end = at + 2 + int.from_bytes(data[at + 2:at + 4], "big")
        if data[at + 1] == 0xda:
            end = re.compile(rb"\xff(?![\0\xd0-\xd7])").search(data, end).start()
        found.append(data[at:end])
        at = end
    return [*found, data[at:]]


def replaced(data, marker, change, n=0):
    """A file where change(segment) replaces the segment number n with this marker"""
    parts = split(data)
    i = [i for i, part in enumerate(parts) if part[1] == marker][n]
    return b"".join([*parts[:i], change(parts[i]), *parts[i + 1:]])


def behind(data, marker, more, n=0):
    """A file with more bytes behind this segment"""
    return replaced(data, marker, lambda s: s + more, n)


def put(at, *values):
    """A change of the bytes from this place on, for `replaced`"""
    return lambda s: s[:at] + bytes(values) + s[at + len(values):]


def random_change(rng, data):
    """Change, remove or add some bytes."""
    data = bytearray(data)
    for _ in range(int(rng.choice([1, 1, 2, 3]))):
        i, kind = int(rng.integers(2, len(data))), int(rng.integers(6))
        if kind == 0:
            data[i] ^= 1 << int(rng.integers(8))
        elif kind == 1:
            data[i] = int(rng.choice([0, 0xff, 0xd9, 0xda]))
        elif kind == 2:
            del data[i]
        elif kind == 3:
            data.insert(i, int(rng.integers(256)))
        else:
            data[i] = int(rng.integers(256))
    return bytes(data)
