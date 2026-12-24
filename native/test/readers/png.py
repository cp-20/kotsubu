"""Compare the definitions of zlib streams, PNG and APNG with other decoders and with our package.

png.py [PART...] runs only some parts, for example `png.py streams`. SEED=2 makes other files.
browsercommon.py says how to compare with a browser, too.
"""
import io
import math
import os
import re
import resource
import struct
import subprocess
import sys
import tempfile
import time
import warnings
import zlib
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
from fractions import Fraction
from pathlib import Path

import numpy as np
from PIL import Image

from browsercommon import CHROMIUM, chromium
from common import convert, read
from pngcommon import *

# The definition has fractions, and numbers have 53 bits here.
NOTHING = 1e-9
# Our package takes the nearest level if a color is between two of them. Others take one of these two.
HALF, ONE = 0.5 + NOTHING, 255 / 256 + NOTHING
# Chromium multiplies colors with alpha, and rounds twice.
ROUNDED = 1.6
# With this gamma, our package has to change the colors. It leaves such files to libpng.
LINEAR = "gAMA", struct.pack(">I", 100000)
# A damaged header can ask for more memory than there is.
Image.MAX_IMAGE_PIXELS = 10 ** 6
warnings.simplefilter("ignore")
warnings.simplefilter("error", Image.DecompressionBombWarning)


def check(name, right, problem=""):
    global failures
    if not right:
        failures += 1
        print(f"  WRONG: {name}: {problem}"[:300])


def in_groups(function, files, size):
    """Give these files to several processes at the same time."""
    with ThreadPoolExecutor(4) as pool:
        groups = pool.map(function, [files[i:i + size] for i in range(0, len(files), size)])
        return [result for group in groups for result in group]


# ---- Files, and what the definition says about them ----

@dataclass
class Frame:
    """A picture. Its place is x, y, w and h, and its time is in milliseconds."""
    place: tuple
    light: np.ndarray
    front: bool = False
    after: str = "keep"
    time: Fraction = Fraction(0)


@dataclass
class Case:
    """A valid file, and what is in it"""
    name: str
    data: bytes
    w: int
    h: int
    frames: list
    depth: int = 8
    plays: int = 1
    orientation: int = 1
    profile: bytes = None
    cover: bool = False
    # Other decoders which know everything that is in the file
    readers: list = field(default_factory=list)
    # Do they have to mix colors? Each has its own formula for that.
    mixed: bool = False

    def screens(self):
        """What somebody sees during each frame, in levels (`screens` in Contract.lean)"""
        screen, screens = np.zeros((self.h, self.w, 4), np.uint8), []
        for f in self.frames:
            x, y, w, h = f.place
            before, screen = screen, screen.copy()
            part, top = screen[y:y + h, x:x + w], levels(f.light)
            part[:] = over(top, part) if f.front else top
            screens.append(screen.copy())
            if f.after == "clear":
                part[:] = 0
            screen = before if f.after == "restore" else screen
        return screens

    @property
    def rounded(self):
        """Is a color or alpha between two levels, so that a program has to choose one?"""
        return any(not np.allclose(level := straight(f.light), level.round(), rtol=0, atol=1e-6) for f in self.frames)

    def moving(self):
        """Is it an animation, even if that has a single frame?"""
        return len(self.frames) > 1 or self.cover

    def shown(self):
        """The light of each screen. Only that of a single frame is exact, because no decoder mixes it with another one."""
        if len(self.frames) > 1:
            return [light(s) for s in self.screens()]
        (x, y, w, h), screen = self.frames[0].place, np.zeros((self.h, self.w, 4))
        screen[y:y + h, x:x + w] = self.frames[0].light
        return [screen]


def define(files):
    """What the definition says about files: a case for each valid one, or else the rule that it breaks"""
    results = []
    for data, movie in zip(files, read(files)):
        if "steps" not in movie:
            results.append(movie["damaged"])
            continue
        assert movie["sound"], f"this description isn't complete: {data.hex()}"
        frames = []
        for step in movie["steps"]:
            p = step["pixels"]
            numbers = [v if isinstance(v, int) else int(v[:v.index("/")]) / int(v[v.index("/") + 1:]) for v in p["pixels"]]
            light = np.array(numbers, float).reshape(p["h"], p["w"], 4)
            frames.append(Frame(tuple(step["place"]), light, step["front"], step["after"], Fraction(step["time"])))
        results.append(Case(
            "", data, movie["w"], movie["h"], frames, data[24], movie["plays"], movie["orientation"],
            movie["profile"] and bytes(movie["profile"]), movie["cover"]))
    return results


def described(got, case):
    """What is wrong with the description of a file, or nothing"""
    if isinstance(got, str):
        return got
    for name in "w", "h", "plays", "orientation", "profile", "cover":
        if getattr(got, name) != getattr(case, name):
            return f"another {name}: {getattr(got, name)}"
    if len(got.frames) != len(case.frames):
        return f"{len(got.frames)} frames"
    for i, (a, b) in enumerate(zip(got.frames, case.frames)):
        if (a.place, a.front, a.after, a.time) != (b.place, b.front, b.after, b.time):
            return f"another frame {i}: {a.place} {a.front} {a.after} {a.time}"
        if difference(a.light, b.light) > NOTHING:
            return f"other pixels in frame {i}"
    return ""


# ---- Our package ----

def reason(case):
    """Why our package refuses a valid file or shows something else, if it does. When such a fault is gone, the test
    says so, and its lines here have to go, too."""
    chunks, _ = unpack(case.data)
    types, first = [k for k, _ in chunks], dict(reversed(chunks))
    kind, interlaced = first["IHDR"][9], first["IHDR"][12]
    gama = int.from_bytes(first["gAMA"], "big") if len(first.get("gAMA", b"")) == 4 else 0
    standard = first.get("sRGB") in (b"\0", b"\1", b"\2", b"\3")
    # Our own reader leaves files with a gamma to libpng, and interlaced ones.
    libpng = interlaced or decoding(gama) != 1 and not case.profile and not standard

    if libpng and any(k[2].islower() for k in types):
        return "libpng refuses unknown chunks with a small third letter"
    if libpng and any(zlib_problem(stream, 0) for *_, stream in pictures(chunks)):
        return "libpng and its zlib want a window that is large enough, and at most 30 codes for distances"
    if libpng and any(more_than_rows(stream, first["IHDR"], w, h) for w, h, stream in pictures(chunks)):
        return "libpng refuses more data than the rows need"
    if libpng and kind == 3 and "tRNS" in first and len(first["tRNS"]) > 2 ** case.depth:
        return "libpng doesn't expect more alpha values than indices"

    if case.profile:
        if interlaced and case.profile[12:16] in (b"link", b"abst"):
            return "libpng drops profiles that aren't for a device"
        return ""
    if not libpng:
        return ""
    if decoding(gama) != 1 and standard:
        return "it uses gAMA although there is sRGB"
    if 99950000 <= gama < 2 ** 31:
        return "png_set_gamma() divides a very large gAMA by 100000 once more"
    if case.depth == 16 and 47728 <= gama <= 47847:
        return "libpng doesn't ignore this gAMA for 16 bits"
    # Its table has 2048 values. That is enough if the correction is a small one.
    if case.depth == 16 and decoding(gama) != 1 and not 6000 <= gama <= 56500:
        return "libpng doesn't use all of 16 bits with gAMA"
    return ""


def pictures(chunks):
    """The size and compressed data of the still picture, or of all frames"""
    types = [k for k, _ in chunks]
    if "acTL" not in types[:types.index("IDAT")]:
        return [[*struct.unpack(">II", chunks[0][1][:8]), b"".join(d for k, d in chunks if k == "IDAT")]]
    found = []
    for kind, data in chunks:
        if kind == "fcTL":
            found.append([*struct.unpack(">II", data[4:12]), b""])
        elif kind in ("IDAT", "fdAT") and found:
            found[-1][2] += data[4 * (kind == "fdAT"):]
    return found


def more_than_rows(stream, header, w, h):
    """Is there more data in this stream than the rows of a picture need?"""
    size = 0
    for row, column, down, right in ADAM7 if header[12] else [(0, 0, 1, 1)]:
        columns, rows = len(range(column, w, right)), len(range(row, h, down))
        size += rows * (1 + (columns * SAMPLES[header[9]] * header[8] + 7) // 8) if columns else 0
    try:
        return len(zlib.decompressobj(-15).decompress(stream[2:])) > size
    except zlib.error:
        return False


def usable(profile):
    """Our package keeps profiles for red, green and blue (`usable` in Contract.lean)."""
    return profile if profile and profile[16:20] == b"RGB " else None


def result_of(r, case, format):
    """What is wrong with a result of our package, or nothing"""
    if "error" in r:
        return r["error"]
    played = pillow_plays(r["data"])
    if isinstance(played, str):
        return played
    screens, times, plays, profile = played
    screens = [upright(s, case.orientation) for s in screens]
    if len(case.frames) == 1:
        return "another profile" if profile != usable(case.profile) else differ(screens, case, HALF)
    if profile != (usable(case.profile) if format == "webp" else None):
        return "another profile"
    if any(abs(a - b) > 1e-6 + (format == "png") * half(b) + tie for a, b, tie in zip(times, times_of(case.frames), ties(case.frames))):
        return "other times"
    if plays != min(case.plays or 0, 2 ** (16 if format == "webp" else 31) - 1):
        return f"plays {plays}"
    # If no frame has alpha, Pillow has none for the places without a frame, either.
    return differ(screens, case, NOTHING, opaque=format == "webp" and not r["data"][20] & 16)


def half(time):
    """How far a time in an APNG file may be off. It has 16 bits, so its unit has to be larger for long times."""
    return 0 if time < 2 ** 16 else 5 if time <= 655350 else 50 if time <= 6553500 else 500


def times_of(frames):
    """Whole milliseconds, without adding up what is lost by rounding"""
    ends = [math.floor(sum((f.time for f in frames[:i + 1]), Fraction(1, 2))) for i in range(len(frames))]
    return [min(2 ** 24 - 1, b - a) for a, b in zip([0, *ends], ends)]


def ties(frames):
    """Whether each frame begins or ends almost in the middle between two milliseconds. The clock of our package has
    parts of a millisecond, so it may take the other one."""
    ends = [sum((f.time for f in frames[:i]), Fraction(0)) for i in range(len(frames) + 1)]
    middle = [abs(end % 1 - Fraction(1, 2)) <= Fraction(1, 1000) for end in ends]
    return [a or b for a, b in zip(middle, middle[1:])]


def differ(screens, case, tolerance, mixed=False, opaque=False):
    """What is wrong with these screens, or nothing. With `mixed`, only what somebody sees has to fit."""
    want = case.shown()
    if len(screens) != len(want):
        return f"{len(screens)} instead of {len(want)} frames"
    for i, (got, exact) in enumerate(zip(screens, want)):
        if got.shape != exact.shape:
            return f"{got.shape[1]} x {got.shape[0]} pixels"
        if opaque:
            exact[..., 3] = 255
        d = difference(light(got), exact) if mixed else apart(got, exact)
        if d > tolerance:
            return f"differs by {d:.2f} levels" + f" in frame {i}" * (len(want) > 1)
    return ""


# ---- Zlib streams ----

def complete(symbols, count):
    """The lengths of a code for these symbols, all of which are about the same"""
    n = math.ceil(math.log2(len(symbols)))
    lengths = [0] * count
    for i, s in enumerate(sorted(symbols)):
        lengths[s] = n - (i < 2 ** n - len(symbols))
    return lengths


def one_row(data):
    """A picture whose image data is this. It has a single row without a filter, or a few with 256 bytes."""
    row = 256 if len(data) > 8192 else max(len(data), 2)
    return ihdr(row - 1, max(1, len(data) // row), 8, 0)


def stream_cases():
    """What zlib never writes: a name, a stream, its data, and whether it is valid. The data of a damaged one is what a
    careless decoder could find."""
    def case(name, build, items=None, data=b"", start=b"\x78\x9c", valid=True, tail=None):
        bits = Bits()
        build(bits)
        data = expand(items or [], data)
        stream = zlib_stream(bits.data(), data, start)
        cases.append((name, stream if tail is None else tail(stream), data, valid))

    def own(name, items, lengths, valid=True, data=b"", **options):
        """A block with its own codes, behind a stored one"""
        def build(bits):
            stored(bits, data, last=False)
            dynamic(bits, items, lengths, **options)
        case(name, build, [i for i in items if isinstance(i, int) or i[2] < 30], data, valid=valid)

    cases = []
    some = [0, 1, 2, 1, 1, 256]
    four = complete([0, 1, 2, 256], 257)
    copying = complete([0, 1, 2, 256, 257], 258)

    def all_kinds(bits):
        stored(bits, b"\0\1\2", last=False)
        stored(bits, b"", last=False)
        fixed(bits, [3, 4, pair(5, 2), 256], last=False)
        dynamic(bits, [1, 2, 256], (four, [0]), last=False)
        fixed(bits, [256], last=False)
        dynamic(bits, [2, pair(3, 1), 256], (copying, [1]))
    case("blocks of all kinds", all_kinds, [0, 1, 2, 3, 4, pair(5, 2), 1, 2, 2, pair(3, 1)])
    case("a fourth type of blocks", lambda bits: bits.number(7, 3), some, valid=False)
    case("no last block", lambda bits: fixed(bits, some, last=False), some, valid=False)
    case("no end of the block", lambda bits: fixed(bits, some[:-1]), some, valid=False)
    case("wrong length of a stored block", lambda bits: stored(bits, b"\0\1\2", wrong=1), [0, 1, 2], valid=False)

    own("one code for distances", [0, 1, pair(3, 1), 256], (copying, [1]))
    own("one code for distances with two bits", [0, 1, pair(3, 1), 256], (copying, [2]), valid=False)
    own("no code for distances", some, (four, [0]))
    own("two incomplete codes for distances", some, (four, [2, 2]), valid=False)
    own("three codes with one bit for distances", some, (four, [1, 1, 1]), valid=False)
    own("nothing but an end", [256], ([0] * 256 + [1], [0]), data=b"\0\1\2")
    own("one literal with two bits", [256], ([0] * 256 + [2], [0]), data=b"\0\1\2", valid=False)
    cases.append(("a literal without a code", without_code(literal=True), b"\0\0", False))
    cases.append(("a distance without a code", without_code(literal=False), b"\0\1\1\1\1", False))
    own("32 distances, but none for the last two", [0, 1, pair(3, 2), 256], (copying, complete([0, 1, 29], 32)))
    own("codes for all 32 distances", [0, 1, pair(3, 2), 256], (copying, [5] * 32))
    own("distance 30 of 32", [0, 1, (257, 0, 30, 0), 256], (copying, [5] * 32), valid=False)
    own("287 literals and lengths", some, (four + [0] * 30, [0]), valid=False)
    own("incomplete codes for literals", [0, 1, 256], ([2, 2] + [0] * 254 + [2], [0]), valid=False)
    own("too many codes for literals", [0, 1, 256], ([1, 1] + [0] * 254 + [1], [0]), valid=False)
    own("no code for the end", [0, 1], (complete([0, 1, 2, 3], 257), [0]), valid=False)

    zeros = [(18, 127), (18, 253 - 138 - 11)]
    over = [2, 2] + zeros + [2, (16, 2)]
    own("a repetition over the end of the literals", [0, 1, 255, 256], (complete([0, 1, 255, 256], 257), [2] * 4), runs=over)
    own("a repetition of nothing", some, (four, [0]), runs=[(16, 0)] + over, valid=False)
    own("one length too many", some, (four, [2] * 3), runs=over, valid=False)
    own("one length too few", some, (four, [2] * 5), runs=over, valid=False)
    own("incomplete codes for lengths", some, (four, [0]), first=[4] * 13 + [5] * 5 + [0], runs=[2, 2, 2], valid=False)
    own("too many codes for lengths", some, (four, [0]), first=[4] * 14 + [5] * 5, valid=False)

    case("258 with the symbol for 227 to 257", lambda bits: fixed(bits, [0, 7, (284, 31, 0, 0), 256]), [0, 7, (284, 31, 0, 0)])
    for s in 286, 287:
        case(f"length {s}", lambda bits: fixed(bits, [0, 7, (s, 0, 0, 0), 256]), [0, 7, 7, 7, 7], valid=False)
    for d in 30, 31:
        case(f"distance {d}", lambda bits: fixed(bits, [0, 7, (257, 0, d, 0), 256]), [0, 7, 7, 7, 7], valid=False)
    case("a distance behind the start", lambda bits: fixed(bits, [0, 7, pair(3, 3), 256]), [0, 7, 0, 0, 7], valid=False)
    far = b"".join(b"\0" + rng.integers(0, 256, 255, np.uint8).tobytes() for _ in range(128))

    def back(bits):
        stored(bits, far, last=False)
        fixed(bits, [pair(256, 32768), 256])
    case("the largest distance", back, [pair(256, 32768)], far)
    case("a distance larger than the window", back, [pair(256, 32768)], far, start=b"\x08\x1d")

    def plain(bits):
        fixed(bits, some)
    for name, start in [
            ("method 7", b"\x77\x07"), ("a window of 65536 bytes", b"\x88\x1c"), ("a dictionary", b"\x78\xbb"),
            ("wrong check bits", b"\x78\x9d")]:
        case(name, plain, some, start=start, valid=False)
    for start in b"\x08\x1d", b"\x18\x19", b"\x78\x01", b"\x78\x5e", b"\x78\xda":
        case(f"start {start.hex()}", plain, some, start=start)
    case("something behind the stream", plain, some, tail=lambda s: s + b"abc")
    case("a wrong checksum", plain, some, valid=False, tail=lambda s: s[:-1] + bytes([s[-1] ^ 1]))
    case("a checksum with three bytes", plain, some, valid=False, tail=lambda s: s[:-1])
    case("no checksum", plain, some, valid=False, tail=lambda s: s[:-4])
    case("nothing", plain, some, valid=False, tail=lambda s: b"")
    return cases


def without_code(literal):
    """Only one value of the bit has a meaning, and here is the other one."""
    bits = Bits()
    if literal:
        dynamic(bits, [], ([0] * 256 + [1], [0]))
        bits.code(1, 1)
    else:
        dynamic(bits, [0, 1], (complete([0, 1, 2, 256, 257], 258), [1]))
        bits.code(*codes(complete([0, 1, 2, 256, 257], 258))[257])
        bits.code(1, 1)
    bits.number(0, 40)
    return zlib_stream(bits.data(), b"")


def damaged_streams(n):
    """Streams with a few wrong bits, and what zlib says about them. The checksum is right."""
    for _ in range(n):
        size = int(rng.integers(10, 200))
        data = b"\0" + bytes(rng.integers(0, rng.integers(2, 40), size, np.uint8)) + bytes(rng.integers(0, 256, 5, np.uint8))
        strategy = int(rng.choice([zlib.Z_DEFAULT_STRATEGY] * 3 + [zlib.Z_FIXED]))
        good = compress(data * int(rng.integers(1, 3)), int(rng.integers(0, 10)), strategy=strategy)
        bad = bytearray(good[2:-4])
        for _ in range(rng.integers(1, 4)):
            bad[rng.integers(0, min(len(bad), rng.choice([8, 30, 300])))] ^= 1 << rng.integers(0, 8)
        reader = zlib.decompressobj(-15)
        try:
            found = reader.decompress(bytes(bad))
            problem = None if reader.eof else "incomplete"
        except zlib.error as error:
            found, problem = data, str(error)
        end = len(bad) - len(reader.unused_data)
        yield "random", zlib_stream(bytes(bad[:end]), found) + bytes(bad[end:]), found, problem is None


def zlib_problem(stream, bits=15):
    """What zlib says about a stream, with a window of 2^bits bytes, or with the one in the header for 0"""
    reader = zlib.decompressobj(bits)
    try:
        reader.decompress(stream)
        return None if reader.eof else "incomplete"
    except zlib.error as error:
        return str(error)


def rows_in_front(stream, file):
    """Do the rows of this file come before what is wrong with its stream? They have a byte for each pixel."""
    w, h = struct.unpack(">II", file[16:24])
    # Zlib also looks at what follows the last byte that it's asked for. That may only be the one of the last pixel.
    most = (w + 1) * h - 1
    try:
        return len(zlib.decompressobj(-15).decompress(stream[2:], most)) == most
    except zlib.error:
        return False


def streams():
    cases = [c for c in [*stream_cases(), *damaged_streams(2000)] if len(c[2]) > 1 and c[2][0] == 0]

    def files(*change):
        """Each stream is the image data of a file. It starts with the filter of a row."""
        return [pack([one_row(data), *change, ("IDAT", stream), ("IEND", b"")]) for _, stream, data, _ in cases]
    # Our package reads the first ones with its own code, and the others with libpng.
    own, others = files(), files(LINEAR)
    ours, theirs = (convert(some, format="webp", quality=100) for some in (own, others))
    for (name, stream, data, valid), case, other, first, second in zip(cases, in_groups(define, own, 50), others, ours, theirs):
        check(name, isinstance(case, Case) == valid, case if isinstance(case, str) else "should be damaged")
        problems = {"zlib": zlib_problem(stream), "our reader": first.get("error"), "libpng": second.get("error")}
        refused = [who for who, problem in problems.items() if problem]
        # Our reader doesn't look at what follows the last row, right or wrong.
        ignored = not valid and "our reader" not in refused and rows_in_front(stream, other)
        if len(refused) + ignored != (0 if valid else 3):
            check(name, name != "random", f"refused by {refused}")
            print(f"  {name}: {'valid' if valid else case}; refused by {', '.join(refused)}")
        if isinstance(case, Case):
            rows = np.frombuffer(data, np.uint8)[:(case.w + 1) * case.h].reshape(case.h, case.w + 1, 1)
            pixels = rows[:, 1:].astype(int)
            check(name, abs(case.frames[0].light[..., :1] - pixels).max() < NOTHING, "other data")
            check_ours(name, case, [first])
            corrected = looks(pixels, 8, 0, exponent=decoding(100000))
            check_ours(f"{name}, and gAMA", single("", unpack(other)[0], corrected, 8, decoding(100000)), [second])
    print(f"  {len(cases)} streams, {sum(c[3] for c in cases)} of them are valid")


def check_ours(name, case, results):
    """Our package has to be right, except for its known faults. If one of these makes a difference, return it."""
    what = next((w for r, format in zip(results, ("webp", "png")) if r and (w := result_of(r, case, format))), "")
    why = reason(case)
    check(name, bool(what) == bool(why), f"our package: {what or 'it is right now'}, and the reason: {why or 'unknown'}")
    return f"{why}: {what}" if what else ""


# ---- Decoders ----

# How to turn a picture for each orientation in EXIF data
TURNS = {
    1: lambda a: a, 2: lambda a: a[:, ::-1], 3: lambda a: a[::-1, ::-1], 4: lambda a: a[::-1],
    5: lambda a: a.swapaxes(0, 1), 6: lambda a: np.rot90(a, -1), 7: lambda a: a[::-1, ::-1].swapaxes(0, 1), 8: np.rot90,
}


def upright(got, orientation):
    """Turn a result of our package back"""
    return TURNS[{6: 8, 8: 6}.get(orientation, orientation)](got)


def pillow_plays(data):
    """What Pillow shows during each frame, the times, how often it plays, and the profile, or what it says"""
    try:
        with Image.open(io.BytesIO(data)) as im:
            screens, times = [], []
            for i in range(getattr(im, "n_frames", 1)):
                im.seek(i)
                im.load()
                screens.append(with_pillow(im))
                times.append(im.info.get("duration", 0))
            hidden = getattr(im, "default_image", False)
            return screens[hidden:], times[hidden:], im.info.get("loop"), im.info.get("icc_profile")
    except Exception as error:
        return f"{type(error).__name__}: {error}"


def ffmpeg_shows(files, reader="png_pipe"):
    """The frames which ffmpeg shows, or what it says. It keeps the depth of the samples, and a palette gets colors."""
    with tempfile.TemporaryDirectory() as folder:
        command = ["ffmpeg", "-v", "error", "-threads", "1", "-y"]
        for i, data in enumerate(files):
            Path(folder, f"{i}.png").write_bytes(data)
            command += ["-max_pixels", str(Image.MAX_IMAGE_PIXELS), "-f", reader, "-i", f"{folder}/{i}.png"]
        for i, data in enumerate(files):
            colors = ["-pix_fmt", "rgba"] if data[25:26] == b"\3" else []
            # Some frames don't last. So their times are only numbers here.
            command += ["-map", f"{i}:v", "-vf", "setpts=N", "-fps_mode", "passthrough", *colors,
                        "-c:v", "pam", "-f", "image2pipe", f"{folder}/{i}.pam"]
        done = subprocess.run(command, capture_output=True, text=True, errors="replace")
        # Starting ffmpeg takes longer than its work. But one damaged file stops all.
        if len(files) > 1 and (done.returncode or done.stderr):
            return [result for data in files for result in ffmpeg_shows([data], reader)]
        if done.returncode or done.stderr:
            return [done.stderr.splitlines()[0].split("] ")[-1] if done.stderr else "an error"]
        return [pam(Path(folder, f"{i}.pam").read_bytes()) for i in range(len(files))]


def by_pillow(case, played):
    if isinstance(played, str):
        return played
    screens, _, plays, _ = played
    # Pillow only keeps the upper byte of most samples with 16 bits.
    # Screens of an animation have whole levels here, too.
    d = differ(screens, case, NOTHING if not case.rounded else 1 + NOTHING if len(case.frames) > 1 else ONE, case.mixed)
    return d or f"plays {plays}" * (len(case.frames) > 1 and plays != (case.plays or 0))


def by_ffmpeg(case, screens):
    # It keeps all bits. But the screens of an animation have 8 bits here.
    moving = len(case.frames) > 1
    return screens if isinstance(screens, str) else differ(
        screens, case, NOTHING + moving * ONE * case.rounded + case.mixed * len(case.frames), case.mixed)


def by_chromium(case, r):
    if "error" in r:
        return r["error"]
    d = differ(r["frames"], case, ROUNDED + case.rounded + case.mixed * len(case.frames), mixed=True)
    if d or len(case.frames) == 1:
        return d
    if r["times"] != [math.floor(f.time) for f in case.frames]:
        return "other times"
    # A browser only gives back 24 bits of this number.
    return "" if math.isclose(r["plays"], case.plays or 0, rel_tol=1e-7) else f"plays {r['plays']}"


def judge(cases):
    """What is wrong with the definition, with the results of our package, and with others that should know everything:
    texts for each case, which are empty if all is right"""
    def files(who, moving=None):
        return [c.data for c in cases if who in c.readers and moving in (None, c.moving())]
    webp, png = (convert([c.data for c in cases], format=f, quality=100) for f in ("webp", "png"))
    # The definition also has to read what our package writes, and see the same as Pillow.
    again = iter(in_groups(define, [r["data"] for r in png if "data" in r], 25))
    ffmpeg = {False: iter(in_groups(ffmpeg_shows, files("ffmpeg", False), 12)),
              True: iter(in_groups(lambda some: ffmpeg_shows(some, "apng"), files("ffmpeg", True), 12))}
    browser = iter(chromium(files("Chromium")) if CHROMIUM else [])
    for case, got, first, second in zip(cases, in_groups(define, [c.data for c in cases], 25), webp, png):
        said = {"the definition": described(got, case)}
        if "data" in second:
            result, screens = next(again), pillow_plays(second["data"])[0]
            said["the definition of our PNG"] = result if isinstance(result, str) else differ(screens, result, NOTHING)
        if "Pillow" in case.readers:
            said["Pillow"] = by_pillow(case, pillow_plays(case.data))
        if "ffmpeg" in case.readers:
            said["ffmpeg"] = by_ffmpeg(case, next(ffmpeg[case.moving()]))
        if CHROMIUM and "Chromium" in case.readers:
            said["Chromium"] = by_chromium(case, next(browser))
        yield case, said, check_ours(case.name, case, [first, second])


def compare(cases, strict=True):
    """Check the definition and our package. The others have to agree, too, if this is strict. Print the differences."""
    different = {}
    for case, said, fault in judge(cases):
        for who, what in said.items():
            check(case.name, not what or (who in case.readers and not strict), f"{who}: {what}")
            if what:
                different.setdefault(f"{who}: {what}", []).append(case.name)
        if fault:
            different.setdefault(f"our package: {fault}", []).append(case.name)
    print(f"  {len(cases)} files with {sum(len(c.frames) for c in cases)} frames")
    for who in "Pillow", "ffmpeg", *["Chromium"] * bool(CHROMIUM):
        print(f"  {who} reads {sum(who in c.readers for c in cases)} of them")
    for what, names in different.items():
        print(f"  {what}: {'; '.join(names)}"[:300])


# ---- Still pictures ----

EVERYBODY = ["Pillow", "ffmpeg", "Chromium"]


def single(name, chunks, picture, depth, exponent=1, behind=b"", readers=EVERYBODY, **options):
    """A file with a single picture"""
    h, w = picture.shape[:2]
    return Case(name, pack(chunks) + behind, w, h, [Frame((0, 0, w, h), picture)], depth, readers=[*readers],
                **options)


def samples_for(w, h, depth, kind):
    """Noise, slopes, or a few values"""
    values, shape, style = 2 ** depth, (h, w, SAMPLES[kind]), rng.integers(3)
    if style == 0:
        return rng.integers(0, values, shape)
    if style == 1:
        y, x = np.mgrid[:h, :w]
        slope = x[..., None] * rng.integers(0, 9, shape[2]) + y[..., None] * rng.integers(0, 9, shape[2])
        return (slope * max(1, values // 256) + rng.integers(0, values)) % values
    return rng.integers(0, values, 4)[rng.integers(0, 4, shape)]


def color_chunks(samples, depth, kind, hidden):
    """A palette, and some transparency if it's wanted: chunks, and what `looks` has to know"""
    if kind == 3:
        palette = rng.integers(0, 256, (samples.max() + 1, 3))
        alphas = rng.integers(0, 256, rng.integers(1, len(palette) + 1), np.uint8).tobytes() if hidden else b""
        chunks = [("PLTE", palette.astype(np.uint8).tobytes())] + [("tRNS", alphas)] * hidden
        return chunks, {"palette": palette, "alphas": alphas}
    if not hidden:
        return [], {}
    key = samples[rng.integers(samples.shape[0]), rng.integers(samples.shape[1])]
    return [("tRNS", key.astype(">u2").tobytes())], {"key": key}


def body(samples, depth, interlaced=False):
    """IDAT chunks and the end"""
    return split(compress(scanlines(samples, depth, interlaced, rng)), "IDAT", rng) + [("IEND", b"")]


def exif(orientation, order="big"):
    """EXIF data with two tags"""
    mark, letter = (b"MM\0*", ">") if order == "big" else (b"II*\0", "<")
    return mark + struct.pack(letter + "IHHHIHHHHIHHI", 8, 2, 0x112, 3, 1, orientation, 0, 0x128, 3, 1, 2, 0, 0)


def regular():
    """Usual files with all types, depths, passes, filters, and options of zlib"""
    cases = []

    def add(name, kind, depth, interlaced=False, hidden=False, size=None, filters=(0, 1, 2, 3, 4), extra=(), orientation=1,
            late=(), **options):
        w, h = (int(n) for n in rng.integers(1, rng.choice([5, 9, 20, 40]), 2)) if size is None else size
        samples = samples_for(w, h, depth, kind)
        chunks, look = color_chunks(samples, depth, kind, hidden)
        data = compress(scanlines(samples, depth, interlaced, rng, filters), **options)
        all_chunks = [ihdr(w, h, depth, kind, interlaced), *chunks, *extra, *split(data, "IDAT", rng), *late, ("IEND", b"")]
        name = f"{name}: type {kind}, depth {depth}{', interlaced' * interlaced}{', tRNS' * hidden}, {w} x {h}"
        readers = [*EVERYBODY]
        # These compare the transparent color with other samples than those in the file.
        if hidden and (kind == 0 and depth < 8 or (kind, depth) == (2, 16)):
            readers.remove("Pillow")
        if hidden and kind == 0 and depth < 8:
            readers.remove("ffmpeg")
        picture = looks(samples, depth, kind, **look)
        cases.append(single(name, all_chunks, picture, depth, orientation=orientation, readers=readers))

    for kind, depths in DEPTHS.items():
        for depth in depths:
            for interlaced in False, True:
                for hidden in (False, True) if kind < 4 else (False,):
                    for _ in range(3):
                        add("usual", kind, depth, interlaced, hidden)
    for filter in range(5):
        for kind, depth in (0, 1), (0, 8), (2, 8), (2, 16), (3, 4), (4, 8), (6, 8), (6, 16):
            add(f"filter {filter}", kind, depth, filters=[filter])
    # Adam7 leaves out some passes here.
    for w in range(1, 10):
        for h in 1, 2, 3, 5, 9:
            add("small", 2, 8, True, size=(w, h))
    for level in range(10):
        for strategy in zlib.Z_DEFAULT_STRATEGY, zlib.Z_FIXED, zlib.Z_HUFFMAN_ONLY, zlib.Z_RLE, zlib.Z_FILTERED:
            add(f"level {level}, strategy {strategy}", 6, 8, size=(33, 21),
                level=level, strategy=strategy, bits=int(rng.integers(9, 16)))
    for orientation in range(1, 9):
        for order in "big", "little":
            eXIf = [("eXIf", exif(orientation, order))]
            add(f"orientation {orientation} before IDAT", 2, 8, orientation=orientation, extra=eXIf)
            add(f"orientation {orientation} behind IDAT", 3, 2, orientation=orientation, late=eXIf)
    return cases


def stills():
    compare(regular())


# ---- Files that are only valid after a decision ----

def both(name, kind, depth, chunks=(), hidden=False, change=None, late=(), look=None, size=(7, 6), limit=None, exponent=1,
         **options):
    """A file with these chunks between palette and IDAT, and the same one interlaced. `change` can change all of its
    chunks. `look` has what `looks` needs to know after that."""
    for interlaced in False, True:
        samples = rng.integers(0, limit or 2 ** depth, (size[1], size[0], SAMPLES[kind]))
        colors, known = color_chunks(samples, depth, kind, hidden)
        data = scanlines(samples, depth, interlaced, rng)
        first = [c for c in chunks if c[0] in ("gAMA", "iCCP", "sRGB")]
        front = [*first, *colors, *(c for c in chunks if c not in first)]
        parts = [ihdr(*size, depth, kind, interlaced), *front, ("IDAT", compress(data)), *late, ("IEND", b"")]
        parts = change(parts, data) if change else parts
        want = looks(samples, depth, kind, **known | (look or {}), exponent=exponent)
        yield single(name + ", interlaced" * interlaced, parts, want, depth, exponent, **options)


def decisions():
    """Files which break a rule of the document or where it says little, and what everybody does with them"""
    cases = []
    text = "tEXt", b"Comment\0hello"

    def add(*what, **options):
        cases.extend(both(*what, **options))

    def replace(kind, data):
        return lambda parts, _: [(k, data if k == kind else d) for k, d in parts]

    def rows(more):
        """Other data for the rows"""
        return lambda parts, data: [(k, compress(more(data)) if k == "IDAT" else d) for k, d in parts]

    add("something behind the end", 2, 8, behind=b"more")
    add("a chunk behind the end", 2, 8, behind=chunk("eXIf", exif(6)))
    add("more data in the last IDAT chunk", 2, 8,
        change=lambda parts, _: [(k, d + bytes(9) * (k == "IDAT")) for k, d in parts])
    add("another IDAT chunk without a meaning", 2, 8, late=[("IDAT", b"rest")])
    add("more rows than the header says", 2, 8, change=rows(lambda data: data + data))
    add("one more byte than the rows need", 2, 8, change=rows(lambda data: data + b"\0"))

    colors = rng.integers(0, 256, (16, 3)).astype(np.uint8)
    for depth in 1, 2, 4, 8:
        few = colors[:2 ** depth // 2]
        add(f"indices without a color, depth {depth}", 3, depth, change=replace("PLTE", few.tobytes()), look={"palette": few})
    add("more colors than indices", 3, 2, change=replace("PLTE", colors.tobytes()), look={"palette": colors})
    for alphas in bytes(range(9, 13)), bytes(range(9, 14)):
        add(f"16 colors and {len(alphas)} alpha values for 4 indices", 3, 2, look={"palette": colors, "alphas": alphas},
            change=lambda parts, _: [parts[0], ("PLTE", colors.tobytes()), ("tRNS", alphas), *parts[2:]])
    add("no alpha values in tRNS", 3, 4, chunks=[("tRNS", b"")])
    for kind in 4, 6:
        add(f"tRNS for type {kind}", kind, 8, chunks=[("tRNS", bytes(6))])
    for kind, size in (0, 1), (0, 6), (2, 2), (2, 7):
        add(f"tRNS with {size} bytes for type {kind}", kind, 8, chunks=[("tRNS", bytes(size))])
    add("upper bits in tRNS, gray", 0, 8, chunks=[("tRNS", b"\xff\x07")], limit=16, look={"key": [7]})
    add("upper bits in tRNS, 2 bits", 0, 2, chunks=[("tRNS", b"\xff\xfe")], look={"key": [2]})
    add("upper bits in tRNS, colors", 2, 8, chunks=[("tRNS", b"\1\0\2\1\3\0")], limit=2, look={"key": [0, 1, 0]})
    for kind in 0, 2, 4, 6:
        add(f"a palette for type {kind}", kind, 8, chunks=[("PLTE", colors.tobytes())])
    add("a palette with 7 bytes for type 2", 2, 8, chunks=[("PLTE", bytes(7))])

    add("unknown chunks", 2, 8, chunks=[("abCd", b"x"), ("aBCd", b""), text], late=[("wxYz", b"y"), text])
    add("a third letter which isn't a capital one", 2, 8, chunks=[("abcd", b"x")])
    add("known chunks without a meaning for us", 2, 8, chunks=[
        ("cICP", bytes([9, 16, 0, 1])), ("mDCV", bytes(24)), ("cLLI", bytes(8)), ("cHRM", bytes(32)), ("sBIT", bytes([5, 6, 5])),
        ("bKGD", bytes(6)), ("pHYs", struct.pack(">IIB", 100, 200, 0)), ("sPLT", b"x\0\x08" + bytes(12)),
        ("tIME", bytes([7, 230, 12, 24, 0, 0, 0]))])
    for kind in "cHRM", "sBIT", "bKGD", "pHYs", "tIME", "zTXt", "iTXt", "hIST", "sPLT", "cICP":
        add(f"damaged {kind} chunks", 6, 8, chunks=[(kind, b"??"), (kind, b"")])
    add("broken EXIF data", 2, 8, chunks=[("eXIf", b"MM\0*\0\0\0\x99")])
    add("no EXIF data", 2, 8, chunks=[("eXIf", b"")])
    add("EXIF data that starts as in JPEG files", 2, 8, chunks=[("eXIf", b"Exif\0\0" + exif(6))], orientation=6)

    actl, fctl = ("acTL", struct.pack(">II", 1, 0)), ("fcTL", struct.pack(">IIIIIHHBB", 0, 7, 6, 0, 0, 1, 10, 0, 0))
    add("acTL behind IDAT", 2, 8, chunks=[fctl], late=[actl])
    add("fcTL and fdAT, but no acTL", 2, 8, chunks=[fctl], late=[("fdAT", b"?"), ("fcTL", b"")])

    compare(cases, strict=False)


# ---- Color spaces ----


def gamma(n):
    return "gAMA", struct.pack(">I", n)


def decoding(n):
    """The exponent of a gAMA chunk (13.13), if it has one that decoders use"""
    product = n * 2.2 / 100000
    return 1 / product if 1000 <= n <= 10 ** 7 and not 43182 <= n <= 47847 else 1


def icc(space=b"RGB ", signature=b"acsp", more=0, version=2, kind=b"mntr"):
    """A small color profile. `more` makes its first number wrong."""
    text = rng.integers(65, 90, 300, np.uint8).tobytes()
    size = 144 + len(text)
    start = struct.pack(">I4sI4s4s4s12s4s28s3I48s", size + more, b"none", version << 24, kind, space, b"XYZ ",
                        struct.pack(">6H", 2026, 12, 24, 0, 0, 0), signature, bytes(28), 0xf6d6, 0x10000, 0xd32d, bytes(48))
    return start + struct.pack(">I4sII", 1, b"cprt", 144, len(text)) + text


def iccp(profile, name=b"small", method=0, change=lambda stream: stream):
    return "iCCP", name + bytes([0, method]) + change(zlib.compress(profile))


def colors():
    """gAMA, sRGB and iCCP, and which of them counts (4.3). Other decoders leave the colors as they are."""
    cases = []
    odd, standard, rgb, gray = gamma(100000), ("sRGB", b"\0"), icc(), icc(b"GRAY")

    def add(*what, **options):
        cases.extend(both(*what, **options, size=(8, 8), readers=[]))

    for kind, depths in DEPTHS.items():
        for depth in depths:
            for n in 35000, 55556, *[100000] * (depth < 16):
                add(f"gAMA {n} for type {kind}, depth {depth}", kind, depth, [gamma(n)], hidden=kind < 4, exponent=decoding(n))
    add("dark samples with 16 bits, gAMA 100000", 0, 16, [gamma(100000)], limit=512, exponent=decoding(100000))
    for n in [0, 1, 999, 1000, 20000, 43181, 43182, 45455, 47847, 47848, 65000, 10 ** 7, 10 ** 7 + 1,
              2 ** 31 - 1, 2 ** 31, 2 ** 32 - 1]:
        add(f"gAMA {n}", 2, 8, [gamma(n)], exponent=decoding(n))
    for n in 43181, 43182, 47727, 47728, 47847, 47848:
        add(f"gAMA {n} with 16 bits", 2, 16, [gamma(n)], exponent=decoding(n))
    for size in 0, 3, 5:
        add(f"gAMA with {size} bytes", 2, 8, [("gAMA", bytes([0, 1, 134, 160, 0])[:size])])

    # Without gAMA, sRGB changes nothing. A usual gAMA chunk doesn't, either.
    for intent in range(4):
        add(f"sRGB {intent}", 2, 8, [("sRGB", bytes([intent])), gamma(45455)])
    for name, data in ("sRGB 4", b"\4"), ("sRGB with two bytes", b"\0\0"), ("sRGB without data", b""):
        add(f"{name}, and gAMA", 2, 8, [("sRGB", data), odd], exponent=decoding(100000))
    for kind in DEPTHS:
        add(f"sRGB and an odd gAMA for type {kind}", kind, 8, [standard, odd])
    add("cICP and gAMA", 2, 8, [("cICP", bytes([1, 13, 0, 1])), odd], exponent=decoding(100000))

    for kind in DEPTHS:
        fits, other = (gray, rgb) if kind in (0, 4) else (rgb, gray)
        add(f"a profile for type {kind}", kind, 8, [iccp(fits)], profile=fits)
        add(f"a profile and gAMA for type {kind}", kind, 8, [odd, iccp(fits)], profile=fits)
        add(f"a profile that doesn't fit to type {kind}", kind, 8, [iccp(other)])
        add(f"a profile that doesn't fit to type {kind}, and gAMA", kind, 8, [iccp(other), odd], exponent=decoding(100000))
        if kind != 3:
            # Without a palette, tRNS may be the first one.
            for name, chunk, look in ("gAMA", odd, {"exponent": decoding(100000)}), ("sRGB", standard, {}), ("iCCP", iccp(fits), {"profile": fits}):
                add(f"tRNS in front of {name} for type {kind}", kind, 8, [chunk], hidden=kind < 4,
                    change=lambda parts, _: [parts[0], *sorted(parts[1:-2], key=lambda c: c[0] != "tRNS"), *parts[-2:]], **look)
    add("a profile and sRGB", 2, 8, [iccp(rgb), standard], profile=rgb)
    add("sRGB and a profile", 2, 8, [standard, iccp(rgb)], profile=rgb)
    for name, chunk in [
        ("a name of 1 byte", iccp(rgb, b"x")), ("a name of 79 bytes", iccp(rgb, b"x" * 79)),
        ("bytes behind a profile", iccp(rgb, change=lambda s: s + b"??")),
        ("a wrong checksum for a profile", iccp(rgb, change=lambda s: s[:-1] + bytes([s[-1] ^ 1]))),
        ("no checksum for a profile", iccp(rgb, change=lambda s: s[:-4]))]:
        add(name, 2, 8, [chunk], profile=rgb)
        add(f"{name}, and gAMA", 2, 8, [chunk, odd], profile=rgb)
    for name, chunk in [
        ("a profile without a name", iccp(rgb, b"")), ("a name of 80 bytes", iccp(rgb, b"x" * 80)),
        ("nothing but a name", ("iCCP", b"x" * 9)), ("a compression method 1 for a profile", iccp(rgb, method=1)),
        ("a profile without a signature", iccp(icc(signature=b"acsq"))),
        ("a profile that says it is larger", iccp(icc(more=1))), ("a profile that says it is smaller", iccp(icc(more=-1))),
        ("half of a profile", iccp(rgb, change=lambda s: s[:len(s) // 2])),
        ("a profile without a table", iccp(struct.pack(">I", 128) + rgb[4:128])),
        ("a profile with a part of its table", iccp(struct.pack(">I", 140) + rgb[4:140]))]:
        add(name, 2, 8, [chunk])
        add(name + ", and gAMA", 2, 8, [chunk, odd], exponent=decoding(100000))
    for name, profile in ("a profile with version 4", icc(version=4)), ("a profile that links two devices", icc(kind=b"link")):
        add(name, 2, 8, [iccp(profile)], profile=profile)
    compare(cases)


def deep():
    """Every value of a sample with 16 bits. Our package has to choose one of the two nearest levels."""
    values = np.arange(65536).reshape(256, 256, 1)
    # The samples of a pixel are different, but each of them has all values.
    samples = np.concatenate([values, *(values * n % 65536 for n in (4099, 28657, 40503))], axis=2)

    def add(name, kind, interlaced=False, exponent=1, extra=()):
        own = samples[..., :SAMPLES[kind]]
        chunks = [ihdr(256, 256, 16, kind, interlaced), *extra, *body(own, 16, interlaced)]
        cases.append(single(f"16 bits, {name}", chunks, looks(own, 16, kind, exponent=exponent), 16, exponent))

    cases = []
    for kind in 0, 2, 4, 6:
        add(f"type {kind}", kind)
        add(f"type {kind}, interlaced", kind, True)
    # The last one is linear, and the others are at the limits of what `reason` says.
    for n in 1000, 5500, 6000, 43181, 47848, 56500, 57000, 65000, 100000:
        add(f"gAMA {n}", 0, exponent=decoding(n), extra=[gamma(n)])
    for case, r in zip(cases, convert([c.data for c in cases], format="png")):
        check_ours(case.name, case, [None, r])
        d = apart(pillow_plays(r["data"])[0][0], case.frames[0].light, each=True)[..., 0].reshape(-1)
        far = np.flatnonzero(d > ONE)
        print(f"  {case.name}: up to {d.max():.3f} levels away, for {d.argmax()}"
              + (f"; more than one level for {len(far)} values from {far.min()} to {far.max()}" if len(far) else ""))


# ---- Animations ----

def random_animation(kind, depth, soft=False, simple=False, count=None, still=None, name=None, extra=(), change=None,
                     exponent=1, key=None, **options):
    """An animation with random frames. `soft` is for alpha values which aren't 0 or 255. Simple ones are for Pillow and
    ffmpeg: they can't read interlaced animations or those which don't start with the still picture, and they have no
    transparent places if the type has no alpha. All frames share the `extra` chunks. `change` can change all chunks."""
    w, h, count = int(rng.integers(1, 13)), int(rng.integers(1, 11)), count or int(rng.integers(2, 7))
    interlaced, still = not simple and bool(rng.integers(2)), simple or (bool(rng.integers(2)) if still is None else still)
    filled = simple and kind < 4

    def picture(w, h):
        samples = samples_for(w, h, depth, kind)
        if kind & 4 and not soft:
            samples[..., -1] = np.where(samples[..., -1] % 2, 2 ** depth - 1, 0)
        return samples

    def data(samples):
        return compress(scanlines(samples, depth, interlaced, rng))

    hidden = kind < 4 and not simple and not extra and rng.integers(2)
    colors, look = color_chunks(np.arange(2 ** depth) if kind == 3 else picture(3, 3), depth, kind, hidden)
    if "alphas" in look and not soft:
        look["alphas"] = bytes(255 * (a > 99) for a in look["alphas"])
        colors[1:] = [("tRNS", look["alphas"])] * len(colors[1:])
    look |= {"exponent": exponent} | ({"key": key} if key else {})

    plays = int(rng.choice([0, 1, 3, 2 ** 31 - 1]))
    first = picture(w, h)
    controls, frames, number = [], [], 0
    for i in range(count):
        fw, fh = (w, h) if i == 0 and still else (int(rng.integers(1, n + 1)) for n in (w, h))
        x, y = int(rng.integers(0, w - fw + 1)), int(rng.integers(0, h - fh + 1))
        time = int(rng.choice([0, 1, 7, 65535, rng.integers(1, 99)]))
        unit = int(rng.choice([0, 1, 60, 100, 1000, 65535, rng.integers(1, 99)]))
        after, front = int(rng.choice([0, 2 * (i > 0)] if filled else [0, 1, 2])), int(rng.integers(0, 2))
        controls.append(("fcTL", struct.pack(">IIIIIHHBB", number, fw, fh, x, y, time, unit, after, front)))
        number += 1
        samples = first if i == 0 and still else picture(fw, fh)
        if i > 0 or not still:
            for _, piece in split(data(samples), "fdAT", rng):
                controls.append(("fdAT", struct.pack(">I", number) + piece))
                number += 1
        disposal = ["keep", "clear", "clear" if i == 0 else "restore"][after]
        frames.append(Frame((x, y, fw, fh), looks(samples, depth, kind, **look), bool(front), disposal,
                            Fraction(time * 1000, unit or 100)))
    pictures = split(data(first), "IDAT", rng)
    middle = [controls[0], *pictures, *controls[1:]] if still else [*pictures, *controls]
    control = "acTL", struct.pack(">II", count, plays)
    chunks = [ihdr(w, h, depth, kind, interlaced), control, *extra, *colors, *middle, ("IEND", b"")]
    name = name or (f"type {kind}, depth {depth}{', interlaced' * interlaced}{', soft' * soft}, {count} frames"
                    + ", and a still picture" * (not still))
    # In front of others, frames of a type without alpha are nothing special.
    blended = [f for f in frames[1:] if f.front] if kind & 4 else []
    # Chromium says what color space it is, and leaves the colors as they are.
    readers = ["Chromium"] * (exponent == 1)
    # Pillow and ffmpeg don't expect other chunks between those of a frame.
    if simple and not change:
        # Pillow has another formula for alpha, none for gray with 16 bits, and forgets what was behind a frame.
        if not soft and (kind, depth) != (0, 16) and not any(f.front and f.after == "restore" for f in frames[1:]):
            readers.append("Pillow")
        # ffmpeg doesn't blend samples with 16 bits, or a frame that fills everything and disappears. And it only reads the
        # first frame if samples have less than 8 bits.
        lost = [f for f in blended if depth == 16 or f.place == (0, 0, w, h) and f.after == "clear"]
        if depth >= 8 and not lost:
            readers.append("ffmpeg")
    return Case(name, pack(change(chunks) if change else chunks), w, h, frames, depth, plays or None,
                cover=not still, readers=readers, mixed=soft, **options)


def special_animations():
    """Chunks in unusual places, and chunks which all frames share"""
    text, odd, rgb, gray = ("tEXt", b"Comment\0hello"), gamma(100000), icc(), icc(b"GRAY")

    def behind_control(kind):
        """Put this chunk behind the first fcTL chunk."""
        def change(chunks):
            moved, rest = [c for c in chunks if c[0] == kind], [c for c in chunks if c[0] != kind]
            at = next(i for i, c in enumerate(rest) if c[0] == "fcTL") + 1
            return rest[:at] + moved + rest[at:]
        return change

    def texts_behind(*kinds):
        return lambda chunks: [d for c in chunks for d in ([c, text] if c[0] in kinds else [c])]

    for change, name in [
            (behind_control("acTL"), "acTL behind fcTL"), (behind_control("PLTE"), "PLTE behind fcTL"),
            (texts_behind("acTL", "fcTL"), "texts between frames"), (texts_behind("fdAT"), "texts between the data of a frame")]:
        case = random_animation(3, 8, still=True, simple=True, name=name, change=change)
        # Only the document allows this (4.9.2 and 14.3.2). No other decoder expects it.
        if "data" in name:
            case.readers = []
        yield case
    # Black becomes transparent, and half of the pixels are black.
    for change, name in (None, "tRNS"), (behind_control("tRNS"), "tRNS behind fcTL"):
        yield random_animation(0, 1, still=True, name=name, extra=[("tRNS", b"\0\0")], change=change, key=[0])
    decoded = {"exponent": decoding(100000)}
    yield random_animation(2, 8, still=True, name="gAMA", extra=[odd], **decoded)
    yield random_animation(2, 8, still=True, name="gAMA behind fcTL", extra=[odd], change=behind_control("gAMA"), **decoded)
    yield random_animation(2, 8, still=True, name="a profile", extra=[iccp(rgb)], profile=rgb)
    yield random_animation(2, 8, still=True, name="a profile behind fcTL", extra=[iccp(rgb)], change=behind_control("iCCP"),
                           profile=rgb)
    yield random_animation(2, 8, name="a profile and gAMA", extra=[iccp(rgb), odd], profile=rgb)
    yield random_animation(0, 8, name="a gray profile and gAMA", extra=[iccp(gray), odd], profile=gray)
    for orientation in range(1, 9):
        yield random_animation(6, 8, name=f"orientation {orientation}", extra=[("eXIf", exif(orientation))],
                               orientation=orientation)


def animations():
    """Random and special animations"""
    cases = list(special_animations())
    for kind, depths in DEPTHS.items():
        for depth in depths:
            for soft in False, True:
                cases += [random_animation(kind, depth, soft, simple) for simple in (False, True) for _ in range(8)]
    for still in True, False:
        cases += [random_animation(6, 8, count=1, still=still) for _ in range(6)]
    compare(cases)


# ---- Damaged files ----

def broken():
    """Files that break a single rule: a name, that rule, and the file"""
    samples = rng.integers(0, 4, (4, 5, 3))
    pixels, indices = (compress(scanlines(s, 8, False, rng)) for s in (samples, samples[..., :1]))
    start, picture, end, text = ihdr(5, 4, 8, 2), ("IDAT", pixels), ("IEND", b""), ("tEXt", b"Comment\0hello")
    usual = [start, picture, end]
    palette, alphas = ("PLTE", bytes(range(12))), ("tRNS", b"\1\2")
    indexed = [ihdr(5, 4, 8, 3), palette, ("IDAT", indices), end]
    cases = []

    def add(name, rule, chunks):
        cases.append((name, rule, chunks if isinstance(chunks, bytes) else pack(chunks)))

    def header(at, value):
        return [("IHDR", start[1][:at] + value + start[1][at + len(value):]), picture, end]

    good = pack([start, text, picture, end])
    for name, at in ("a text", 33 + 8), ("IDAT", good.index(b"IDAT") + 5), ("IEND", len(good) - 1), ("IHDR", 30):
        add(f"a wrong CRC of {name}", "each chunk has the right CRC", good[:at] + bytes([good[at] ^ 1]) + good[at + 1:])
    for n in 9, 20, 33, 60, len(good) - 13, len(good) - 12, len(good) - 5, len(good) - 1:
        add(f"{n} bytes of {len(good)}", "nothing is missing at the end", good[:n])
    add("a very long chunk", "numbers with four bytes are less than 2^31", good[:33] + b"\x80\0\0\0" + good[37:])
    for name in "tE1t", "tE t", "\0\0\0\0", "IDA\xd4":
        add(f"a chunk {name!r}", "the type of a chunk has four letters", [start, (name, b""), picture, end])
    add("no IHDR", "IHDR is the first chunk", usual[1:])
    add("a text in front of IHDR", "IHDR is the first chunk", [text, *usual])
    add("no IDAT", "nothing is missing at the end", [start, end])

    order = "the chunks are in the right order"
    for c in LINEAR, iccp(icc()), ("sRGB", b"\0"):
        add(f"{c[0]} behind PLTE", order, [*indexed[:2], c, *indexed[2:]])
        add(f"{c[0]} behind IDAT", order, [start, picture, c, end])
        add(f"two {c[0]} chunks", "no other chunk is there twice", [start, c, c, picture, end])
    add("tRNS in front of PLTE", order, [indexed[0], alphas, *indexed[1:]])
    add("tRNS behind IDAT", order, [*indexed[:-1], alphas, end])
    add("PLTE behind IDAT", order, [indexed[0], indexed[2], palette, end])
    add("PLTE behind IDAT, for type 2", order, [start, picture, palette, end])
    for name, chunks in [
            ("IHDR", [start, *usual]), ("PLTE", [indexed[0], palette, *indexed[1:]]),
            ("tRNS", [*indexed[:2], alphas, alphas, *indexed[2:]]),
            ("eXIf", [start, ("eXIf", exif(3)), picture, ("eXIf", exif(3)), end])]:
        add(f"two {name} chunks", "no other chunk is there twice", chunks)
    add("a text between IDAT chunks", "nothing is between the IDAT chunks",
        [start, ("IDAT", pixels[:9]), text, ("IDAT", pixels[9:]), end])
    for c in "ABCD", "Text", "CgBI":
        add(f"a chunk {c}", "all critical chunks are known", [start, (c, b""), picture, end])
    add("data in IEND", "IEND is empty", [start, picture, ("IEND", b"\0")])

    add("IHDR with 12 bytes", "IHDR has 13 bytes", [("IHDR", start[1][:12]), picture, end])
    add("IHDR with 14 bytes", "IHDR has 13 bytes", [("IHDR", start[1] + b"\0"), picture, end])
    add("no width", "a picture has a width and a height", header(0, bytes(4)))
    add("no height", "a picture has a width and a height", header(4, bytes(4)))
    add("a very large height", "numbers with four bytes are less than 2^31", header(4, b"\x80\0\0\4"))
    # Nobody has enough memory for these.
    for name, at in ("width", 0), ("height", 4):
        for interlaced in False, True:
            sides = start[1][:at] + b"\x7f\xff\xff\xff" + start[1][at + 4:8]
            add(f"the largest {name}{', interlaced' * interlaced}", "there is data for all rows",
                [("IHDR", sides + bytes([16, 6, 0, 0, interlaced])), picture, end])
    for kind in 1, 5, 7, 8:
        add(f"type {kind}", "the type of color is 0, 2, 3, 4 or 6", header(9, bytes([kind])))
    for kind, depth in [(k, d) for k in DEPTHS for d in (0, 1, 2, 3, 4, 8, 16, 32) if d not in DEPTHS[k]]:
        add(f"depth {depth} for type {kind}", "the depth fits to the type of color", header(8, bytes([depth, kind])))
    add("compression method 1", "the compression method is 0", header(10, b"\1"))
    add("filter method 1", "the filter method is 0", header(11, b"\1"))
    add("filter method 64, as in MNG files", "the filter method is 0", header(11, b"\x40"))
    add("interlace method 2", "the interlace method is 0 or 1", header(12, b"\2"))

    for size in 0, 1, 4, 769, 771:
        add(f"a palette with {size} bytes", "a palette has 1 to 256 colors with three bytes",
            [indexed[0], ("PLTE", bytes(size)), *indexed[2:]])
    add("5 alpha values for 4 colors", "there are no more alpha values than colors",
        [*indexed[:2], ("tRNS", bytes(5)), *indexed[2:]])
    add("no palette", "there is a palette", [indexed[0], *indexed[2:]])
    rows = b"".join(b"\0" + bytes(15) for _ in range(4))
    for size in 0, 1, 16, 48, 63:
        add(f"{size} bytes for 4 rows of 16", "there is data for all rows", [start, ("IDAT", compress(rows[:size])), end])
    for at in 0, 48:
        add(f"filter 5 at {at}", "there are five types of filters",
            [start, ("IDAT", compress(rows[:at] + b"\5" + rows[at + 1:])), end])

    # An animation with two frames
    def control(number, w=5, h=4, x=0, y=0, after=0, front=0):
        return "fcTL", struct.pack(">IIIIIHHBB", number, w, h, x, y, 1, 10, after, front)
    actl, second, last = ("acTL", struct.pack(">II", 2, 0)), control(1), ("fdAT", struct.pack(">I", 2) + pixels)
    moving = [start, actl, control(0), picture, second, last, end]
    numbers, large = "the numbers of fcTL and fdAT chunks are 0, 1, 2 and so on", "numbers with four bytes are less than 2^31"
    for name, rule, changes in [
            ("acTL with 9 bytes", "acTL has 8 bytes", {1: ("acTL", bytes(9))}),
            ("no frames", "there are as many frames as acTL says", {1: ("acTL", bytes(8))}),
            ("one frame too few", "there are as many frames as acTL says", {1: ("acTL", struct.pack(">II", 3, 0))}),
            ("one frame too many", "there are as many frames as acTL says", {1: ("acTL", struct.pack(">II", 1, 0))}),
            ("acTL with a very large number", large, {1: ("acTL", struct.pack(">II", 2, 2 ** 31))}),
            ("two acTL chunks", "no other chunk is there twice", {5: actl}),
            ("fcTL with 25 bytes", "fcTL has 26 bytes", {4: ("fcTL", second[1][:25])}),
            ("a frame without a width", "a frame has a width and a height", {4: control(1, w=0)}),
            ("a frame that is too wide", "a frame is inside of the picture", {4: control(1, x=1)}),
            ("a frame that is too high", "a frame is inside of the picture", {4: control(1, y=1)}),
            ("dispose 3", "there are three ways to dispose of a frame", {4: control(1, after=3)}),
            ("blend 2", "there are two ways to blend a frame", {4: control(1, front=2)}),
            ("a small first frame with the still picture", "the still picture is as large as all", {2: control(0, w=4)}),
            ("numbers from 1 on", numbers, {2: control(1), 4: control(2), 5: ("fdAT", struct.pack(">I", 3) + pixels)}),
            ("the same number twice", numbers, {5: ("fdAT", struct.pack(">I", 1) + pixels)}),
            ("fdAT without a number", "nothing is missing at the end", {5: ("fdAT", b"\0\0")})]:
        add(name, rule, [changes.get(i, c) for i, c in enumerate(moving)])
    add("a frame without data", "nothing is missing at the end", [start, actl, picture, control(0), control(1), last, end])
    add("IDAT in the second frame", "only the first frame can have IDAT chunks",
        [start, actl, control(0), ("fdAT", struct.pack(">I", 1) + pixels), control(2), picture, end])
    add("IDAT and fdAT in a frame", "the still picture has only IDAT chunks",
        [start, ("acTL", struct.pack(">II", 1, 0)), control(0), picture, ("fdAT", struct.pack(">I", 1) + pixels), end])
    add("fdAT in front of all frames", "only the still picture is in front of all frames",
        [start, ("acTL", struct.pack(">II", 1, 0)), ("fdAT", struct.pack(">I", 0) + pixels), control(1), picture, end])
    add("a damaged second frame", "there is data for all rows",
        [*moving[:5], ("fdAT", struct.pack(">I", 2) + compress(rows[:9])), end])
    add("a damaged still picture that isn't a frame", "there is data for all rows",
        [start, ("acTL", struct.pack(">II", 1, 0)), ("IDAT", compress(rows[:9])), control(0),
         ("fdAT", struct.pack(">I", 1) + pixels), end])
    return cases


def rules():
    """Break each rule, and print who accepts such a file"""
    cases = broken()
    # `streams` looks at what these files break.
    others = [pack([one_row(data), ("IDAT", stream), ("IEND", b"")]) for _, stream, data, valid in stream_cases() if not valid]
    found = [what if isinstance(what, str) else "valid" for what in in_groups(define, [c[2] for c in cases] + others, 25)]
    for (name, rule, _), what in zip(cases, found):
        check(name, what == rule, f"{what}, and not {rule}")

    folder = Path(__file__).resolve().parents[2] / "proofs/Spec"
    definitions = "".join((folder / f"{f}.lean").read_text() for f in ("Deflate", "PngChunks", "PngColors", "PngPixels", "Apng"))
    texts = re.findall(r'(?:rule|damaged)\s+"([^"]+)"', definitions)
    # Without a usable profile, a file is still valid. And only results have to keep these two rules.
    results = {"no distance is larger than the window", "there are not more codes for distances than have a meaning"}
    for rule in {t for t in texts if "profile" not in t} - results - set(found):
        check(rule, False, "no file breaks this rule")

    files = [c[2] for c in cases]
    accepted = {"Pillow": [not isinstance(pillow_plays(f), str) for f in files],
                "ffmpeg": [isinstance(r, list) and len(r) > 0 for r in in_groups(ffmpeg_shows, files, 4)],
                "our package": ["data" in r for r in convert(files, format="webp", quality=100)]}
    if CHROMIUM:
        accepted["Chromium"] = ["error" not in r for r in chromium(files)]
    print(f"  {len(cases)} files break {len(set(found))} rules")
    for who, each in accepted.items():
        names = [name for (name, _, _), right in zip(cases, each) if right]
        print(f"  {who} accepts {len(names)}: {'; '.join(names)}"[:600 if who == "our package" else 200])


def change(chunks):
    """Do something wrong with a file. The checksums of its chunks will be right."""
    chunks = list(chunks)
    # The first and the last chunk always have to be there.
    i, j = (int(rng.integers(len(chunks)) if rng.random() < 0.1 else rng.integers(1, max(2, len(chunks) - 1))) for _ in range(2))
    kind, data = chunks[i]
    at = int(rng.integers(len(data) + 1))
    match int(rng.integers(8)):
        case 0:
            chunks[i], chunks[j] = chunks[j], chunks[i]
        case 1:
            chunks.insert(j, chunks[i])
        case 2:
            del chunks[i]
        case 3:
            chunks[i] = kind, data[:at]
        case 4:
            chunks[i] = kind, data + bytes(rng.integers(0, 256, rng.integers(1, 5), np.uint8))
        case 5:
            others = [LINEAR, gamma(45455), ("sRGB", b"\0"), ("eXIf", exif(5)), ("tRNS", b"\0\1"), ("PLTE", bytes(range(9))),
                      ("abCD", b""), ("abcD", b"")]
            chunks.insert(j, others[rng.integers(len(others))])
        case _:
            # Small numbers are likely to mean something.
            new = int(rng.choice([rng.integers(0, 9), rng.integers(0, 256)]))
            chunks[i] = kind, data[:at] + bytes([new]) + data[at + 1:]
    return chunks


def changed(i):
    """A file after one or two random changes. Every second one was an animation."""
    kind = int(rng.choice(list(DEPTHS)))
    depth = int(rng.choice(DEPTHS[kind]))
    if i % 2:
        data = random_animation(kind, depth, count=int(rng.integers(1, 4))).data
    else:
        w, h, interlaced = int(rng.integers(1, 9)), int(rng.integers(1, 9)), bool(rng.integers(2))
        samples = samples_for(w, h, depth, kind)
        colors, _ = color_chunks(samples, depth, kind, kind < 4 and rng.integers(2))
        data = pack([ihdr(w, h, depth, kind, interlaced), *colors, *body(samples, depth, interlaced)])
    chunks, _ = unpack(data)
    for _ in range(rng.integers(1, 3)):
        chunks = change(chunks)
    return pack(chunks)


def noise(count=1500, together=250):
    """Random changes. What the definition calls valid, our package has to convert."""
    seen, ignored = Counter(), Counter()
    for at in range(0, count, together):
        files = [changed(at + i) for i in range(together)]
        for data, case, r in zip(files, in_groups(define, files, 25), convert(files, format="png")):
            if isinstance(case, str):
                accepted = ["Pillow"] * (not isinstance(pillow_plays(data), str)) + ["our package"] * ("data" in r)
                seen["damaged, " + (f"but accepted by {' and '.join(accepted)}" if accepted else "and refused by all")] += 1
                ignored[case] += "our package" in accepted
                continue
            what = result_of(r, case, "png")
            why = what and reason(case)
            # Most faults only change some pixels, which may not be there.
            check("noise", not what or why, f"{what}: {data.hex()}")
            seen["valid" + f", but our package: {why}" * bool(why)] += 1
    for what, n in seen.most_common():
        print(f"  {n} {what}")
    broken = "; ".join(f"{rule} ({n})" for rule, n in ignored.most_common() if n)
    print(f"  Our package accepts files that break these rules: {broken}"[:700])


# ---- All parts ----

if __name__ == "__main__":
    failures = 0
    parts = [streams, stills, decisions, colors, deep, animations, rules, noise]
    for part in parts:
        if len(sys.argv) < 2 or part.__name__ in sys.argv[1:]:
            print(part.__name__, flush=True)
            # Each part has the same files, whether others run or not.
            start, rng = time.time(), np.random.default_rng([int(os.environ.get("SEED", 1)), parts.index(part)])
            part()
            print(f"  {time.time() - start:.1f} s")
    most = [resource.getrusage(who).ru_maxrss // 1024 for who in (resource.RUSAGE_SELF, resource.RUSAGE_CHILDREN)]
    print(f"This process needed {most[0]} MB, and no other one more than {most[1]} MB")
    sys.exit(f"{failures} differences" if failures else 0)
