"""Lossy WebP pictures: do native/proofs/Spec/Vp8.lean and other decoders see the same?

Most pictures here come from a small writer, which can use everything that
RFC 6386 allows in a key frame. Others come from the encoders of libwebp, libvpx
and Kotsubu. For each of these files, the planes have to be those of ffmpeg's own
decoder, libwebp and libvpx, bit by bit, and Kotsubu has to convert it.

The other files are at the limits of the format or damaged. The test prints which
decoders show something else there than the definition, or refuse the file. Kotsubu
has to show the right colors of all valid ones.
"""
import ctypes
import ctypes.util
import io
import itertools
import os
import re
import struct
import subprocess
import tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field, replace
from fractions import Fraction
from pathlib import Path

import numpy as np
import PIL
from PIL import Image

from common import ROOT, convert, read

# ---- Tables, from our encoder ----


def table(name, *sizes):
    text = re.search(name + r"[^=]*=(.*?);", (ROOT / "native/vp8/tables.h").read_text(), re.S)[1]
    values = [int(n) for n in re.findall(r"\d+", text)]
    for size in reversed(sizes):
        values = [values[i:i + size] for i in range(0, len(values), size)]
    return values


MEAN_STEPS = table("vp8_dc_steps")
WAVE_STEPS = table("vp8_ac_steps")
MODE_PROBS = table("vp8_mode_probs", 10, 9)
TOKEN_PROBS = table("vp8_token_probs", 8, 3, 11)
UPDATE_PROBS = table("vp8_update_probs", 8, 3, 11)
ZIGZAG = [0, 1, 4, 8, 5, 2, 3, 6, 9, 12, 13, 10, 7, 11, 14, 15]
BANDS = [0, 1, 2, 3, 6, 4, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7]

# The order of modes in the C table differs from the RFC's.
SUBBLOCK_MODES = ["dc", "tm", "ve", "he", "rd", "vr", "ld", "vl", "hd", "hu"]
MODES = ["dc", "v", "h", "tm"]


def paths(tree):
    """For each value in a tree: the numbers of the nodes on its way, and the bools there. Nodes have numbers from the
    root on, and those behind a 0 come first."""
    found, numbers = {}, itertools.count()

    def visit(tree, path):
        if not isinstance(tree, tuple):
            found[tree] = path
            return
        n = next(numbers)
        for bit, branch in enumerate(tree):
            visit(branch, path + [(n, bit)])
    visit(tree, [])
    return found


SEGMENT_TREE = paths(((0, 1), (2, 3)))
Y_TREE = paths(("b", (("dc", "v"), ("h", "tm"))))
SUBBLOCK_TREE = paths(("dc", ("tm", ("ve", (("he", ("rd", "vr")), ("ld", ("vl", ("hd", "hu"))))))))
COLOR_TREE = paths(("dc", ("v", ("h", "tm"))))
TOKEN_TREE = paths(("end", (0, (1, ((2, (3, 4)), ((5, 7), ((11, 19), (35, 67))))))))
# The probabilities of the bits behind the tokens that start at these numbers
EXTRA_BITS = {
    0: [], 1: [], 2: [], 3: [], 4: [], 5: [159], 7: [165, 145], 11: [173, 148, 140], 19: [176, 155, 140, 135],
    35: [180, 157, 141, 134, 130], 67: [254, 254, 243, 230, 196, 177, 153, 140, 133, 130, 129]}


# ---- The writer ----

class Bools:
    """The encoder of RFC 6386, 7.2, with a number of any length for all bits"""

    def __init__(self):
        self.bottom, self.range, self.shifts = 0, 255, 0

    def bool(self, value, prob=128):
        split = 1 + ((self.range - 1) * prob >> 8)
        if value:
            self.bottom += split
            self.range -= split
        else:
            self.range = split
        while self.range < 128:
            self.bottom, self.range, self.shifts = self.bottom * 2, self.range * 2, self.shifts + 1

    def bits(self, value, probs):
        for i, prob in enumerate(probs):
            self.bool(value >> len(probs) - 1 - i & 1, prob)

    def number(self, value, bits):
        self.bits(value, [128] * bits)

    def optional(self, value, bits, signed=True):
        """A flag, and a number if there is one"""
        self.bool(value is not None)
        if value is not None:
            self.number(abs(value), bits)
            if signed:
                self.bool(value < 0)

    def value(self, path, probs):
        for n, bit in path:
            self.bool(bit, probs[n])

    def data(self):
        unused = -(8 + self.shifts) % 8
        return (self.bottom << unused).to_bytes((8 + self.shifts + unused) // 8, "big")


@dataclass
class Segments:
    probs: list = None         # none, or three probabilities (none is 255), to give each macroblock its segment
    data: bool = True
    absolute: bool = False
    quantizer: list = field(default_factory=lambda: [None] * 4)
    level: list = field(default_factory=lambda: [None] * 4)


@dataclass
class Macroblock:
    segment: int = 0
    skip: bool = False
    y: str = "dc"              # "b" is for a mode of each subblock
    subblocks: list = None
    color: str = "dc"
    # Y2 if there is one, 16 squares of Y, 4 of U and 4 of V, with levels in the zigzag order. Zeros at the end are left
    # out, unless they go to the last place.
    levels: list = field(default_factory=lambda: [[]] * 25)


@dataclass
class Frame:
    w: int
    h: int
    macroblocks: list
    version: int = 0
    scales: tuple = (0, 0)
    color_space: int = 0
    clamping: int = 0
    segments: Segments = None
    simple: int = 0
    level: int = 0
    sharpness: int = 0
    deltas: list = None        # none, eight numbers, or an empty list without an update
    partitions: int = 0        # as a power of two
    quantizer: list = field(default_factory=lambda: [40, None, None, None, None, None])
    refresh: int = 0
    updates: dict = field(default_factory=dict)
    skip_prob: int = None

    @property
    def columns(self):
        return (self.w + 15) // 16

    @property
    def rows(self):
        return (self.h + 15) // 16


def write_header(out, f):
    """RFC 6386, 19.2"""
    out.bool(f.color_space)
    out.bool(f.clamping)
    out.bool(f.segments is not None)
    if s := f.segments:
        out.bool(s.probs is not None)
        out.bool(s.data)
        if s.data:
            out.bool(s.absolute)
            for value in s.quantizer:
                out.optional(value, 7)
            for value in s.level:
                out.optional(value, 6)
        for prob in s.probs or []:
            out.optional(prob, 8, signed=False)
    out.bool(f.simple)
    out.number(f.level, 6)
    out.number(f.sharpness, 3)
    out.bool(f.deltas is not None)
    if f.deltas is not None:
        out.bool(f.deltas != [])
        for value in f.deltas:
            out.optional(value, 6)
    out.number(f.partitions, 2)
    out.number(f.quantizer[0], 7)
    for value in f.quantizer[1:]:
        out.optional(value, 4)
    out.bool(f.refresh)
    probs = [[[list(row) for row in rows] for rows in bands] for bands in TOKEN_PROBS]
    for i, j, k, n in itertools.product(range(4), range(8), range(3), range(11)):
        new = f.updates.get((i, j, k, n))
        out.bool(new is not None, UPDATE_PROBS[i][j][k][n])
        if new is not None:
            out.number(new, 8)
            probs[i][j][k][n] = new
    out.optional(f.skip_prob, 8, signed=False)
    return probs


def write_modes(out, f):
    """RFC 6386, 10 and 11"""
    above = [["dc"] * 4 for _ in range(f.columns)]
    for i, m in enumerate(f.macroblocks):
        column = i % f.columns
        if column == 0:
            left = ["dc"] * 4
        if f.segments and f.segments.probs is not None:
            out.value(SEGMENT_TREE[m.segment], [255 if p is None else p for p in f.segments.probs])
        if f.skip_prob is not None:
            out.bool(m.skip, f.skip_prob)
        out.value(Y_TREE[m.y], [145, 156, 163, 128])
        if m.y != "b":
            same = {"dc": "dc", "v": "ve", "h": "he", "tm": "tm"}[m.y]
            above[column], left = [same] * 4, [same] * 4
        else:
            for k, mode in enumerate(m.subblocks):
                x, y = k % 4, k // 4
                a, l = (SUBBLOCK_MODES.index(context) for context in (above[column][x], left[y]))
                out.value(SUBBLOCK_TREE[mode], MODE_PROBS[a][l])
                above[column][x] = left[y] = mode
        out.value(COLOR_TREE[m.color], [142, 114, 183])


def write_levels(out, probs, first, context, levels):
    """The tokens of a square (RFC 6386, 13)"""
    after_zero = False
    for n in range(16 - first):
        p = probs[BANDS[first + n]][context]
        if n == len(levels):
            assert not after_zero
            out.value(TOKEN_TREE["end"], p)
            return
        size = abs(levels[n])
        token = max(t for t in EXTRA_BITS if t <= size)
        out.value(TOKEN_TREE[token][1 if after_zero else 0:], p)
        out.bits(size - token, EXTRA_BITS[token])
        if size:
            out.bool(levels[n] < 0)
        after_zero = size == 0
        context = min(size, 2)


def write_tokens(outs, probs, f):
    """The levels of all macroblocks, row by row into the next partition"""
    # Does the last square in each column (row) have levels? 4 of Y, 2 of U, 2 of V, and Y2
    above = [[0] * 9 for _ in range(f.columns)]
    for i, m in enumerate(f.macroblocks):
        column, row = i % f.columns, i // f.columns
        if column == 0:
            left = [0] * 9
        up, out = above[column], outs[row % len(outs)]
        if f.skip_prob is not None and m.skip:
            kept = 9 if m.y != "b" else 8
            up[:kept] = left[:kept] = [0] * kept
            continue

        def square(kind, first, x, y, levels):
            write_levels(out, probs[kind], first, up[x] + left[y], levels)
            up[x] = left[y] = int(levels != [])
        if m.y != "b":
            square(1, 0, 8, 8, m.levels[0])
        for k in range(16):
            square(*((0, 1) if m.y != "b" else (3, 0)), k % 4, k // 4, m.levels[1 + k])
        for k in range(8):
            place = 4 + k // 4 * 2
            square(2, 0, place + k % 2, place + k // 2 % 2, m.levels[17 + k])


def write_plain(f, first_size, shown=1, inter=0, start=b"\x9d\x01\x2a"):
    """The bytes in front of the first partition (RFC 6386, 9.1)"""
    tag = inter | f.version << 1 | shown << 4 | first_size << 5
    w, h = (size | scale << 14 for size, scale in zip((f.w, f.h), f.scales))
    return tag.to_bytes(3, "little") + start + w.to_bytes(2, "little") + h.to_bytes(2, "little")


def write_partitions(f):
    """The first partition, and those with levels"""
    first, outs = Bools(), [Bools() for _ in range(1 << f.partitions)]
    probs = write_header(first, f)
    write_modes(first, f)
    write_tokens(outs, probs, f)
    return first.data(), [out.data() for out in outs]


def join(f, first, others, **plain):
    sizes = b"".join(len(part).to_bytes(3, "little") for part in others[:-1])
    return write_plain(f, len(first), **plain) + first + sizes + b"".join(others)


def write(f):
    return join(f, *write_partitions(f))


def webp(vp8):
    """The simplest WebP file with these data"""
    chunk = b"WEBPVP8 " + len(vp8).to_bytes(4, "little") + vp8 + bytes(len(vp8) % 2)
    return b"RIFF" + len(chunk).to_bytes(4, "little") + chunk


# ---- Random pictures ----

def steps_of(f, segment):
    """The six steps of a segment (RFC 6386, 14.1): Y, Y2 and colors, each with the first one and the others"""
    base, *deltas = [d or 0 for d in f.quantizer]
    if f.segments and f.segments.data:
        change = f.segments.quantizer[segment] or 0
        base = change if f.segments.absolute else base + change
    y, y2, y2_waves, color, color_waves = (min(127, max(0, base + d)) for d in deltas)
    waves = WAVE_STEPS[min(127, max(0, base))]
    return [MEAN_STEPS[y], waves, 2 * MEAN_STEPS[y2], max(8, WAVE_STEPS[y2_waves] * 155 // 100),
            min(132, MEAN_STEPS[color]), WAVE_STEPS[color_waves]]


def random_square(rng, first, steps, size, most=2000):
    """Levels in the zigzag order for strengths of about this size, but no larger than most"""
    count = 0 if rng.random() < 0.3 else int(min(16, rng.geometric(rng.choice([0.1, 0.3, 0.6]))))
    levels = []
    for place in range(first, count):
        step = steps[0] if place == 0 else steps[1]
        level = round(rng.laplace(0, size / (1 + place)) / step) if rng.random() < 0.7 else 0
        levels.append(int(max(-(most // step), min(most // step, level, 2114), -2114)))
    while levels and levels[-1] == 0:
        levels.pop()
    return levels


def random_macroblock(rng, f, size, modes):
    segment = int(rng.integers(4)) if f.segments and f.segments.probs is not None else 0
    m = Macroblock(segment=segment, y=str(rng.choice(modes)), color=str(rng.choice(MODES)))
    m.skip = f.skip_prob is not None and rng.random() < 0.3
    if m.y == "b":
        m.subblocks = [str(mode) for mode in rng.choice(SUBBLOCK_MODES, 16)]
    if not m.skip and rng.random() < 0.9:
        steps = steps_of(f, segment)
        m.levels = [random_square(rng, 0, steps[2:4], 4 * size)]
        m.levels += [random_square(rng, 0 if m.y == "b" else 1, steps[0:2], size) for _ in range(16)]
        m.levels += [random_square(rng, 0, steps[4:6], size) for _ in range(8)]
    return m


def random_frame(rng, sizes=(1, 2, 7, 15, 16, 17, 31, 32, 33, 47, 48)):
    """A frame that uses everything which the format has"""
    maybe = lambda chance, value: value() if rng.random() < chance else None
    below = lambda n: int(rng.integers(n))
    around = lambda n: below(2 * n + 1) - n
    f = Frame(*(int(n) for n in rng.choice(sizes, 2)), [])
    if rng.random() < 0.1:
        f.w, f.h = 1 + below(20), 128 + below(32)  # more rows of macroblocks than partitions
    f.version, f.scales = below(4), (below(4), below(4))
    f.color_space, f.clamping = int(rng.random() < 0.05), int(rng.random() < 0.05)
    f.simple, f.sharpness = below(2), maybe(0.5, lambda: below(8)) or 0
    f.level = maybe(0.8, lambda: below(64)) or 0
    f.partitions, f.refresh = below(4), below(2)
    f.quantizer = [below(rng.choice([10, 60, 128]))] + [maybe(0.3, lambda: around(15)) for _ in range(5)]
    if rng.random() < 0.5:
        absolute = bool(below(2))

        def changes(most, base):
            """Numbers for four segments. With the frame's number, they are from 0 to most: see `unusual`."""
            return [maybe(0.7, lambda: below(most + 1) - (0 if absolute else base)) for _ in range(4)]
        f.segments = Segments(maybe(0.8, lambda: [maybe(0.7, lambda: 1 + below(255)) for _ in range(3)]), True, absolute,
                              changes(127, f.quantizer[0]), changes(63, f.level))
    f.deltas = maybe(0.5, lambda: maybe(0.8, lambda: [maybe(0.5, lambda: around(63)) for _ in range(8)]) or [])
    f.skip_prob = maybe(0.6, lambda: 1 + below(255))
    if rng.random() < 0.4:
        for _ in range(below(200)):
            f.updates[below(4), below(8), below(3), below(11)] = 1 + below(255)
    size = float(rng.choice([5, 20, 80, 400]))
    modes = [["b"], ["b", *MODES], MODES][below(3)]
    f.macroblocks = [random_macroblock(rng, f, size, modes) for _ in range(f.columns * f.rows)]
    return f


# ---- Encoders ----

def library(name):
    """The library in Pillow's package, or else the one of the system"""
    bundled = sorted(Path(PIL.__file__).parents[1].glob(f"pillow.libs/lib{name}-*.so*"))
    return ctypes.CDLL(str(bundled[0]) if bundled else ctypes.util.find_library(name))


LIBWEBP = library("webp")


class Config(ctypes.Structure):
    """WebPConfig in webp/encode.h"""
    _fields_ = [("lossless", ctypes.c_int), ("quality", ctypes.c_float), ("method", ctypes.c_int)] + [
        (name, ctypes.c_float if name == "target_PSNR" else ctypes.c_int) for name in """image_hint target_size
        target_PSNR segments sns_strength filter_strength filter_sharpness filter_type autofilter alpha_compression
        alpha_filtering alpha_quality pass show_compressed preprocessing partitions partition_limit emulate_jpeg_size
        thread_level low_memory near_lossless exact use_delta_palette use_sharp_yuv qmin qmax""".split()]


class Memory(ctypes.Structure):
    """WebPMemoryWriter"""
    _fields_ = [("mem", ctypes.POINTER(ctypes.c_uint8)), ("size", ctypes.c_size_t), ("max_size", ctypes.c_size_t),
                ("pad", ctypes.c_uint32)]


class Picture(ctypes.Structure):
    """WebPPicture"""
    _fields_ = [
        ("use_argb", ctypes.c_int), ("colorspace", ctypes.c_int), ("width", ctypes.c_int), ("height", ctypes.c_int),
        ("yuv", ctypes.c_void_p * 3), ("yuv_strides", ctypes.c_int * 2), ("a", ctypes.c_void_p),
        ("a_stride", ctypes.c_int), ("pad1", ctypes.c_uint32 * 2), ("argb", ctypes.c_void_p),
        ("argb_stride", ctypes.c_int), ("pad2", ctypes.c_uint32 * 3), ("writer", ctypes.c_void_p),
        ("custom_ptr", ctypes.c_void_p), ("extra_info_type", ctypes.c_int), ("extra_info", ctypes.c_void_p),
        ("stats", ctypes.c_void_p), ("error_code", ctypes.c_int), ("progress_hook", ctypes.c_void_p),
        ("user_data", ctypes.c_void_p), ("pad3", ctypes.c_uint32 * 3), ("pad4", ctypes.c_void_p * 2),
        ("pad6", ctypes.c_uint32 * 8), ("memory", ctypes.c_void_p * 2), ("pad7", ctypes.c_void_p * 2)]


def by_libwebp(pixels, quality, **settings):
    """A file of libwebp's encoder with settings that Pillow doesn't have"""
    config, picture, memory, version = Config(), Picture(), Memory(), 0x0210
    assert LIBWEBP.WebPConfigInitInternal(ctypes.byref(config), 0, ctypes.c_float(quality), version)
    for name, value in settings.items():
        setattr(config, name, value)
    assert LIBWEBP.WebPValidateConfig(ctypes.byref(config)), settings
    assert LIBWEBP.WebPPictureInitInternal(ctypes.byref(picture), version)
    picture.height, picture.width = pixels.shape[:2]
    LIBWEBP.WebPMemoryWriterInit(ctypes.byref(memory))
    picture.writer = ctypes.cast(LIBWEBP.WebPMemoryWrite, ctypes.c_void_p)
    picture.custom_ptr = ctypes.addressof(memory)
    assert LIBWEBP.WebPPictureImportRGB(ctypes.byref(picture), pixels.tobytes(), 3 * picture.width)
    assert LIBWEBP.WebPEncode(ctypes.byref(config), ctypes.byref(picture)), picture.error_code
    data = ctypes.string_at(memory.mem, memory.size)
    LIBWEBP.WebPPictureFree(ctypes.byref(picture))
    LIBWEBP.WebPMemoryWriterClear(ctypes.byref(memory))
    return data


def by_libvpx(pixels, *options):
    """The first frame of a video from libvpx"""
    h, w = pixels.shape[:2]
    video = subprocess.run(["ffmpeg", "-v", "error", "-f", "rawvideo", "-pix_fmt", "rgb24", "-s", f"{w}x{h}", "-i", "-",
                            "-pix_fmt", "yuv420p", "-c:v", "libvpx", *options, "-f", "ivf", "-"],
                           input=pixels.tobytes(), capture_output=True, check=True).stdout
    return video[44:44 + int.from_bytes(video[32:36], "little")]


def by_pillow(pixels, kind="WEBP", **options):
    out = io.BytesIO()
    Image.fromarray(pixels).save(out, kind, **options)
    return out.getvalue()


def random_picture(rng):
    """Something with smooth parts, edges and noise"""
    w, h = (int(n) for n in rng.choice([1, 5, 16, 17, 31, 40, 48, 64], 2))
    y, x = np.mgrid[:h, :w]
    waves = [np.sin(x / rng.uniform(2, 20) + y / rng.uniform(2, 20) + k) for k in range(3)]
    pixels = 128 + rng.choice([20, 60, 120]) * np.stack(waves, axis=2)
    pixels[h // 3:, w // 2:] += rng.integers(-120, 120, 3)
    pixels += rng.normal(0, rng.choice([0, 4, 30]), pixels.shape)
    return np.clip(pixels, 0, 255).astype(np.uint8)


# ---- Decoders ----

LIBWEBP.WebPDecodeYUV.restype = ctypes.POINTER(ctypes.c_uint8)
LIBWEBP.WebPDecodeYUV.argtypes = [ctypes.c_char_p, ctypes.c_size_t] + [ctypes.c_void_p] * 6
LIBWEBP.WebPFree.argtypes = [ctypes.c_void_p]


def halves(w, h):
    return (w + 1) // 2, (h + 1) // 2


def libwebp(vp8):
    """The planes that libwebp decodes, or none"""
    data = webp(vp8)
    w, h, stride, color_stride = (ctypes.c_int() for _ in range(4))
    u, v = ctypes.POINTER(ctypes.c_uint8)(), ctypes.POINTER(ctypes.c_uint8)()
    y = LIBWEBP.WebPDecodeYUV(data, len(data), *map(ctypes.byref, (w, h, u, v, stride, color_stride)))
    if not y:
        return None
    cw, ch = halves(w.value, h.value)
    planes = [np.ctypeslib.as_array(plane, (rows, step))[:, :columns].copy() for plane, rows, step, columns in
              [(y, h.value, stride.value, w.value), (u, ch, color_stride.value, cw), (v, ch, color_stride.value, cw)]]
    LIBWEBP.WebPFree(y)
    return planes


def ivf(vp8, w, h):
    """The data in a video file with a single frame"""
    return (b"DKIF" + struct.pack("<HH4sHHIIII", 0, 32, b"VP80", w, h, 30, 1, 1, 0) +
            struct.pack("<IQ", len(vp8), 0) + vp8)


def ffmpeg(decoder, files):
    """The planes from one of ffmpeg's two decoders: its own one, which is called vp8, or libvpx. Files have their data
    and size. There are no planes for damaged files."""
    with tempfile.TemporaryDirectory() as folder:
        inputs, outputs, results = [], [], []
        for i, (vp8, w, h) in enumerate(files):
            Path(folder, f"{i}.ivf").write_bytes(ivf(vp8, w, h))
            inputs += ["-threads", "1", "-c:v", decoder, "-i", f"{folder}/{i}.ivf"]
            outputs += ["-map", f"{i}:v", "-f", "rawvideo", f"{folder}/{i}.yuv"]
        subprocess.run(["ffmpeg", "-v", "quiet", "-nostdin", *inputs, *outputs])
        for i, (vp8, w, h) in enumerate(files):
            path = Path(folder, f"{i}.yuv")
            data = np.frombuffer(path.read_bytes() if path.exists() else b"", np.uint8)
            cw, ch = halves(w, h)
            if len(data) == w * h + 2 * cw * ch:
                y, u, v = np.split(data, [w * h, w * h + cw * ch])
                results.append([y.reshape(h, w), u.reshape(ch, cw), v.reshape(ch, cw)])
            else:
                results.append(None)
    # A file that a decoder refuses can stop the whole program.
    if len(files) > 1:
        results = [r or ffmpeg(decoder, [f])[0] for r, f in zip(results, files)]
    return results


# ---- The definition ----

CPUS = len(os.sched_getaffinity(0))


@dataclass
class File:
    name: str
    vp8: bytes
    w: int
    h: int


def of_webp(name, data):
    """The VP8 chunk of a file that has nothing else"""
    assert data[12:16] == b"VP8 " and len(data) == 20 + (size := int.from_bytes(data[16:20], "little")) + size % 2
    w, h = Image.open(io.BytesIO(data)).size
    return File(name, data[20:20 + size], w, h)


def definition(files):
    """What the definition says about each file: a dictionary for its picture, or the rule that it breaks"""
    with ThreadPoolExecutor(CPUS) as pool:
        parts = list(pool.map(lambda k: read([webp(f.vp8) for f in files[k::CPUS]]), range(CPUS)))
    movies = [parts[i % CPUS][i // CPUS] for i in range(len(files))]
    # Movie.sound in Files.lean: is the description complete, and does everything in it fit together?
    assert not (incomplete := [f.name for f, movie in zip(files, movies) if "steps" in movie and not movie["sound"]]), incomplete
    return [movie["steps"][0]["video"] if "steps" in movie else movie["damaged"] for movie in movies]


def planes_of(video):
    if isinstance(video, str):
        return None
    w, h = video["w"], video["h"]
    cw, ch = halves(w, h)
    return [np.array(video[name], np.uint8).reshape(shape) for name, shape in [("y", (h, w)), ("u", (ch, cw)), ("v", (ch, cw))]]


def pieces_of(video):
    return [p for m in video["macroblocks"] for p in m["pieces"]]


def others(files, together=25):
    """The planes from all other decoders. A single run of ffmpeg gets this many files."""
    data = [(f.vp8, f.w, f.h) for f in files]
    parts = [data[at:at + together] for at in range(0, len(data), together)]
    with ThreadPoolExecutor(CPUS) as pool:
        ours, libvpx = (pool.map(lambda part, decoder=decoder: ffmpeg(decoder, part), parts) for decoder in ("vp8", "libvpx"))
        return {"ffmpeg": sum(ours, []), "libvpx": sum(libvpx, []), "libwebp": [libwebp(f.vp8) for f in files]}


def same(a, b):
    return a is not None and b is not None and all(np.array_equal(p, q) for p, q in zip(a, b))


def colors(planes):
    """The colors that planes stand for (videoLight in Files.lean), if those of colors change smoothly"""
    h, w = planes[0].shape

    def longer(plane, size):
        """Twice as many rows: 3/4 of the nearest one, and 1/4 of the next one on this side"""
        near = np.arange(size) // 2
        far = np.clip(near + np.where(np.arange(size) % 2, 1, -1), 0, len(plane) - 1)
        return (3 * plane[near] + plane[far]) / 4
    y, u, v = (plane.astype(float) for plane in planes)
    u, v = (longer(longer(plane, h).T, w).T for plane in (u, v))
    y, u, v = (y - 16) * 255 / 219, (u - 128) * 255 / 224, (v - 128) * 255 / 224
    red, blue = y + 1.402 * v, y + 1.772 * u
    green = (y - 0.299 * red - 0.114 * blue) / 0.587
    return np.clip(np.stack([red, green, blue], axis=2), 0, 255)


# ---- Valid files ----

def converted(files, videos):
    """Kotsubu converts these files without losses. How far are the colors from those of the definition's planes?"""
    farthest = 0
    for options in (dict(format="webp", quality=100), dict(format="png")):
        for f, video, result in zip(files, videos, convert([webp(f.vp8) for f in files], **options)):
            assert "data" in result, (f.name, options, result)
            shown = np.asarray(Image.open(io.BytesIO(result["data"])).convert("RGB"), float)
            farthest = max(farthest, abs(shown - colors(planes_of(video))).max())
    # The same tolerance as in Contract.lean (Image.light)
    assert farthest <= 2, farthest
    return farthest


def check_valid(kind, files):
    """All decoders show the same planes, bit by bit, and Kotsubu converts these files."""
    videos = definition(files)
    assert not (damaged := [(f.name, v) for f, v in zip(files, videos) if isinstance(v, str)]), damaged
    for decoder, results in others(files).items():
        different = [f.name for f, video, result in zip(files, videos, results) if not same(planes_of(video), result)]
        assert not different, (decoder, different)
    print(f"{len(files)} files {kind}: the planes of the definition are those of ffmpeg, libvpx and libwebp. "
          f"The colors that Kotsubu makes of them are up to {converted(files, videos):.2f} away.", flush=True)
    return videos


def check_encoders():
    rng = np.random.default_rng(1)
    pictures = [random_picture(rng) for _ in range(24)]
    check_valid("of Pillow", [
        of_webp(f"{i}", by_pillow(p, quality=[0, 5, 30, 60, 80, 95, 100][i % 7], method=i % 5)) for i, p in enumerate(pictures)])
    settings = [dict(
        method=int(rng.integers(7)), segments=int(rng.integers(1, 5)), sns_strength=int(rng.choice([0, 50, 100])),
        filter_strength=int(rng.choice([0, 20, 60, 100])), filter_sharpness=int(rng.integers(8)),
        filter_type=int(rng.integers(2)), autofilter=int(rng.integers(2)), partitions=int(rng.integers(4)),
        low_memory=int(rng.integers(2)), preprocessing=int(rng.integers(3)), partition_limit=int(rng.choice([0, 100])),
        **{"pass": int(rng.integers(1, 5))}) for _ in pictures]
    check_valid("of libwebp with many settings", [
        of_webp(str(s), by_libwebp(p, float(rng.integers(101)), **s)) for p, s in zip(pictures, settings)])
    options = [f"-crf {rng.integers(4, 64)} -b:v 9M -sharpness {rng.integers(8)} -slices {rng.choice([1, 2, 4, 8])} "
               f"-cpu-used {rng.integers(-5, 6)} -static-thresh {rng.choice([0, 1000])} -tune {rng.choice(['psnr', 'ssim'])} "
               f"-deadline {rng.choice(['best', 'good', 'realtime'])}" for _ in pictures]
    check_valid("of libvpx", [
        File(o, by_libvpx(p, *o.split()), p.shape[1], p.shape[0]) for p, o in zip(pictures, options)])


def own_settings(quality):
    """The steps and the filter that Contract.lean wants at this quality (stepsOf and filterOf in Lossy.lean)"""
    x = Fraction(quality, 150) if quality < 75 else Fraction(2 * quality, 100) - 1
    place = max(n for n in range(128) if x * 127 ** 3 <= (127 - n) ** 3)
    mean, waves = MEAN_STEPS[place], WAVE_STEPS[place]
    level = waves // 4 * 300 // 256
    return ([mean, waves, 2 * mean, max(8, waves * 155 // 100), MEAN_STEPS[min(117, max(0, place - 2))], waves],
            0 if level < 2 else min(63, level))


def check_own():
    """Kotsubu's lossy results are valid files with the right steps."""
    rng = np.random.default_rng(2)
    qualities = [1, 10, 25, 40, 50, 60, 70, 75, 82, 90, 95, 99]
    files = []
    for quality in qualities:
        pictures = [by_pillow(random_picture(rng), "PNG") for _ in range(2)]
        files += [of_webp(f"{quality}", r["data"]) for r in convert(pictures, format="webp", quality=quality)]
    videos = check_valid("of Kotsubu", files)
    for f, video in zip(files, videos):
        assert (video["simple"], video["sharpness"]) == (False, 0)
        for m in video["macroblocks"]:
            assert (m["steps"], m["smoothing"]) == own_settings(int(f.name)), (f.name, m["steps"], m["smoothing"])


# ---- Frames of the writer ----

def level_of(f, segment, subblocks):
    """The level of the filter for a macroblock (RFC 6386, 9.3 and 9.4). Does it have a mode for each subblock?"""
    change = f.segments.level[segment] or 0 if f.segments and f.segments.data else 0
    level = change if f.segments and f.segments.absolute else f.level + change
    source, *_, mode, _, _, _ = [d or 0 for d in f.deltas or [0] * 8]
    level = min(63, max(0, level)) + source + (mode if subblocks else 0)
    return min(63, max(0, level)) if f.level else 0


def terms_of(f, m):
    """The steps and levels of all pieces of a macroblock: first those of Y, and then those of both colors"""
    mean, waves, second_mean, second_waves, *color_steps = steps_of(f, m.segment)

    def square(levels, first, steps):
        rows = [0] * 16
        for place, level in zip(ZIGZAG[first:], levels):
            rows[place] = level
        return [[steps[k > 0], level] for k, level in enumerate(rows)]
    if m.y == "b":
        y = [square(levels, 0, (mean, waves)) for levels in m.levels[1:17]]
    else:
        squares = [square(levels, 1, (mean, waves))[1:] for levels in m.levels[1:17]]
        y = [sum(squares, square(m.levels[0], 0, (second_mean, second_waves)))]
    return y + [square(levels, 0, color_steps) for levels in m.levels[17:]]


def unfiltered(f, video):
    """The exact samples of all pieces, put together to planes of whole macroblocks"""
    planes = [np.full((side * f.rows, side * f.columns), np.nan) for side in (16, 8, 8)]
    for p in pieces_of(video):
        x, y, n = p["x"], p["y"], p["side"]
        place = planes[p["plane"]][y:y + n, x:x + n]
        assert place.shape == (n, n) and np.isnan(place).all(), "each place has one piece"
        place[:] = np.reshape(p["samples"], (n, n))
    assert not any(np.isnan(plane).any() for plane in planes), "each place has a piece"
    return planes


def use_everything(frames):
    """Do these frames have all modes, all tokens and all numbers of partitions?"""
    macroblocks = [m for f in frames for m in f.macroblocks]
    levels = {abs(level) for m in macroblocks for square in m.levels for level in square}
    return ({m.y for m in macroblocks} == {"b", *MODES} and {m.color for m in macroblocks} == set(MODES)
            and {mode for m in macroblocks for mode in m.subblocks or []} == set(SUBBLOCK_MODES)
            and {max(t for t in EXTRA_BITS if t <= level) for level in levels} == set(EXTRA_BITS)
            and {f.partitions for f in frames if f.rows > 8} == {0, 1, 2, 3})


def check_random():
    rng = np.random.default_rng(3)
    frames = [random_frame(rng) for _ in range(150)]
    assert use_everything(frames)
    videos = check_valid("of the writer", [File(f"frame {i}", write(f), f.w, f.h) for i, f in enumerate(frames)])
    farthest = 0
    for f, video in zip(frames, videos):
        assert (video["simple"], video["sharpness"]) == (bool(f.simple), f.sharpness)
        for m, found in zip(f.macroblocks, video["macroblocks"], strict=True):
            assert found["steps"] == steps_of(f, m.segment)
            assert found["smoothing"] == level_of(f, m.segment, m.y == "b")
            assert found["plain"] == (m.y == m.color == "dc")
            assert [p["terms"] for p in found["pieces"]] == terms_of(f, m)
        # Level 0 turns off the filter for the same macroblocks.
        decoded = libwebp(write(replace(f, w=16 * f.columns, h=16 * f.rows, level=0)))
        farthest = max(farthest, *(abs(np.clip(a, 0, 255) - b).max() for a, b in zip(unfiltered(f, video), decoded)))
    print(f"The steps, levels and smoothing of each macroblock are what was written. A prediction and its patterns, "
          f"without rounding, are up to {farthest:.3f} away from a decoder's sample before the filter.")
    assert farthest <= 2


# ---- Files that decoders understand in different ways ----

def filled(f, seed=1, size=30, modes=("b", *MODES)):
    """The same frame with random macroblocks"""
    rng = np.random.default_rng(seed)
    return replace(f, macroblocks=[random_macroblock(rng, f, size, modes) for _ in range(f.columns * f.rows)])


def alike(mode, **levels):
    """A frame of macroblocks which only have levels in these squares: `y2`, `y` (the first one) or `u`"""
    squares = [[] for _ in range(25)]
    for name, values in levels.items():
        squares[dict(y2=0, y=1, u=17)[name]] = values
    m = Macroblock(y=mode, subblocks=["dc"] * 16 if mode == "b" else None, levels=squares)
    return Frame(48, 48, [m] * 9, level=40, quantizer=[127, *[None] * 5])


def unusual():
    """Valid frames that no encoder writes, and the decoders which don't show what RFC 6386 says"""
    small = Frame(48, 48, [], quantizer=[30, *[None] * 5])
    yield "Segments without numbers for them", ["libwebp"], filled(replace(
        small, level=40, segments=Segments([128] * 3, data=False)))
    yield "The level 60 + 40 is clamped before 50 is taken away", ["ffmpeg", "libwebp"], filled(replace(
        small, level=60, segments=Segments(level=[40, 0, 0, 0]), deltas=[-50, *[None] * 7]))
    yield "The index 120 + 40 isn't clamped before 15 is taken away", ["libvpx"], filled(replace(
        small, quantizer=[120, *[-15] * 5], segments=Segments(quantizer=[40, 0, 0, 0])))
    yield "A sum with more than 16 bits before the last shift", ["ffmpeg", "libvpx", "libwebp"], alike("dc", u=[248, 100])


def rare_frame(rng):
    """A frame with any numbers for segments and the filter, or with segments that have none"""
    f = random_frame(rng)
    some = lambda most, count: [int(v) if rng.random() < 0.7 else None for v in rng.integers(-most, most + 1, count)]
    f.segments = Segments([int(p) for p in rng.integers(1, 256, 3)], bool(rng.integers(3)), bool(rng.integers(2)),
                          some(127, 4), some(63, 4))
    f.level, f.deltas = int(rng.integers(64)), some(63, 8)
    f.quantizer = [int(rng.integers(128)), *some(15, 5)]
    return filled(f, seed=int(rng.integers(2 ** 32)), size=float(rng.choice([5, 20, 80, 400])))


def strong_frame(rng):
    """A macroblock with levels in two squares that lead to numbers of about 16 bits"""
    f = filled(Frame(16, 16, [], quantizer=[127, *[None] * 5]), seed=int(rng.integers(2 ** 32)))
    m = f.macroblocks[0]
    for i in rng.choice(range(1, 25), 2, replace=False):
        steps = steps_of(f, 0)[4 if i > 16 else 0:][:2]
        m.levels[i] = random_square(rng, int(i <= 16 and m.y != "b"), steps, 40000, most=30000)
    m.skip = False
    return f


def check_unusual():
    cases = list(unusual())
    files = [File(name, write(f), f.w, f.h) for name, _, f in cases]
    videos, results = definition(files), others(files)
    print("Valid frames that encoders don't write:")
    for i, (f, video) in enumerate(zip(files, videos)):
        assert not isinstance(video, str), (f.name, video)
        different = [name for name, planes in results.items() if not same(planes_of(video), planes[i])]
        assert different == cases[i][1], (f.name, different)
        print(f"- {f.name}: other planes from {', '.join(different)}.")
    print(f"The colors that Kotsubu makes of them are up to {converted(files, videos):.2f} away.")
    rng = np.random.default_rng(6)
    frames = [rare_frame(rng) for _ in range(100)] + [strong_frame(rng) for _ in range(400)]
    files = [File(f"frame {i}", write(f), f.w, f.h) for i, f in enumerate(frames)]
    valid = [(f, v) for f, v in zip(files, definition(files)) if v != "the numbers in the transforms fit into 16 bits"]
    # The exact samples are an eighth of the last sums.
    wide = sum(any(abs(s) > 2 ** 12 + 256 for p in pieces_of(v) for s in p["samples"]) for _, v in valid)
    print(f"{len(valid)} random frames like these, {wide} of them with such sums: up to {converted(*zip(*valid)):.2f} away.")
    assert wide > 50


def damaged():
    """Files that break a rule of the definition"""
    f = filled(Frame(48, 48, [], partitions=1, level=20))
    first, others = write_partitions(f)
    good, second = join(f, first, others), 10 + len(first)
    yield "the frame is a key frame", "another kind of frame", join(f, first, others, inter=1)
    yield "the version is from 0 to 3", "version 4", join(replace(f, version=4), first, others)
    yield "the frame is there to be shown", "a hidden frame", join(f, first, others, shown=0)
    yield "a key frame has its start code", "another start code", join(f, first, others, start=b"\x9d\x01\x2b")
    yield "a frame has pixels", "no columns", join(replace(f, w=0), first, others)
    yield "a frame has pixels", "no rows", join(replace(f, h=0), first, others)
    end = "nothing is missing at the end"
    yield end, "9 bytes", good[:9]
    yield end, "a first partition that goes on behind the file", write_plain(f, len(good)) + good[10:]
    yield end, "a partition that goes on behind the file", good[:second] + b"\xff\xff\0" + good[second + 3:]
    yield end, "a first partition without its last 3 bytes", join(f, first[:-3], others)
    yield end, "a partition without its last 2 bytes", join(f, first, [others[0][:-2], others[1]])
    yield end, "a last partition without its last 2 bytes", good[:-2]
    skipped = filled(replace(f, partitions=0, skip_prob=1), size=0)
    skipped.macroblocks = [replace(m, skip=True, levels=[[]] * 25) for m in skipped.macroblocks]
    yield end, "an empty partition that nobody needs", join(skipped, write_partitions(skipped)[0], [b""])
    start = "a partition starts with a byte below 255"
    yield start, "255 at the start of the first partition", join(f, b"\xff" + first[1:], others)
    yield start, "255 at the start of the last partition", join(f, first, [others[0], b"\xff" + others[1][1:]])
    zeros = "a level of 0 has another level behind it"
    yield zeros, "only levels of 0 in Y2", write(alike("dc", y2=[0] * 16))
    yield zeros, "levels of 0 up to the end in Y", write(alike("b", y=[3] + [0] * 15))
    yield zeros, "levels of 0 up to the end in U", write(alike("dc", u=[3] + [0] * 15))
    size = "the numbers in the transforms fit into 16 bits"
    yield size, "a level of Y2 that is 105 * 314", write(alike("dc", y2=[105]))
    yield size, "a level of Y that is -209 * 157", write(alike("b", y=[-209]))
    yield size, "(104 + 60) * 314 behind the first pass for Y2", write(alike("dc", y2=[104, 0, 0, 60]))


def changed(rng, count):
    """Files with random changes behind the plain bytes. Many go on behind their end, so that they don't lack bytes."""
    for i in range(count):
        f = random_frame(rng, sizes=(1, 15, 17, 33))
        data = bytearray(write(f))
        if rng.random() < 0.6:
            data += rng.bytes(200)
        for _ in range(rng.integers(1, 4)):
            data[rng.integers(10, len(data))] = rng.integers(256)
        yield File(f"change {i}", bytes(data), f.w, f.h)


def largest_sum(piece):
    """No sum in the inverse transforms of this piece is larger. Each of the two passes multiplies by 1.307 at most, and 20
    is more than all of its rounding."""
    sizes = [abs(step * level) for step, level in piece["terms"]]
    squares = [sizes]
    if piece["side"] == 16:
        second = sizes[:16]
        squares = [second] + [[sum(second) / 8 + 1, *sizes[i:i + 15]] for i in range(16, 256, 15)]
    return 1.71 * max(map(sum, squares)) + 20


def check_refused(files, rules):
    """What do decoders do with damaged files? Kotsubu refuses them with a code, or converts them, but never crashes."""
    results = others(files, together=1)
    print(f"  {'':50}files   refused by " + "  ".join(results) + "   all show the same")
    for rule in sorted(set(rules)):
        places = [i for i, r in enumerate(rules) if r == rule]
        refused = [f"{sum(planes[i] is None for i in places):{len(name)}}" for name, planes in results.items()]
        first, *more = results.values()
        agreed = sum(all(same(first[i], planes[i]) for planes in more) for i in places)
        print(f"  {rule:50}{len(places):5}{'':14}" + "  ".join(refused) + f"{agreed:20}")
    for f, result in zip(files, convert([webp(f.vp8) for f in files], format="png")):
        assert "data" in result or re.fullmatch("[A-Z_]+", result["error"]), (f.name, result)


def check_damaged():
    rules, files = zip(*((rule, File(name, vp8, 48, 48)) for rule, name, vp8 in damaged()))
    assert definition(files) == list(rules)
    # Vp8l.lean is about the lossless format.
    text = "".join(path.read_text() for path in (ROOT / "native/proofs/Spec").glob("Vp8[.A-Z]*"))
    assert set(rules) == set(re.findall('rule "(.*?)"', text)), "there is a file for each rule"
    print("Files that break a rule:")
    check_refused(files, rules)


def check_changed():
    files = list(changed(np.random.default_rng(4), 200))
    videos = definition(files)
    valid = [(f, video) for f, video in zip(files, videos) if not isinstance(video, str)]
    results = others([f for f, _ in valid])
    agreed, wide = Counter(), 0
    for (f, video), *planes in zip(valid, *results.values()):
        agree = [name for name, p in zip(results, planes) if same(planes_of(video), p)]
        assert planes[-1] is not None, f"libwebp refuses {f.name}"
        if max(map(largest_sum, pieces_of(video))) >= 2 ** 15:
            wide += 1
        else:
            assert agree, f"no decoder shows the planes of {f.name}"
            agreed[" and ".join(agree)] += 1
    print(f"{len(files)} files with random changes, {len(valid)} of them still valid. These decoders show the planes of the "
          f"definition: {dict(agreed)}. {wide} more could have sums with more than 16 bits. The colors that Kotsubu makes are "
          f"up to {converted(*zip(*valid)):.2f} away. The other files are damaged:")
    check_refused(*zip(*((f, video) for f, video in zip(files, videos) if isinstance(video, str))))


if __name__ == "__main__":
    check_encoders()
    check_own()
    check_random()
    check_unusual()
    check_damaged()
    check_changed()
