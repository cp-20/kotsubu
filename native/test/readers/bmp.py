"""Compare native/proofs/Spec/Bmp.lean with other programs that read BMP files.

Files come from a writer here, which also says what they show, and from the
encoders of Pillow, imageio and ffmpeg. Pillow, ffmpeg and our package have to
show the same as the definition. Other files break a single rule, or have random
changes.
"""
import io
import random
import struct
import subprocess
import tempfile
import warnings
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from pathlib import Path

import imageio.v3 as imageio
import numpy as np
from PIL import Image

import common

# Broken files can have huge sizes.
warnings.simplefilter("error", Image.DecompressionBombWarning)

# What other programs do in their own way. Their results only count for files
# without it. Each habit has to matter for some file, or it doesn't belong here.
PILLOW = {
    "masks for Pillow": "only the most usual masks are known",
    "alpha with 16 bits": "an alpha mask doesn't count",
    "Windows CE": "BI_ALPHABITFIELDS isn't known",
    "index behind a short table": "its color is what follows the table",
    "many colors": "biClrUsed has to be at most 256",
    "holes": "pixels without a code have the first color",
    "long absolute mode": "indices behind the end of a row belong to the next one",
    "odd start": "in absolute mode, padding depends on the place in the file",
}
FFMPEG = {
    "masks for ffmpeg": "only the most usual masks are known",
    "alpha with 16 bits": "an alpha mask doesn't count",
    "4 bits": "the largest number of a channel with 4 bits is 240",
    "no alpha": "if all pixels have an alpha of 0, they are opaque",
    "fourth byte": "with 32 bits and BI_RGB, the fourth byte is alpha",
    "Windows CE": "BI_ALPHABITFIELDS isn't known",
    "header 52": "headers with 52 bytes aren't known",
    "file size": "bfSize has to be larger than bfOffBits",
    "padding": "if bytes at the end of the last row are missing, all rows have none",
    "short table": "the table has to be complete, or has 3 bytes for each color",
    "small core table": "the table of a BITMAPCOREHEADER has 4 bytes for each color if there is room for them",
    "index": "colors behind the table are transparent",
    "holes": "pixels without a code have the first color",
    "long": "indices behind the end of a row are an error, or belong to the next one",
}

# ---- Write files ----


def rows(w, h, bits, numbers, down=False, whole=True):
    """Numbers with so many bits, row by row. Each row fills a multiple of four bytes, maybe without the last one."""
    data = []
    for y in range(h) if down else reversed(range(h)):
        value, size = 0, (w * bits + 7) // 8
        for number in numbers[y * w:(y + 1) * w]:
            # Large numbers have their lowest byte first.
            value = value << bits | (int.from_bytes(number.to_bytes(bits // 8, "little"), "big") if bits > 8 else number)
        data += [(value << size * 8 - w * bits).to_bytes(size, "big"), bytes(-size % 4)]
    return b"".join(data if whole else data[:-1])


def bmp(w, h, bits, pixels, size=40, compression=0, masks=(), table=(), used=0, down=False, planes=1, start=None, gap=b"", junk=0, file_size=None):
    """A file with everything in its usual place"""
    if size == 12:
        header = struct.pack("<IHHHH", size, w, h, planes, bits)
    else:
        header = struct.pack("<IiiHHIIiiII", size, w, -h if down else h, planes, bits, compression, junk, junk, junk, used, junk)
    header += struct.pack(f"<{len(masks)}I", *masks)
    header += bytes([junk & 255]) * (size - len(header))
    header += b"".join(bytes([b, g, r] + [junk & 255] * (size > 12)) for r, g, b in table) + gap
    start = 14 + len(header) if start is None else start
    file_size = 14 + len(header) + len(pixels) if file_size is None else file_size
    return b"BM" + struct.pack("<III", file_size, junk, start) + header + pixels


# ---- Random files ----

SIZES = [40, 40, 52, 56, 108, 124]
USUAL = {16: [(0xF800, 0x7E0, 0x1F), (0x7C00, 0x3E0, 0x1F)],
         32: [(0xFF0000, 0xFF00, 0xFF), (0xFF000000, 0xFF0000, 0xFF00), (0xFF, 0xFF00, 0xFF0000)]}
BLACK = (0, 0, 0, 255)


def some(chance):
    return random.random() < chance


class Case:
    """A file, the exact colors of its pixels (multiplied with alpha), and which habits of other programs may matter"""

    def __init__(self, data, w, h, pixels, odd=()):
        self.data, self.w, self.h, self.pixels, self.odd = data, w, h, pixels, set(odd)


def random_numbers(count, known):
    """Noise, or runs"""
    if some(0.5):
        return random.choices(known, k=count)
    result = []
    while len(result) < count:
        result += [random.choice(known)] * random.randint(1, 40)
    return result[:count]


def random_codes(w, h, bits, known, odd):
    """Codes of "Bitmap Compression", and the index of each pixel, from the lowest row to the highest. None has no code."""
    data, found, simple, x, y = [], [None] * (w * h), some(0.4), 0, 0
    pack = (lambda v: [a << 4 | b for a, b in zip(v[::2], v[1::2])]) if bits == 4 else list
    while y < h:
        left, last = w - x, y == h - 1
        if not left or (not simple and some(0.05)):
            stop = some(0.8) if last else not simple and some(0.05)
            if left or (stop and not last):
                odd.add("holes")
            if last and not left and some(0.1):
                break  # The file ends with the last pixel.
            data += [0, 1] if stop else [0, 0]
            x, y = 0, h if stop else y + 1
        elif not simple and some(0.05):
            odd.add("holes")
            right, up = random.randint(0, min(left, 255)), random.randint(0, h - y)
            data += [0, 2, right, up]
            x, y = x + right, y + up
        else:
            count = random.randint(1, 255 if not simple and some(0.1) else min(255, left))
            absolute = some(0.4) and count > 2
            if absolute:
                values = random.choices(known, k=count)
                stored = pack(values + [0] * (count % 2))[:(count * bits + 7) // 8]
                data += [0, count] + stored + [0] * (len(stored) % 2)
            else:
                pair = random.choices(known, k=8 // bits)
                values = (pair * count)[:count]
                data += [count] + pack(pair)
            if count > left:
                odd |= {"long", "long absolute mode"} if absolute else {"long"}
            found[y * w + x:y * w + min(w, x + count)] = values[:left]
            x = min(w, x + count)
    return bytes(data), found


def finish(w, h, bits, pixels, size, odd, **options):
    """A file with random numbers in the fields that don't matter"""
    file_size = random.choice([None, None, None, None, 0, 14 + size, 2 ** 32 - 1])
    odd |= {"file size"} if file_size == 0 else set()
    odd |= {"header 52"} if size == 52 else set()
    return bmp(w, h, bits, pixels, size, gap=bytes(random.choice([0, 0, 1, 2, 30])), junk=random.choice([0, 0, 255, 12345]),
               file_size=file_size, **options)


def indexed():
    """1, 4 or 8 bits for the index of a color"""
    w, h, bits, size = random.randint(1, 32), random.randint(1, 20), random.choice([1, 4, 8]), random.choice([12, *SIZES])
    odd, most, used = set(), 1 << bits, 0
    count = most if some(0.4) else random.randint(1, most)
    table = [tuple(random.randbytes(3)) for _ in range(count)]
    if count < most:
        used = count if size > 12 and some(0.8) else 0
        if not used and size > 12:
            odd.add("short table")
    elif size > 12 and some(0.3):
        used = random.choice([most, most + 5, 2 ** 32 - 1])
        odd |= {"many colors"} if used > 256 else set()
    known = list(range(count))
    if count < most and some(0.1):
        odd |= {"index"} if used else {"index", "index behind a short table"}
        known.append(random.randrange(count, most))
    compression = {4: 2, 8: 1}[bits] if bits > 1 and size > 12 and some(0.6) else 0
    down, whole = size > 12 and not compression and some(0.3), some(0.8)
    if compression:
        pixels, found = random_codes(w, h, bits, known, odd)
        found = [found[(h - 1 - y) * w + x] for y in range(h) for x in range(w)]
    else:
        found = random_numbers(w * h, known)
        pixels = rows(w, h, bits, found, down, whole)
        odd |= {"padding"} if len(pixels) % 4 else set()
    data = finish(w, h, bits, pixels, size, odd, compression=compression, table=table, used=used, down=down)
    if compression and data[10] % 2:
        odd.add("odd start")
    room = int.from_bytes(data[10:14], "little") - 14 - size
    if size == 12 and room >= 4 * min(256, room // 3):
        odd.add("small core table")
    return Case(data, w, h, [(*table[i], 255) if i is not None and i < count else BLACK for i in found], odd)


def value(pixel, mask):
    """The bits under a mask, as a part of their largest number"""
    return Fraction((pixel & mask) * 255, mask)


def random_masks(bits, four):
    """Red, green, blue and alpha, which may have no bits"""
    if some(0.6):
        masks = random.choice(USUAL[bits])
        rest = 2 ** bits - 1 ^ masks[0] ^ masks[1] ^ masks[2]
        return (*masks, rest if four and some(0.5) else 0)
    cuts = sorted(random.sample(range(bits + 1), 5))
    masks = [2 ** b - 2 ** a for a, b in zip(cuts, cuts[1:])]
    random.shuffle(masks)
    return (*masks[:3], masks[3] if four and some(0.7) else 0)


def direct():
    """16, 24 or 32 bits with the values of a color"""
    w, h, bits = random.randint(1, 20), random.randint(1, 20), random.choice([16, 24, 32])
    size, odd = random.choice([12, *SIZES] if bits == 24 else SIZES), set()
    masks = (0x7C00, 0x3E0, 0x1F, 0) if bits == 16 else (0xFF0000, 0xFF00, 0xFF, 0)
    compression = 0 if bits == 24 or some(0.3) else 6 if some(0.15) else 3
    given = (*masks[:3], random.choice([0, 0xFF000000]))[:0 if size <= 40 else 3 if size == 52 else 4]
    if compression:
        four = compression == 6 or size >= 56
        masks = random_masks(bits, four)
        given = masks[:4 if four else 3]
        if four and not masks[3] and bits == 16 and some(0.3):
            # Pixels don't have these bits.
            given = (*masks[:3], 0xFF000000)
        odd |= {"alpha with 16 bits"} if masks[3] and bits == 16 else set()
        odd |= {"masks for ffmpeg", "masks for Pillow"} if masks[:3] not in USUAL[bits] else set()
        odd |= {"masks for Pillow"} if masks == (0xFF, 0xFF00, 0xFF0000, 0) else set()
        odd |= {"Windows CE"} if compression == 6 else set()
    elif bits == 32:
        odd.add("fourth byte")
    pixels = random_numbers(w * h, [random.randrange(1 << bits) for _ in range(random.choice([1, 9, 99]))])
    if masks[3] and not any(pixel & masks[3] for pixel in pixels):
        odd.add("no alpha")
    down = size > 12 and some(0.3)
    data = rows(w, h, bits, pixels, down, some(0.8))
    odd |= {"padding"} if len(data) % 4 else set()
    data = finish(w, h, bits, data, size, odd, compression=compression, masks=given, down=down)
    found = []
    for pixel in pixels:
        alpha = value(pixel, masks[3]) if masks[3] else 255
        found.append((*(value(pixel, mask) * alpha / 255 for mask in masks[:3]), alpha))
    return Case(data, w, h, found, odd)


def chosen_cases():
    """Files for features that are rare"""
    # 4 × 4 pixels with 16 colors, and the pixels start right behind these
    colors, indices = [(17 * i, 0, 255 - 17 * i) for i in range(16)], list(range(16))
    for size, odd in [(12, []), (40, ["short table"])]:
        yield Case(bmp(4, 4, 8, rows(4, 4, 8, indices), size, table=colors), 4, 4, [(*colors[i], 255) for i in indices], odd)
    yield Case(bmp(8, 1, 4, rows(8, 1, 4, [0, 1, 2, 3] * 2), 12, table=colors[:3]), 8, 1,
               [(*color, 255) for color in [*colors[:3], (0, 0, 0)] * 2], ["index", "index behind a short table"])
    # Two colors, and room for 4 bytes for each of them
    yield Case(bmp(2, 1, 1, rows(2, 1, 1, [0, 1]), 12, table=colors[:2], gap=bytes(2)), 2, 1,
               [(*color, 255) for color in colors[:2]], ["small core table"])
    # The last row ends early.
    c = [(*color, 255) for color in colors]
    yield Case(bmp(1, 2, 24, bytes([1, 0, 0, 0, 2, 0, 0])), 1, 2, [(0, 0, 2, 255), (0, 0, 1, 255)], ["padding"])
    # A pixel without a code, and absolute mode at an odd place
    yield Case(bmp(2, 1, 8, bytes([1, 1, 0, 1]), 40, 1, table=colors[:4], used=4), 2, 1, [c[1], BLACK], ["holes"])
    yield Case(bmp(3, 2, 8, bytes([0, 3, 1, 2, 3, 0, 0, 0, 3, 1, 0, 1]), 40, 1, table=colors[:4], used=4, gap=b"\0"), 3, 2,
               [c[1], c[1], c[1], c[1], c[2], c[3]], ["odd start"])
    # More indices than the row has left
    yield Case(bmp(2, 2, 8, bytes([0, 4, 1, 2, 3, 3, 0, 0, 2, 1, 0, 1]), 40, 1, table=colors[:4], used=4), 2, 2,
               [c[1], c[1], c[1], c[2]], ["long", "long absolute mode"])
    # The picture ends if a delta goes behind its top.
    yield Case(bmp(2, 2, 8, bytes([2, 1, 0, 2, 0, 3, 2, 2, 0, 1]), 40, 1, table=colors[:4], used=4), 2, 2,
               [BLACK, BLACK, c[1], c[1]], ["holes"])
    # Masks for alpha
    yield Case(bmp(2, 1, 32, struct.pack("<II", 0x123456, 0xFF), 124, 3, (0xFF0000, 0xFF00, 0xFF, 0xFF000000)), 2, 1,
               [(0, 0, 0, 0)] * 2, ["no alpha"])
    yield Case(bmp(2, 1, 16, struct.pack("<HH", 0xFC00, 0x7C00), 56, 3, (0x7C00, 0x3E0, 0x1F, 0x8000)), 2, 1,
               [(255, 0, 0, 255), (0, 0, 0, 0)], ["alpha with 16 bits"])
    # 4 bits for each color
    pixels = [0x123, 0xF0F, 0xFFF, 0]
    yield Case(bmp(4, 1, 16, struct.pack("<4H", *pixels), 40, 3, (0xF00, 0xF0, 0xF)), 4, 1,
               [(17 * (p >> 8), 17 * (p >> 4 & 15), 17 * (p & 15), 255) for p in pixels], ["masks for Pillow", "4 bits"])


def encoded():
    """Files of other programs, and which decoders read them in their own way"""
    for _ in range(30):
        w, h, mode = random.randint(1, 40), random.randint(1, 40), random.choice(["1", "L", "P", "RGB", "RGBA"])
        frame = Image.frombytes("L" if mode == "1" else mode, (w, h), random.randbytes(w * h * {"RGB": 3, "RGBA": 4}.get(mode, 1)))
        if mode == "P":
            frame.putpalette(random.randbytes(768))
        out = io.BytesIO()
        (frame.convert("1") if mode == "1" else frame).save(out, "BMP")
        # Only ffmpeg reads alpha with BI_RGB.
        yield out.getvalue(), ["ffmpeg"] if mode == "RGBA" else []
    for _ in range(3):
        w, h = random.randint(1, 40), random.randint(1, 40)
        frame = np.frombuffer(random.randbytes(w * h * 3), np.uint8).reshape(h, w, 3)
        yield imageio.imwrite("<bytes>", frame, extension=".bmp"), []
        for layout, own in [("bgr24", []), ("rgb565le", []), ("rgb555le", []), ("rgb444le", ["Pillow", "ffmpeg"]), ("pal8", []), ("gray", []), ("bgra", ["ffmpeg"])]:
            yield subprocess.run(["ffmpeg", "-v", "error", "-f", "rawvideo", "-pix_fmt", "rgb24", "-s", f"{w}x{h}", "-i", "-", "-frames:v", "1",
                                  "-pix_fmt", layout, "-c:v", "bmp", "-f", "image2pipe", "-"], input=frame.tobytes(), check=True, capture_output=True).stdout, own


def broken():
    """Files that break a rule, or have a kind that isn't read, with its text"""
    pixels, table = bytes(12), [(0, 0, 0), (255, 0, 0)]
    for size in [16, 20, 64]:
        yield "BMP from OS/2 2.x", bmp(1, 1, 24, pixels, size)
    for compression in [4, 5]:
        yield "BMP with JPEG, PNG or RLE24 data", bmp(1, 1, 24, pixels, compression=compression)
    for size in [0, 11, 66, 128]:
        yield "the header has one of the known sizes", bmp(1, 1, 24, pixels, size)
    for planes in [0, 2]:
        yield "there is one plane", bmp(1, 1, 24, pixels, planes=planes)
    for w, h in [(0, 1), (1, 0), (-1, 1)]:
        yield "the picture has a width and a height", bmp(w, h, 24, pixels)
    yield "BMP from Windows CE with 2 bits for each pixel", bmp(1, 1, 2, pixels, table=table)
    for bits, compression in [(0, 0), (5, 0), (2, 3), (64, 0), (4, 1), (8, 2), (8, 3), (24, 3), (24, 7)]:
        yield "the compression allows this number of bits", bmp(1, 1, bits, pixels, compression=compression, masks=[1, 2, 4], table=table)
    yield "the compression allows this number of bits", bmp(1, 1, 16, pixels, 12)
    for bits, compression in [(8, 1), (4, 2)]:
        yield "compressed rows go from the bottom to the top", bmp(1, 1, bits, bytes([1, 0, 0, 1]), 40, compression, table=table, used=2, down=True)
    for masks in [(5, 8, 16), (1, 2, 0x80000004)]:
        yield "the bits of a mask follow each other", bmp(1, 1, 32, pixels, 40, 3, masks)
    yield "the bits of a mask follow each other", bmp(1, 1, 32, pixels, 124, 3, (1, 2, 4, 0x50))
    yield "red, green and blue have bits", bmp(1, 1, 32, pixels, 40, 3, (0xFF, 0xFF00, 0))
    yield "red, green and blue have bits", bmp(1, 1, 16, pixels, 40, 3, (0xFF0000, 0xFF00, 0xFF))
    yield "the pixels are behind the header", bmp(1, 1, 24, pixels, start=53)
    yield "the pixels are behind the masks", bmp(1, 1, 32, pixels, 40, 3, USUAL[32][0], start=54)
    yield "there is a color table", bmp(1, 1, 8, pixels, table=table, start=54)
    yield "nothing is missing at the end", bmp(2, 2, 24, bytes(13))
    yield "nothing is missing at the end", bmp(4, 1, 8, bytes([0, 4, 1, 1, 1]), 40, 1, table=table, used=2)
    # These sizes mustn't take any memory.
    yield "nothing is missing at the end", bmp(2 ** 31 - 1, 2 ** 31 - 1, 1, pixels, table=table)
    for codes in [[1, 0], [2, 0, 0, 0, 1, 0]]:
        yield "the last row is complete", bmp(2, 2, 8, bytes(codes), 40, 1, table=table, used=2)
    yield "a delta stays inside of its row", bmp(2, 2, 8, bytes([0, 2, 3, 0, 0, 1]), 40, 1, table=table, used=2)


def changed(data):
    """A random change"""
    at, n = random.randrange(len(data)), random.choice([1, 1, 2, 9])
    kind = random.randrange(5)
    if kind == 0:
        return data[:at] + bytes([data[at] ^ 1 << random.randrange(8)]) + data[at + 1:]
    if kind == 1:
        return data[:at] + random.randbytes(n) + data[at + n:]
    if kind == 2:
        return data[:at] + random.randbytes(n) + data[at:]
    return data[:at] + data[at + n:] if kind == 3 else data[:at]


# ---- Read files ----


def defined(files):
    """What the definition says: a case, or the reason why there is none"""
    cases = []
    for data, movie in zip(files, common.read(files)):
        if "steps" not in movie:
            cases.append(" ".join(movie.values()))
            continue
        check(movie["sound"] and not movie["cover"], "the description of a file isn't complete", data)
        [step] = movie["steps"]
        check((step["place"], step["front"], step["after"], movie["plays"]) == ([0, 0, movie["w"], movie["h"]], False, "keep", 1),
              "a file isn't a still picture", data)
        cases.append(Case(data, movie["w"], movie["h"], sum(common.pixels(step), [])))
    return cases


def pillow(data):
    """The pixels of a BMP or WebP file, or None for an error"""
    try:
        with Image.open(io.BytesIO(data)) as im:
            return np.asarray(im.convert("RGBA"))
    except (OSError, SyntaxError, ValueError, EOFError, IndexError, struct.error, Image.DecompressionBombError, Image.DecompressionBombWarning):
        return None


def ffmpeg(files, strict=False):
    """The pixels of each file, or None for an error. It takes long to start, so it reads many files at once. If
    that fails, it reads each half on its own. With `strict`, every message is an error."""
    with tempfile.TemporaryDirectory() as folder:
        inputs, outputs = [], []
        for i, data in enumerate(files):
            Path(folder, f"{i}.bmp").write_bytes(data)
            inputs += ["-f", "bmp_pipe", "-i", f"{folder}/{i}.bmp"]
            outputs += ["-map", f"{i}:v", "-frames:v", "1", "-f", "rawvideo", "-pix_fmt", "rgba", f"{folder}/{i}"]
        run = subprocess.run(["ffmpeg", "-v", "error", "-threads", "1", *inputs, *outputs], capture_output=True, stdin=subprocess.DEVNULL)
        if not run.returncode and not (strict and run.stderr):
            sizes = [struct.unpack_from("<HH" if data[14] == 12 else "<ii", data, 18) for data in files]
            return [np.fromfile(f"{folder}/{i}", np.uint8).reshape(-1, w, 4) for i, (w, h) in enumerate(sizes)]
    half = len(files) // 2
    return ffmpeg(files[:half], strict) + ffmpeg(files[half:], strict) if half else [None]


def in_groups(read, files, size):
    with ThreadPoolExecutor(4) as pool:
        return sum(pool.map(read, [files[i:i + size] for i in range(0, len(files), size)]), [])


def ours(files):
    """What our package makes of each file, or None for an error"""
    return [None if "error" in result else pillow(result["data"]) for result in common.convert(files, format="webp", quality=100)]


# ---- Comparisons ----

failures = []


def check(holds, what, data=b""):
    if not holds:
        failures.append(what)
        if len(failures) < 9:
            print("WRONG:", what, data.hex() if len(data) < 400 else f"{len(data)} bytes")


def distances(found, case):
    """The largest differences of alpha, and of colors before they're multiplied with alpha: first where the exact value is a
    whole number, and then where it isn't. None is something else."""
    if found is None or found.shape != (case.h, case.w, 4):
        return None
    exact, found = np.array(case.pixels, float).reshape(found.shape), found.astype(float)
    alpha = exact[..., 3:]
    exact = np.concatenate([exact[..., :3] * 255 / np.where(alpha > 0, alpha, 1), alpha], axis=-1)
    far, whole = abs(found - exact), abs(exact - exact.round()) < 1e-6
    # Nobody sees the color of a transparent pixel.
    far[..., :3] *= found[..., 3:] > 0
    return (far * whole).max(), (far * ~whole).max()


def right(found, case, most=1 - 1e-6):
    """Are all numbers exact, or one of the two nearest ones if there are bits for more levels? Our package has to choose the
    nearest one, which is at most 1 / 2 away."""
    far = distances(found, case)
    return far is not None and far[0] < 1e-6 and far[1] < most


NEAREST = 0.5 + 1e-6


def compare(name, known, cases, read, most=1 - 1e-6):
    """Does a program show the same as the definition, if none of its habits matter? And does each of them matter?"""
    usual, largest = [case for case in cases if not case.odd & known.keys()], 0
    for case, found in zip(usual, read([case.data for case in usual])):
        far = distances(found, case)
        check(right(found, case, most), f"{name} shows something else ({sorted(case.odd)}): {far}", case.data)
        largest = max(largest, far[1] if far else 0)
    print(f"{name} shows {len(usual)} files in the same way. The largest difference to a color between two levels is {largest:.3f}.")
    for habit, what in known.items():
        few = [case for case in reversed(cases) if case.odd & known.keys() == {habit}][:4]
        differ = sum(not right(found, case) for case, found in zip(few, read([case.data for case in few])))
        check(differ, f"{name} has no habit any more: {what}")
        print(f"  {differ} of {len(few)} differ, because {what}")


def compare_written():
    """Does the definition say what the writer says?"""
    written = [random.choice([indexed, direct])() for _ in range(900)] + list(chosen_cases())
    cases = []
    for case, found in zip(written, defined([case.data for case in written])):
        if isinstance(found, str):
            check(False, f"the definition says: {found}", case.data)
            continue
        check((found.w, found.h, found.pixels) == (case.w, case.h, case.pixels), "the definition gives other pixels", case.data)
        found.odd = case.odd
        cases.append(found)
    print(f"the definition reads {len(cases)} files as they were written")
    compare("Pillow", PILLOW, cases, lambda files: [pillow(data) for data in files])
    compare("ffmpeg", FFMPEG, cases, lambda files: in_groups(ffmpeg, files, 16))
    compare("our package", {}, cases, ours, NEAREST)


def compare_encoded():
    files, own = zip(*encoded())
    cases = defined(files)
    found = {"Pillow": [pillow(data) for data in files], "ffmpeg": in_groups(ffmpeg, files, 16), "our package": ours(files)}
    for i, (data, case) in enumerate(zip(files, cases)):
        check(isinstance(case, Case), f"the definition says about a file of another program: {case}", data)
        for name, results in found.items():
            holds = isinstance(case, Case) and right(results[i], case, *[NEAREST] * (name == "our package"))
            check(holds or name in own[i], f"{name} shows something else in a file of another program", data)
    print(f"{len(files)} files of other programs show the same")


def show_readers(kinds, files, slow=False):
    """How many files of each kind are there, and how many of them do programs read? With ffmpeg, every message is an error."""
    read = {"Pillow": [pillow(data) for data in files], "our package": ours(files)}
    if slow:
        read["ffmpeg"] = in_groups(lambda group: ffmpeg(group, True), files, 1)
    for kind, n in Counter(kinds).most_common():
        counts = (f"{name} {sum(r is not None for r, k in zip(found, kinds) if k == kind)}" for name, found in read.items())
        print(f"  {n:4} {kind}: {', '.join(counts)}")


def compare_broken():
    """Does the definition find each broken rule?"""
    rules, files = zip(*broken())
    for rule, data, found in zip(rules, files, defined(files)):
        check(found == rule, f"the definition says {found!r}, but the file breaks {rule!r}", data)
    print(f"{len(files)} files break a single rule. How many of them do programs read?")
    show_readers(rules, files, slow=True)

    # Each part of a file ends too early, if there is more missing than 3 bytes which fill up the last row.
    whole = bmp(5, 3, 8, rows(5, 3, 8, list(range(15))), table=[(i, i, i) for i in range(256)])
    for size, found in enumerate(defined([whole[:size] for size in range(2, len(whole))]), 2):
        damaged = found == "nothing is missing at the end"
        check(damaged == (size < len(whole) - 3), f"the definition says {found} about the first {size} bytes", whole)


def compare_refused():
    """Does our package give the right reason for a file that it can't read?"""
    rules, files = zip(*broken())
    unsupported = [data for data, movie in zip(files, common.read(files)) if "unsupported" in movie]
    for data, result in zip(unsupported, common.convert(unsupported)):
        check(result.get("error") in common.REASONS, f"our package says {result.get('error')} about an unsupported kind", data)
    # The definition has no limit for sizes. A compressed picture can be huge, because pixels without a code are black.
    for w, h in [(2049, 2048), (8193, 1), (2 ** 31 - 1, 2 ** 31 - 1)]:
        [result] = common.convert([bmp(w, h, 8, bytes([0, 1]), 40, 1, table=[BLACK[:3]] * 2, used=2)])
        check(result.get("error") == "LIMIT_EXCEEDED", f"our package says {result.get('error')} about {w} x {h} pixels")
    print(f"our package refuses {len(unsupported)} files of unsupported kinds, and pictures that are too large")


def compare_changed():
    """After random changes, a file is damaged, or our package still shows the right picture."""
    files = [changed(random.choice([indexed, direct])().data) for _ in range(1500)]
    # This leaves out large pictures, because each of their pixels would take long here.
    files = [data for data in files if len(data) < 26 or
             (data[14] == 12 and data[19] == data[21] == 0) or (not any(data[19:22]) and data[23:26] in (bytes(3), b"\xff" * 3))]
    cases = defined(files)
    valid = [case for case in cases if isinstance(case, Case)]
    results = ours([case.data for case in valid])
    same = [right(found, case, NEAREST) for case, found in zip(valid, results)]
    for case, found, holds in zip(valid, results, same):
        check(holds, f"our package shows something else after a change: {distances(found, case)}", case.data)
    print(f"{len(files)} files have random changes. {len(valid)} of them are valid, and our package shows {sum(same)} of these in "
          "the same way. How many do programs read?")
    show_readers([case if isinstance(case, str) else "valid" for case in cases], files)


def main():
    random.seed(89)
    compare_written()
    compare_encoded()
    compare_broken()
    compare_refused()
    compare_changed()


if __name__ == "__main__":
    main()
    print("failures:", len(failures), Counter(what[:70] for what in failures).most_common(20))
    raise SystemExit(bool(failures))
