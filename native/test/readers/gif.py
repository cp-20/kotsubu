"""Compare native/proofs/Spec/Gif.lean with other programs that read GIF files.

Files come from a writer here, which also says what they show, and from the
encoders of Pillow, imageio and ffmpeg. Pillow, ffmpeg and our package have to
show the same as the definition. Other files break a single rule, or have random
changes.
"""
import io
import random
import re
import struct
import subprocess
import tempfile
import warnings
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import imageio.v3 as imageio
import numpy as np
from PIL import Image

import common

# Broken files can have huge screens.
warnings.simplefilter("error", Image.DecompressionBombWarning)

# What programs do in their own way. Their results only count for files without
# it. Each habit has to matter for some file, or it doesn't belong here.
PILLOW = {
    "solid": "nothing gets transparent if the first image has no transparent color",
    "background": "disposal 2 leaves the background color if the image has no transparent color",
    "sticky": "a disposal method goes on for later images with method 0",
    "method 5": "undefined disposal methods mean the same as 3",
    "no table": "without a color table, indices are levels of gray",
    "text": "a control extension for a text counts for the next image",
    "size 1": "codes that start with 2 bits get longer one code later than in giflib",
    "empty": "an image without pixels is an error",
}
FFMPEG = {
    "start": "the screen starts with the background color if the first image has no transparent color",
    "background": "disposal 2 leaves the background color if the image has no transparent color",
    "method 4": "disposal method 4 means nothing",
    "joined": "an image without an extension belongs to the same frame as the one before",
    "no blocks": "an extension without any sub-block hides what follows",
    "no table": "a color table has to be there",
    "text": "a control extension for a text counts for the next image",
    "empty": "an image without pixels covers the whole screen",
}
OURS = {
    "background": "disposal 2 leaves the background color if the image has no transparent color",
    "text": "a control extension for a text counts for the next image",
    "empty": "images without pixels are refused, except for one kind",
}

# ---- Write files ----


class Strings:
    """The strings with an LZW code after a clear code (appendix F)"""

    def __init__(self, bits):
        self.codes = {(i,): i for i in range(1 << bits)}
        self.free, self.width, self.last = (1 << bits) + 2, bits + 1, None

    def longest(self, indices):
        """The longest string that these indices start with"""
        n = 1
        while n < len(indices) and indices[:n + 1] in self.codes:
            n += 1
        # The last string and its first index have a code as soon as it's used.
        if self.last and self.free < 4096 and indices[:len(self.last) + 1] == self.last + self.last[:1]:
            n = max(n, len(self.last) + 1)
        return indices[:n]

    def write(self, string):
        """The code of a string and its width. A longer string gets a code, too."""
        code, width = self.codes.get(string, self.free), self.width
        if self.last and self.free < 4096:
            self.codes.setdefault(self.last + string[:1], self.free)
            self.free += 1
        self.last = string
        self.width = min(12, max(width, self.free.bit_length()))
        return code, width


def lzw(indices, bits, start=True, end=True, clear=0, cut=0, keep=False):
    """Pack indices, with clear codes and short strings as often as `clear` and
    `cut` say. A full table is cleared, or kept."""
    indices, strings, special = tuple(indices), Strings(bits), 1 << bits
    codes, at = [(special, bits + 1)] if start else [], 0
    while at < len(indices):
        if strings.last and (some(clear) or (strings.free == 4096 and not keep)):
            codes.append((special, strings.width))
            strings = Strings(bits)
        string = strings.longest(indices[at:at + 4096])
        if some(cut):
            string = string[:random.randint(1, len(string))]
        codes.append(strings.write(string))
        at += len(string)
    if end:
        codes.append((special + 1, strings.width))
    return pack(codes)


def random_codes(bits, count):
    """Codes that no encoder would choose, for example a second one for the same string, and their indices"""
    clear, first = 1 << bits, [(i,) for i in range(1 << bits)] + [(), ()]
    strings, last, codes, indices = first[:], (), [], []
    for _ in range(count):
        most = min(4095, len(strings)) if last else clear + 1
        if last and some(0.5 / count):
            codes.append((clear, most.bit_length()))
            strings, last = first[:], ()
            continue
        code = random.choice([random.randrange(clear), random.randint(clear + 2, most), most] if last else range(clear))
        codes.append((code, most.bit_length()))
        string = strings[code] if code < len(strings) else last + last[:1]
        if last and len(strings) < 4096:
            strings.append(last + string[:1])
        indices += string
        last = string
    return pack(codes), indices


def pack(codes):
    """Codes with their widths, as bytes"""
    data = size = 0
    for code, width in codes:
        data |= code << size
        size += width
    return data.to_bytes((size + 7) // 8, "little")


def sub_blocks(data, most=255):
    parts = []
    while data:
        n = random.randint(1, most) if most < 255 else 255
        parts.append(bytes([len(data[:n])]) + data[:n])
        data = data[n:]
    return b"".join(parts) + b"\0"


def color_table(table):
    """The packed fields for a table with 2 to 256 colors, and its bytes"""
    if not table:
        return 0, b""
    return 0x80 | (len(table) - 1).bit_length() - 1, b"".join(map(bytes, table))


def image(x, y, w, h, data, bits=2, table=None, interlaced=False, most=255):
    packed, colors = color_table(table)
    return struct.pack("<BHHHHB", 0x2C, x, y, w, h, packed | interlaced << 6) + colors + bytes([bits]) + sub_blocks(data, most)


def extension(label, *blocks):
    return bytes([0x21, label]) + b"".join(bytes([len(b)]) + b for b in blocks) + b"\0"


def control(method=0, transparent=None, delay=0, flags=0):
    return extension(0xF9, struct.pack("<BHB", flags | method << 2 | (transparent is not None), delay, transparent or 0))


def loops(count, name=b"NETSCAPE2.0"):
    return extension(0xFF, name, struct.pack("<BH", 1, count))


def gif(w, h, *blocks, table=None, version=b"GIF89a", flags=0, background=0, aspect=0, end=b";"):
    packed, colors = color_table(table)
    return version + struct.pack("<HHBBB", w, h, packed | flags, background, aspect) + colors + b"".join(blocks) + end


# ---- Random files ----

ROWS = [(8, 0), (8, 4), (4, 2), (2, 1)]
TEXT = extension(1, struct.pack("<HHHHBBBB", 0, 0, 8, 8, 8, 8, 1, 0), b"Text")
OTHERS = [extension(0xFE, b"A comment", b"; and more"), extension(0xFF, b"XMP DataXMP", b"abc"), extension(0xFE),
          extension(0x99, b"?"), extension(0xFF, b"NETSCAPE2.0", b"\2\0\1\0\0"), extension(0xFF, b"NETSCAPE2.1", b"\1\5\0")]


def some(chance):
    return random.random() < chance


class Case:
    """A file, what it has to show, and which habits of other programs may matter"""

    def __init__(self, data, w, h, steps, plays=1, odd=()):
        self.data, self.w, self.h, self.steps, self.plays, self.odd = data, w, h, steps, plays, set(odd)


def random_table():
    return [tuple(random.randbytes(3)) for _ in range(1 << random.choice([1, 1, 2, 2, 3, 4, 5, 6, 7, 8]))]


def random_indices(w, h, known):
    """Noise, runs, stripes, or a single color"""
    kind, few = random.randrange(4), random.sample(known, min(len(known), random.randint(1, 5)))
    if kind == 0:
        return random.choices(known, k=w * h)
    if kind == 1:
        result = []
        while len(result) < w * h:
            result += [random.choice(few)] * random.randint(1, 40)
        return result[:w * h]
    if kind == 2:
        a, b = random.randint(1, 4), random.randint(1, 4)
        return [few[(x // a + y // b) % len(few)] for y in range(h) for x in range(w)]
    return [few[0]] * (w * h)


def in_file(indices, w, h, interlaced):
    """The rows in the order of the data"""
    order = [row for step, first in ROWS for row in range(first, h, step)] if interlaced else range(h)
    return [i for row in order for i in indices[row * w:(row + 1) * w]]


def random_frame(w, h, table, first, odd):
    """The blocks of an image, and the step that they stand for"""
    whole = some(0.9 if first else 0.3)
    x, y = (0, 0) if whole else (random.randrange(w), random.randrange(h))
    fw, fh = (w, h) if whole else (random.randint(1, w - x), random.randint(1, h - y))
    if some(0.03):
        odd.add("empty")
        fw, fh = random.choice([(0, 0), (0, fh), (fw, 0)])
    local = random_table() if some(0.3) or (not table and some(0.8)) else None
    colors = [(*color, 255) for color in local or table or [(0, 0, 0), (255, 255, 255)]]
    if not local and not table:
        odd.add("no table")
    bits = need = max(2, (len(colors) - 1).bit_length())
    if some(0.3):
        bits = random.randint(need, 8)
    elif len(colors) == 2 and some(0.2):
        odd.add("size 1")
        bits = 1

    # The extensions
    method = random.choice([0, 0, 0, 1, 1, 1, 2, 2, 3, 3, 3, random.randint(4, 7)])
    delay, transparent = random.choice([0, 1, 2, 7, 10, 300, 65535]), random.randrange(1 << bits) if some(0.6) else None
    blocks = random.choices(OTHERS, k=random.choice([0, 0, 0, 0, 1, 2]))
    if some(0.05):
        blocks.append(TEXT)
        if some(0.8):
            odd.add("text")
            blocks.insert(-1, control(random.randrange(8), random.randrange(4), 5))
    if some(0.85):
        blocks.append(control(method, transparent, delay, random.choice([0, 0, 0, 2, 0xE0])))
    else:
        method, delay, transparent = 0, 10, None
        odd |= set() if first else {"joined"}
    if some(0.1):
        blocks.append(random.choice(OTHERS))
    if method > 3:
        odd.add("method 4" if method == 4 else "method 5")
    if method == 2 and transparent is None:
        odd.add("background")
    if first and transparent is None and ((fw, fh) != (w, h) or method > 2):
        odd.add("start")

    # The pixels
    indices = random_indices(fw, fh, [*range(len(colors))] + [transparent] * (transparent is not None))
    data = in_file(indices, fw, fh, interlaced := some(0.3))
    if some(0.03):
        data += random.choices(data or [0], k=random.randint(1, 9))
    end = some(0.95)
    data = lzw(data, bits, some(0.8), end, random.choice([0, 0, 0.02]), random.choice([0, 0, 0.3]), some(0.5))
    if end and some(0.05):
        data += random.randbytes(random.choice([1, 9, 300]))
    blocks.append(image(x, y, fw, fh, data, bits, local, interlaced, random.choice([255, 255, 254, 9])))

    pixels = np.array([(0, 0, 0, 0) if i == transparent else colors[i] for i in indices], np.uint8).reshape(fh, fw, 4)
    after = ["keep", "keep", "clear", "restore", "restore", "keep", "keep", "keep"][method]
    if not indices:
        # A transparent pixel stands for an image without any.
        x, y, fw, fh, after, pixels = 0, 0, 1, 1, "keep", np.zeros((1, 1, 4), np.uint8)
    return blocks, method, transparent, {"place": [x, y, fw, fh], "after": after, "time": 10 * delay, "pixels": pixels}


def random_case():
    most = random.choice([9, 9, 30])
    w, h, table = random.randint(1, most), random.randint(1, most), random_table() if some(0.8) else None
    blocks, steps, odd, last, solid, plays = [], [], set(), 0, False, 1
    for number in range(random.choice([1, 1, 2, 3, 4])):
        if some(0.1):
            count = random.choice([0, 1, 2, 65535])
            plays = count + 1 if count else None
            blocks.append(loops(count, random.choice([b"NETSCAPE2.0", b"ANIMEXTS1.0"])))
        more, method, transparent, step = random_frame(w, h, table, number == 0, odd)
        blocks += more
        steps.append(step)
        if last and not method:
            odd.add("sticky")
        last = method or last
        solid = solid or (number == 0 and transparent is None)
    if solid and any((screen[..., 3] == 0).any() for screen in screens(w, h, steps)):
        odd.add("solid")
    if some(0.1):
        blocks.append(random.choice([*OTHERS, control(1, 2, 3)]))
    if OTHERS[2] in blocks:
        odd.add("no blocks")
    data = gif(w, h, *blocks, table=table, version=random.choice([b"GIF87a", b"GIF89a"]), flags=random.randrange(16) << 3,
               background=random.randrange(len(table)) if table else 0, aspect=random.choice([0, 0, 49, 99]),
               end=random.choice([b";", b";", b";,garbage"]))
    return Case(data, w, h, steps, plays, odd)


def chosen_cases():
    """Files for features that need a certain size, or that are rare"""
    colors = [(i, 255 - i, i // 2) for i in range(256)]

    def step(indices, w=2, h=1, transparent=None, after="keep", time=100):
        pixels = np.array([(0, 0, 0, 0) if i == transparent else (*colors[i], 255) for i in indices], np.uint8).reshape(h, w, 4)
        return {"place": [0, 0, w, h], "after": after, "time": time, "pixels": pixels}

    def single(w, h, indices, bits=8, odd=(), interlaced=False, data=None, **options):
        data = data or lzw(in_file(indices, w, h, interlaced), bits, **options)
        return Case(gif(w, h, image(0, 0, w, h, data, bits, None, interlaced), table=colors), w, h, [step(indices, w, h)], 1, odd)

    # Noise fills the table. It's cleared, or stays as it is.
    for keep in [False, True, True]:
        yield single(72, 64, random.choices(range(256), k=72 * 64), keep=keep)
        yield single(80, 64, [random.choice([x & 7, 9, 10]) for x in range(80 * 64)], bits=4, keep=keep, cut=0.9)
    for bits in range(1, 9):
        for count in [9, 99, 999] + [6000] * (bits in (2, 8)):
            data, indices = random_codes(bits, count)
            w = min(99, len(indices))
            h = len(indices) // w
            yield single(w, h, indices[:w * h], bits, ["size 1"] if bits == 1 else [], data=data)
    # The longest strings
    yield single(100, 64, [5] * 6400)
    for h in range(1, 20):
        yield single(3, h, random.choices(range(256), k=3 * h), interlaced=True)
    # The last code ends exactly with the last byte, and nothing follows it.
    yield single(2, 1, [1, 2], 3, start=False, end=False)
    # Codes start with 2 bits, and get more after the first one.
    for n in range(1, 12):
        yield single(n, 1, random.choices([0, 1], k=n), 1, ["size 1"])

    # Files with 2 × 1 pixels, one for each habit. Where there are three images, the first pixel shows it after the last one.
    pixels = lambda *indices: image(0, 0, 2, 1, lzw(indices, 2))
    last, shown = control(1, 0) + pixels(0, 3), step([0, 3], transparent=0, time=0)
    black_white = {**step([0, 1]), "pixels": np.array([[(0, 0, 0, 255), (255, 255, 255, 255)]], np.uint8)}
    yield Case(gif(2, 1, pixels(0, 1)), 2, 1, [black_white], 1, ["no table"])
    for blocks, steps, *habits in [
            (image(0, 0, 1, 1, lzw([1], 2)), [step([1], 1)], "start", "solid"),
            (extension(0xFE) + pixels(1, 2), [step([1, 2])], "no blocks"),
            (pixels(1, 2) + pixels(3, 3), [step([1, 2]), step([3, 3])], "joined"),
            (pixels(1, 2) + control(4) + pixels(3, 3) + last, [step([1, 2]), step([3, 3], after="restore", time=0), shown], "method 4"),
            (control(1, 0) + pixels(0, 2) + control(5) + pixels(3, 3) + last,
             [step([0, 2], transparent=0, time=0), step([3, 3], time=0), shown], "method 5"),
            (control(2, 0) + pixels(0, 2) + control(0, 0) + pixels(3, 0) + last,
             [step([0, 2], transparent=0, after="clear", time=0), step([3, 0], transparent=0, time=0), shown], "sticky"),
            (control(1, 0) + pixels(0, 2) + control(2) + pixels(3, 3) + last,
             [step([0, 2], transparent=0, time=0), step([3, 3], after="clear", time=0), shown], "background"),
            (pixels(1, 2) + control(2, 0) + image(0, 0, 0, 0, lzw([], 2)) + last,
             [step([1, 2]), step([0], 1, 1, transparent=0, time=0), shown], "empty"),
            (pixels(1, 2) + control(1, 3) + TEXT + pixels(2, 3), [step([1, 2]), step([2, 3])], "text")]:
        yield Case(gif(2, 1, blocks, table=colors), 2, 1, steps, 1, habits)


def encoded():
    """Files of other programs. Only decoders say what they show."""
    for number in range(40):
        w, h, count = random.randint(1, 40), random.randint(1, 40), random.choice([1, 1, 3])
        colors = random.choice([2, 3, 16, 200, 256])
        table, frames = random.randbytes(3 * colors), []
        for _ in range(count):
            frame = Image.new("P", (w, h))
            frame.putpalette(table)
            frame.putdata(random_indices(w, h, list(range(colors))))
            frames.append(frame)
        out, options = io.BytesIO(), {"transparency": random.randrange(colors)} if number % 3 == 0 else {}
        frames[0].save(out, "GIF", save_all=True, append_images=frames[1:], interlace=number % 2, disposal=random.choice([0, 1]),
                       duration=random.choice([20, 100, 250]), loop=random.choice([0, 3]), **options)
        yield out.getvalue()
    for _ in range(10):
        frames = np.frombuffer(random.randbytes(3 * 24 * 24 * 3), np.uint8).reshape(3, 24, 24, 3)
        yield imageio.imwrite("<bytes>", frames // 64 * 64, extension=".gif", loop=0, duration=70)
        raw = np.repeat(np.repeat(frames[:, :8, :8], 5, 1), 5, 2).tobytes()
        yield subprocess.run(["ffmpeg", "-v", "error", "-f", "rawvideo", "-pix_fmt", "rgb24", "-s", "40x40", "-r", "10", "-i", "-",
                              "-f", "gif", "-"], input=raw, check=True, capture_output=True).stdout


def broken():
    """Files that break a rule, with the text of this rule"""
    table, colors = [(9, 9, 9), (255, 0, 0)], [(0, 0, i) for i in range(4)]
    good = lzw([0, 1], 2)
    one = lambda data=good, x=0, w=2, bits=2: image(x, 0, w, 1, data, bits)
    simple = lambda *blocks, **options: gif(2, 1, *blocks, table=table, **options)

    yield "the version is 87a or 89a", simple(one(), version=b"GIF88a")
    for w, h in [(0, 0), (0, 1), (2, 0)]:
        yield "the logical screen has a width and a height", gif(w, h, image(0, 0, w, h, b"" if w * h == 0 else good), table=table)
    yield "each block is an image, an extension or the trailer", simple(one(), b"\0")
    yield "each block is an image, an extension or the trailer", simple(b"\0\0", one())
    yield "a graphic control extension has one sub-block", simple(extension(0xF9), one())
    yield "a graphic control extension has one sub-block", simple(extension(0xF9, bytes(4), bytes(4)), one())
    for size in [1, 3, 5]:
        yield "a graphic control extension has four bytes", simple(extension(0xF9, bytes(size)), one())
    yield "a graphic has at most one graphic control extension", simple(control(1), control(2), one())
    yield "each image fits on the logical screen", simple(one(x=1))
    yield "each image fits on the logical screen", simple(one(), one(lzw([0] * 3, 2), w=3))
    for bits in [0, 9, 12]:
        yield "the LZW code size is from 1 to 8", simple(one(pack([(1 << bits, bits + 1), (0, bits + 1), (0, bits + 1)]), bits=bits))
    yield "each LZW code is in the table", simple(one(pack([(4, 3), (6, 3)])))
    yield "each LZW code is in the table", simple(one(pack([(4, 3), (1, 3), (7, 3)])))
    yield "each index has a color", simple(one(lzw([0, 2], 2)))
    yield "each index has a color", gif(2, 1, image(0, 0, 2, 1, lzw([0, 4], 3), 3, colors))
    yield "there is an index for each pixel", simple(one(lzw([0], 2)))
    yield "there is an index for each pixel", simple(one(lzw([0], 2, end=False)))
    yield "there is an index for each pixel", simple(one(b""))
    yield "there is an index for each pixel", gif(65535, 65535, image(0, 0, 65535, 65535, good), table=table)
    yield "there is an image", simple()
    yield "there is an image", simple(control(), TEXT)
    yield "nothing is missing at the end", simple(one(), end=b"")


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


def screens(w, h, steps):
    """What the screen shows after each step"""
    screen, result = np.zeros((h, w, 4), np.uint8), []
    for step in steps:
        x, y, fw, fh = step["place"]
        before, place = screen.copy(), screen[y:y + fh, x:x + fw]
        visible = step["pixels"][..., 3] > 0
        place[visible] = step["pixels"][visible]
        result.append(screen.copy())
        if step["after"] == "clear":
            place[:] = 0
        elif step["after"] == "restore":
            screen = before
    return result


def defined(files):
    """What the definition says: a case, or the reason why there is none"""
    cases = []
    for data, movie in zip(files, common.read(files)):
        if "steps" not in movie:
            cases.append(" ".join(movie.values()))
            continue
        check(movie["sound"] and not movie["cover"], "the description of a file isn't complete", data)
        for step in movie["steps"]:
            p = step["pixels"]
            check(step.pop("front") and not p["rounded"], "a step isn't in front, or has to be rounded", data)
            step["pixels"] = np.array(p["pixels"], np.uint8).reshape(p["h"], p["w"], 4)
        cases.append(Case(data, movie["w"], movie["h"], movie["steps"], movie["plays"]))
    return cases


def plain(pixels):
    """Pixels without the colors that nobody sees"""
    pixels = np.array(pixels, np.uint8)
    pixels[pixels[..., 3] == 0] = 0
    return pixels


def pillow(data):
    """All screens and times of a GIF or WebP file, and its number for loops. None is an error."""
    try:
        with Image.open(io.BytesIO(data)) as im:
            found, times = [], []
            for i in range(im.n_frames):
                im.seek(i)
                found.append(plain(im.convert("RGBA")))
                times.append(im.info.get("duration", 100))
            return found, times, im.info.get("loop")
    except (OSError, SyntaxError, ValueError, EOFError, IndexError, struct.error, Image.DecompressionBombError, Image.DecompressionBombWarning):
        return None


def ffmpeg(files, strict=False):
    """All screens of each file, or None for an error. It takes long to start, so it reads many files at once. If
    that fails, it reads each half on its own. With `strict`, every message is an error."""
    with tempfile.TemporaryDirectory() as folder:
        inputs, outputs = [], []
        for i, data in enumerate(files):
            Path(folder, f"{i}.gif").write_bytes(data)
            inputs += ["-f", "gif", "-i", f"{folder}/{i}.gif"]
            outputs += ["-map", f"{i}:v", "-f", "rawvideo", "-pix_fmt", "rgba", "-fps_mode", "passthrough", f"{folder}/{i}"]
        run = subprocess.run(["ffmpeg", "-v", "error", "-threads", "1", *inputs, *outputs], capture_output=True, stdin=subprocess.DEVNULL)
        if not run.returncode and not (strict and run.stderr):
            sizes = [struct.unpack_from("<HH", data, 6) for data in files]
            return [list(plain(np.fromfile(f"{folder}/{i}", np.uint8).reshape(-1, h, w, 4))) for i, (w, h) in enumerate(sizes)]
    half = len(files) // 2
    return ffmpeg(files[:half], strict) + ffmpeg(files[half:], strict) if half else [None]


def in_groups(read, files, size):
    with ThreadPoolExecutor(4) as pool:
        return sum(pool.map(read, [files[i:i + size] for i in range(0, len(files), size)]), [])


def ours(files):
    """What our package makes of each file, and its number of frames. None is an error."""
    found = []
    for result in common.convert(files, format="webp", quality=100):
        data = bytearray(result.get("data", b""))
        if data[12:16] == b"VP8X":
            # The flag for alpha. Without it, Pillow makes everything opaque, even places where no frame is.
            data[20] |= 0x10
        read = pillow(data) if data else None
        found.append(read and (*read, result["frames"]))
    return found


# ---- Comparisons ----

failures = []


def check(holds, what, data=b""):
    if not holds:
        failures.append(what)
        if len(failures) < 9:
            print("WRONG:", what, data.hex() if len(data) < 400 else f"{len(data)} bytes")


def alike(found, wanted):
    return len(found) == len(wanted) and all(np.array_equal(a, b) for a, b in zip(found, wanted))


def shown(case):
    return screens(case.w, case.h, case.steps)


def by_pillow(cases):
    """Does Pillow show the same as the definition?"""
    return [(found := pillow(case.data)) is not None and alike(found[0], shown(case)) for case in cases]


def by_ffmpeg(cases):
    found = in_groups(ffmpeg, [case.data for case in cases], 16)
    return [screens is not None and alike(screens, shown(case)) for case, screens in zip(cases, found)]


def by_ours(cases):
    """The results also have to play as often, and at the same times. Each step is a frame."""
    result = []
    for case, found in zip(cases, ours([case.data for case in cases])):
        screens, times, loop, frames = found or ([], [], 0, 0)
        moving = len(case.steps) > 1
        result.append(alike(screens, shown(case)) and frames == len(case.steps) and (not moving or (
            times == [step["time"] for step in case.steps] and loop == min(case.plays or 0, 65535))))
    return result


def compare(name, known, cases, read):
    """Does a program show the same as the definition, if none of its habits matter? And does each of them matter?"""
    usual = [case for case in cases if not case.odd & known.keys()]
    for case, right in zip(usual, read(usual)):
        check(right, f"{name} shows something else ({sorted(case.odd)})", case.data)
    print(f"{name} shows {len(usual)} files in the same way")
    for habit, what in known.items():
        few = [case for case in reversed(cases) if case.odd & known.keys() == {habit}][:8]
        differ = read(few).count(False)
        check(differ, f"{name} has no habit any more: {what}")
        print(f"  {differ} of {len(few)} differ, because {what}")


def compare_written():
    """Does the definition say what the writer says?"""
    written, cases = [random_case() for _ in range(500)] + list(chosen_cases()), []
    for case, found in zip(written, defined([case.data for case in written])):
        if isinstance(found, str):
            check(False, f"the definition says: {found}", case.data)
            continue
        check((found.w, found.h, found.plays, len(found.steps)) == (case.w, case.h, case.plays, len(case.steps)), "size, plays or steps differ", case.data)
        for want, step in zip(case.steps, found.steps):
            for key in ["place", "after", "time"]:
                check(step[key] == want[key], f"{key} of a step is {step[key]}, not {want[key]}", case.data)
            check(np.array_equal(step["pixels"], want["pixels"]), "a step has other pixels", case.data)
        found.odd = case.odd
        cases.append(found)
        read = pillow(case.data) if not case.odd & PILLOW.keys() else None
        check(not read or read[1] == [step["time"] for step in case.steps], "Pillow has other times", case.data)
    print(f"the definition reads {len(cases)} files as they were written")
    compare("Pillow", PILLOW, cases, by_pillow)
    compare("ffmpeg", FFMPEG, cases, by_ffmpeg)
    compare("our package", OURS, cases, by_ours)


def compare_encoded():
    files = list(encoded())
    cases = defined(files)
    for data, case in zip(files, cases):
        check(isinstance(case, Case), f"the definition says about a file of another program: {case}", data)
    cases = [case for case in cases if isinstance(case, Case)]
    for name, read in [("Pillow", by_pillow), ("ffmpeg", by_ffmpeg), ("our package", by_ours)]:
        for case, right in zip(cases, read(cases)):
            check(right, f"{name} shows something else in a file of another program", case.data)
    print(f"{len(cases)} files of other programs show the same")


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

    # Each part of a file ends too early.
    whole = next(case.data for case in iter(random_case, None) if len(case.steps) > 2 and case.data.endswith(b";"))
    for size, found in enumerate(defined([whole[:size] for size in range(6, len(whole))]), 6):
        check(found == "nothing is missing at the end", f"the definition says {found!r} about the first {size} bytes", whole)


def excused(case):
    """May our package show something else in a valid file, because of its habits?"""
    empty = any(step["place"] == [0, 0, 1, 1] and not step["pixels"].any() for step in case.steps)
    solid = any(step["after"] == "clear" and step["pixels"][..., 3].all() for step in case.steps)
    return empty or solid or re.search(rb"\x21[\x00-\x7f]", case.data)


def compare_changed():
    """After random changes, a file is damaged, or our package still shows the right picture."""
    files = [changed(random_case().data) for _ in range(1500)]
    # The definition has no limits. This leaves out screens which take too much memory here.
    files = [data for data in files if len(data) < 10 or not data[7] and not data[9]]
    cases = defined(files)
    valid = [case for case in cases if isinstance(case, Case)]
    rights = by_ours(valid)
    for case, right in zip(valid, rights):
        check(right or excused(case), "our package shows something else after a change", case.data)
    print(f"{len(files)} files have random changes. {len(valid)} of them are valid, and our package shows {sum(rights)} of these "
          "in the same way. How many do programs read?")
    show_readers([case if isinstance(case, str) else "valid" for case in cases], files)


def main():
    random.seed(89)
    compare_written()
    compare_encoded()
    compare_broken()
    compare_changed()


if __name__ == "__main__":
    main()
    print("failures:", len(failures), Counter(what[:70] for what in failures).most_common(20))
    raise SystemExit(bool(failures))
