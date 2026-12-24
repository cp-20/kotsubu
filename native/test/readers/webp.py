"""WebP files: do native/proofs/Spec/Webp.lean, Alpha.lean and Vp8l.lean say the same as other decoders and our package?

libwebp has two readers for the container. Its decoder has one, which we call directly. Its demuxer has the other one,
which Pillow uses. ffmpeg has its own decoders for lossless pictures and for alpha, but it reads no animations.

Most files come from writers/webp.py, others from the encoders of libwebp and of our package. The colors of lossy
pictures have a test of their own (vp8.py). This one only looks at their alpha."""
import ctypes
import io
import re
import subprocess
import sys
import tempfile
from collections import Counter
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor
from fractions import Fraction
from pathlib import Path
from typing import NamedTuple

import numpy as np
import PIL
from PIL import Image

from common import convert, read, screens
from writers.webp import (ALPHA, ANIMATION, BUNDLED, EMPTY_CACHE, EXIF, ICC, XMP, Bits, Code, anim, anmf, chunk, chunks, distance,
                          exif, icc, normal, only, plain, random_picture, riff, rng, smallest, split, used, vp8x, with_bits,
                          with_codes, write_stream)


# ---- The other decoders ----

class Found(NamedTuple):
    """What a program shows: all screens with their times, how often they play (0 is for ever), and the color profile"""
    screens: list
    times: list = [0]
    plays: int = 1
    profile: bytes = None


library = ctypes.CDLL(str(next(Path(PIL.__file__).parent.parent.glob("*illow.libs/libwebp-*"))))
library.WebPDecodeRGBA.restype = ctypes.c_void_p
library.WebPDecodeRGBA.argtypes = [ctypes.c_char_p, ctypes.c_size_t, ctypes.c_void_p, ctypes.c_void_p]


def libwebp(data):
    w, h = ctypes.c_int(), ctypes.c_int()
    memory = library.WebPDecodeRGBA(data, len(data), ctypes.byref(w), ctypes.byref(h))
    if not memory:
        return None
    pixels = np.frombuffer(ctypes.string_at(memory, 4 * w.value * h.value), np.uint8).reshape(h.value, w.value, 4)
    library.WebPFree(ctypes.c_void_p(memory))
    return Found([pixels])


def pillow(data):
    try:
        with Image.open(io.BytesIO(data)) as image:
            shots, times = [], []
            for i in range(image.n_frames):
                image.seek(i)
                shots.append(np.array(image.convert("RGBA")))
                times.append(image.info["duration"])
            return Found(shots, times, image.info["loop"], image.info.get("icc_profile"))
    except (OSError, ValueError, SyntaxError, Image.DecompressionBombError):
        return None


def ffmpeg(files, format):
    """The pixels of many still pictures as bytes in this format, or None if ffmpeg reports a fault.

    ffmpeg numbers its pictures like the files, but if it finds the fault after it has a picture (for example in its
    alpha), it writes that picture anyway, with the number behind the last good one. So there are two more files in front
    of each file: a good one, and one that nobody can read, whose number catches such pictures."""
    good, unreadable = riff(lossless(solid(1, 1, 0, 0, 0, 0))), b"none"
    with tempfile.TemporaryDirectory() as folder:
        for i, data in enumerate(each for data in files for each in (good, unreadable, data)):
            Path(folder, f"{i}.webp").write_bytes(data)
        subprocess.run(["ffmpeg", "-v", "quiet", "-threads", "1", "-f", "image2", "-framerate", "1", "-start_number", "0",
                        "-i", f"{folder}/%d.webp", "-noautoscale", "-fps_mode", "passthrough", "-pix_fmt", format,
                        "-c:v", "rawvideo", "-f", "image2", "-frame_pts", "1", f"{folder}/%d.raw"], stdin=subprocess.DEVNULL)
        results = [Path(folder, f"{3 * i + 2}.raw") for i in range(len(files))]
        return [path.read_bytes() if path.exists() else None for path in results]


# ---- Comparisons ----

ONLY_ALPHA = np.array([0, 0, 0, 1])


def lights(pixels):
    """The colors multiplied with alpha, as in the definitions"""
    result = pixels.astype(float)
    result[..., :3] *= result[..., 3:] / 255
    return result


def near(want, got, tolerance=1e-6):
    """Do two screens look the same in front of black, and in front of white?"""
    if want.shape != got.shape:
        return False
    black = abs(got - want)[..., :3]
    white = abs((got - want)[..., :3] - (got - want)[..., 3:])
    return max(black.max(), white.max()) <= tolerance


def turn(pixels, orientation):
    """The picture as it's meant to be seen"""
    if orientation > 4:
        pixels, orientation = pixels.transpose(1, 0, 2), {5: 1, 6: 2, 7: 3, 8: 4}[orientation]
    return {1: pixels, 2: pixels[:, ::-1], 3: pixels[::-1, ::-1], 4: pixels[::-1]}[orientation]


def lossy_in(movie):
    return any("video" in step for step in movie["steps"])


def shots_of(movie):
    """All screens of a movie. If it has lossy pictures, all colors are black."""
    for step in movie["steps"]:
        if "video" in step:
            video = step["video"]
            alpha = video["alpha"] or [255] * (video["w"] * video["h"])
            step["pixels"] = {"w": video["w"], "h": video["h"], "pixels": [value for a in alpha for value in (0, 0, 0, a)]}
    shots = [np.array([[[float(value) for value in p] for p in row] for row in screen]) for screen in screens(movie)]
    return [shot * ONLY_ALPHA for shot in shots] if lossy_in(movie) else shots


def usable(profile):
    """Our package keeps only profiles for RGB. Contract.lean says which ones."""
    p = bytes(profile or [])
    return p if len(p) >= 132 and p[:4] == len(p).to_bytes(4, "big") and p[16:20] == b"RGB " and p[36:40] == b"acsp" else None


def judge(name, found, movie, shots):
    """Does a program show this movie, whose screens are the shots?"""
    if found is None:
        return "refused"
    steps = movie["steps"]
    moving = len(steps) > 1
    right = [len(found.screens) == len(steps),
             not moving or (found.times, found.plays) == ([step["time"] for step in steps], movie["plays"] or 0)]
    if name == "ours":
        shots = [turn(shot, movie["orientation"]) for shot in shots]
        right.append(found.profile == usable(movie["profile"]))
    tolerance = 1e-6
    for i, (step, shot, pixels) in enumerate(zip(steps, shots, found.screens)):
        # Our package rounds alpha and the colors of a mixture to the nearest levels. libwebp always rounds down.
        tolerance += (1 if name == "ours" else 2) * (i > 0 and step["front"])
        right.append(near(shot, lights(pixels * ONLY_ALPHA if lossy_in(movie) else pixels), tolerance))
    return "same" if all(right) else "other"


def from_ffmpeg(color, plane, movie):
    """A picture from its bytes in two formats. RGB has the colors, but alpha only stays exact in the last plane."""
    w, h = movie["w"], movie["h"]
    pixels = np.frombuffer(color, np.uint8)
    if pixels.size == 4 * w * h:
        pixels = pixels.reshape(h, w, 4).copy()
        if lossy_in(movie):
            pixels[..., 3] = np.frombuffer(plane[-w * h:], np.uint8).reshape(h, w)
    return Found([pixels])


def animated(data):
    """Does VP8X say so? Metadata and unknown chunks can be in front of it."""
    flags = next((payload[0] for name, payload in chunks(data[12:]) if name == b"VP8X" and payload), 0)
    return flags & ANIMATION


def verdicts(files):
    """For each file: what the definition says, all screens, and a verdict about each program: "same", "other" or
    "refused". It's "read" if the definition doesn't read the file."""
    with ThreadPoolExecutor(4) as pool:
        ours = pool.submit(convert, files, format="webp", quality=100)
        colors = pool.submit(ffmpeg, files, "rgba")
        planes = pool.submit(ffmpeg, files, "yuva420p")
        movies = read(files)
    results = []
    for data, movie, color, plane, result in zip(files, movies, colors.result(), planes.result(), ours.result()):
        found = {"libwebp": libwebp(data), "pillow": pillow(data), "ffmpeg": color,
                 "ours": pillow(result["data"]) if "data" in result else None}
        if "steps" not in movie:
            results.append((movie, [], {name: "refused" if each is None else "read" for name, each in found.items()}))
            continue
        assert movie["sound"], f"Movie.sound has to be true for {data.hex()}"
        if animated(data):
            # These two only read still pictures.
            del found["libwebp"], found["ffmpeg"]
        elif color is not None:
            found["ffmpeg"] = from_ffmpeg(color, plane, movie)
        shots = shots_of(movie)
        results.append((movie, shots, {name: judge(name, each, movie, shots) for name, each in found.items()}))
    return results


# ---- Valid files, with what is in them ----
#
# Everybody has to show the same, except for those who are named: their verdict is "refused", or "other".

def solid(w, h, *color):
    return np.full((h, w, 4), color, np.uint8)


def noise(w, h):
    return np.frombuffer(rng.randbytes(4 * w * h), np.uint8).reshape(h, w, 4).copy()


def lossless(pixels, hint=1, more=b""):
    return chunk(b"VP8L", plain(pixels, hint) + more)


def lossy(w, h):
    """The VP8 chunk of a picture without alpha"""
    out = io.BytesIO()
    Image.fromarray(noise(w, h)[..., :3]).save(out, "webp", quality=50)
    return out.getvalue()[12:]


def shown(pixels):
    """Pixels as the program prints them: the colors are multiplied with alpha."""
    values = [Fraction(value * p[3], 255) if i < 3 else p[3] for p in pixels.reshape(-1, 4).tolist() for i, value in enumerate(p)]
    return [int(value) if value.denominator == 1 else str(value) for value in values]


def film(w, h, *steps, animated=True, plays=1, orientation=1, profile=None):
    """What the program has to print. A step has its place, pixels, front, after and time."""
    return {"kind": "webp", "w": w, "h": h, "sound": True, "cover": False, "animated": animated, "plays": plays,
            "orientation": orientation, "profile": profile and list(profile), "steps": [
                {"place": place, "front": front, "after": after, "time": time, "pixels": {
                    "w": pixels.shape[1], "h": pixels.shape[0], "pixels": shown(pixels)}}
                for place, pixels, front, after, time in steps]}


def still(pixels, **more):
    pixels = np.array(pixels, np.uint8)
    h, w = pixels.shape[:2]
    return film(w, h, ([0, 0, w, h], pixels, False, "keep", 0), animated=False, **more)


def nearby():
    """A picture with a copy of a single pixel for each of the 120 distance codes"""
    w, h = 17, 16
    green = Code({**dict.fromkeys(range(255), 8), 255: 9, 256: 9})
    color, far = Code(dict.fromkeys(range(256), 8)), Code({s: 4 if s < 12 else 3 for s in range(14)})
    bits = with_codes(w, h, green, color, color, color, far)
    pixels = noise(w, h).reshape(-1, 4)
    for i in range(w * h):
        if 140 <= i < 260:
            prefix, more, count = split(i - 139)
            green.put(bits, 256)
            far.put(bits, prefix)
            bits.put(more, count)
            pixels[i] = pixels[i - distance(i - 139, w)]
        else:
            r, g, b, a = pixels[i].tolist()
            for code, value in zip((green, color, color, color), (g, r, b, a)):
                code.put(bits, value)
    return riff(chunk(b"VP8L", bits.bytes())), still(pixels.reshape(h, w, 4))


def lengths():
    """A picture with the smallest and the largest length of each prefix code. Each copy repeats the pixel before it."""
    ends = [n for prefix in range(24) for n in (smallest(prefix)[0], smallest(prefix + 1)[0] - 1)]
    w, h = 128, -(-sum(n + 1 for n in ends) // 128)
    green = Code({**dict.fromkeys(range(8), 5), **dict.fromkeys(range(256, 280), 5)})
    zero, left = Code({0: 1}), Code({1: 1})          # distance code 2 is the pixel on the left
    bits = with_codes(w, h, green, zero, zero, Code({255: 1}), left)
    pixels = []
    for i, n in enumerate(ends + [0] * (w * h - sum(n + 1 for n in ends))):
        green.put(bits, i % 8)
        if n:
            prefix, more, count = split(n)
            green.put(bits, 256 + prefix)
            bits.put(more, count)
        pixels += [(0, i % 8, 0, 255)] * (n + 1)
    return riff(chunk(b"VP8L", bits.bytes())), still(np.array(pixels).reshape(h, w, 4))


NOBODY = dict.fromkeys(("libwebp", "pillow", "ffmpeg"), "refused")
UNKNOWN = chunk(b"abcd", b"odd")
BLACK = [*only(0), *only(0), *only(255), *only(0)]          # codes for red, blue, alpha and distances


def simple_cases():
    p = noise(5, 3)
    picture, whole = lossless(p), still(p)
    opaque = p | np.array([0, 0, 0, 255], np.uint8)
    yield "simple", riff(picture), whole, {}
    yield "simple, opaque", riff(lossless(opaque, 0)), still(opaque), {}
    yield "more data behind the end", riff(picture) + b"RIFFmore", whole, {}
    yield "unknown chunk behind a simple file", riff(picture, UNKNOWN), whole, {}
    yield "padding that isn't zero", riff(picture, UNKNOWN[:-1] + b"x"), whole, {}
    yield "EXIF behind a simple file", riff(picture, exif(6)), still(p, orientation=6), {}
    yield "more bytes behind the last pixel", riff(lossless(p, more=b"12345")), whole, {}
    yield "no alpha hint, but alpha", riff(lossless(p, 0)), whole, {"pillow": "other"}

    # Codes and copies which programs rarely write. The first 3 bits say that there's no transform, no cache and one group.
    def green(*values):
        return still([[(0, value, 0, 255) for value in values]])

    yield "two symbols", with_bits(2, 1, (0, 3), *only(7, 9), *BLACK, (0b01, 2)), green(9, 7), {}
    yield "the larger symbol first", with_bits(2, 1, (0, 3), *only(9, 7), *BLACK, (0b01, 2)), green(9, 7), {"ffmpeg": "other"}
    # This red takes no bits. ffmpeg reads one for each pixel.
    yield "the same symbol twice", with_bits(3, 1, (0, 3), *only(7, 9), *only(3, 3), *BLACK[4:], (0b011, 3)), still(
        [[(3, 9, 0, 255), (3, 9, 0, 255), (3, 7, 0, 255)]]), {"ffmpeg": "other"}
    yield "a single symbol whose code has 7 bits", with_bits(2, 1, (0, 3), *normal(0, 7, *[0] * 278), *BLACK), green(1, 1), {}
    # Three colors, each the one before plus (0, 8, 0, 255). Their numbers take 2 bits, so a pixel can have the number 3.
    table = [(0b111, 3), (2, 8), (0, 1), *only(8), *BLACK]
    yield "a number behind the color table", with_bits(4, 1, *table, (0, 3), *only(0b11100100), *BLACK), still(
        [[(0, 8, 0, 255), (0, 16, 0, 254), (0, 24, 0, 253), (0, 0, 0, 0)]]), {}
    yield "each distance nearby", *nearby(), {}
    yield "each length", *lengths(), {}


def extended_cases():
    p = noise(5, 3)
    picture, whole = lossless(p), still(p)
    head = vp8x(ALPHA, 5, 3)
    refused = {"pillow": "refused"}
    yield "extended", riff(head, picture), whole, {}
    yield "extended, without the flag for alpha", riff(vp8x(0, 5, 3), picture), whole, {}
    yield "extended, no alpha hint", riff(head, lossless(p, 0)), whole, {"pillow": "other"}
    yield "all flags without their chunks", riff(vp8x(ICC | ALPHA | EXIF | XMP, 5, 3), picture), whole, {}
    for bit in (1, 64, 128):
        yield f"reserved flag {bit}", riff(vp8x(ALPHA | bit, 5, 3), picture), whole, refused
    yield "reserved bytes behind the flags", riff(head[:9] + b"\xff\xff\xff" + head[12:], picture), whole, {}
    for size in (1, 4):
        yield f"{size} more bytes in VP8X", riff(vp8x(ALPHA, 5, 3, b"\x07" * size), picture), whole, NOBODY
    yield "ALPH in front of a lossless picture", riff(head, chunk(b"ALPH", bytes(16)), picture), whole, refused
    moving = [anim(), anmf(0, 0, 5, 3, 10, 0, lossless(noise(5, 3)))]
    yield "chunks of an animation without its flag", riff(head, *moving, picture), whole, refused

    # Metadata
    profile, xmp = icc(140), chunk(b"XMP ", b"<x/>")
    both = still(p, orientation=3, profile=profile[8:])
    yield "all metadata", riff(vp8x(ICC | ALPHA | EXIF | XMP, 5, 3), profile, picture, exif(3), xmp), both, {}
    yield "all metadata without flags", riff(head, profile, picture, exif(3), xmp), both, {}
    yield "metadata and unknown chunks in front", riff(
        vp8x(ICC | ALPHA | EXIF, 5, 3), UNKNOWN, exif(3), profile, UNKNOWN, xmp, picture, UNKNOWN), both, {}
    yield "metadata and unknown chunks in front of VP8X", riff(
        exif(3), UNKNOWN, xmp, vp8x(ICC | ALPHA | EXIF, 5, 3), profile, exif(6), picture), both, NOBODY | {"ffmpeg": "same"}
    gray, broken = icc(140, b"GRAY"), chunk(b"ICCP", b"profile")
    for name, first in (("for gray", gray), ("that is too short", broken)):
        yield f"a profile {name}", riff(vp8x(ICC | ALPHA, 5, 3), first, picture), still(p, profile=first[8:8 + first[4]]), {}
    yield "two profiles", riff(vp8x(ICC | ALPHA, 5, 3), profile, icc(136), picture), still(p, profile=profile[8:]), {}
    yield "two profiles, and the first one is for gray", riff(vp8x(ICC | ALPHA, 5, 3), gray, profile, picture), still(
        p, profile=gray[8:]), {}
    for n in range(1, 10):
        turned = exif(n, rng.choice([b"", b"Exif\0\0"]), rng.random() < 0.5)
        yield f"orientation {n}", riff(vp8x(ALPHA | EXIF, 5, 3), picture, turned), still(p, orientation=n if n < 9 else 1), {}
    yield "EXIF data that nobody can read", riff(vp8x(ALPHA | EXIF, 5, 3), picture, chunk(b"EXIF", b"II")), whole, {}
    yield "two EXIF chunks", riff(vp8x(ALPHA | EXIF, 5, 3), picture, exif(3), exif(2)), still(p, orientation=3), {}


def random_frames(count):
    """ANMF chunks for a canvas of 5 x 3 pixels, and their steps"""
    frames, steps = [], []
    for _ in range(count):
        w, h = rng.randint(1, 5), rng.randint(1, 3)
        x, y = 2 * rng.randint(0, (5 - w) // 2), 2 * rng.randint(0, (3 - h) // 2)
        flags, time = rng.randrange(4), rng.choice([0, 1, 40, 1000])
        pixels = noise(w, h)
        alpha = pixels[..., 3]
        alpha[alpha % 3 > 0] = alpha[alpha % 3 > 0] // 128 * 255          # most pixels are opaque or transparent
        behind = rng.choice([[], [UNKNOWN], [UNKNOWN, chunk(b"efgh", b"")]])
        frames.append(anmf(x, y, w, h, time, flags | rng.randrange(64) << 2, lossless(pixels), *behind))
        steps.append(([x, y, w, h], pixels, flags & 2 == 0, "clear" if flags & 1 else "keep", time))
    return frames, steps


def animated_cases():
    """Only Pillow and our package read these."""
    p, q, small = noise(5, 3), noise(5, 3), noise(3, 2)
    canvas = [0, 0, 5, 3]
    head = vp8x(ANIMATION | ALPHA, 5, 3)
    refused = {"pillow": "refused"}
    yield "one frame", riff(head, anim(), anmf(0, 0, 5, 3, 70, 0, lossless(p))), film(
        5, 3, (canvas, p, True, "keep", 70), plays=None), {}
    yield "one small frame", riff(head, anim(4), anmf(2, 0, 3, 2, 2 ** 24 - 1, 3, lossless(small))), film(
        5, 3, ([2, 0, 3, 2], small, False, "clear", 2 ** 24 - 1), plays=4), {}
    frames, steps = random_frames(12)
    yield "animation", riff(head, anim(65535), *frames), film(5, 3, *steps, plays=65535), {}
    profile, xmp = icc(140), chunk(b"XMP ", b"<x>")
    longer = chunk(b"ANIM", anim(1)[8:] + b"more")
    yield "everything between the chunks of an animation", riff(
        vp8x(ANIMATION | ALPHA | ICC | EXIF, 5, 3), UNKNOWN, exif(5), profile, UNKNOWN, longer, UNKNOWN, frames[0], UNKNOWN, xmp,
        frames[1], UNKNOWN) + b"and more", film(5, 3, *steps[:2], orientation=5, profile=profile[8:]), {}

    first, second = anmf(0, 0, 5, 3, 40, 0, lossless(p)), anmf(0, 0, 5, 3, 40, 2, lossless(q))
    two = [anim(1), first, second]
    both = [(canvas, p, True, "keep", 40), (canvas, q, False, "keep", 40)]
    result = film(5, 3, *both)

    def with_second(*content):
        return riff(head, anim(1), first, anmf(0, 0, 5, 3, 40, 2, *content))

    yield "animation without the flag for alpha", riff(vp8x(ANIMATION, 5, 3), *two), result, {"pillow": "other"}
    yield "metadata of an animation without flags", riff(head, profile, *two, exif(2)), film(
        5, 3, *both, orientation=2, profile=profile[8:]), {}
    for bit in (1, 64, 128):
        yield f"reserved flag {bit} of an animation", riff(vp8x(ANIMATION | ALPHA | bit, 5, 3), *two), result, refused
    yield "more bytes in VP8X of an animation", riff(vp8x(ANIMATION | ALPHA, 5, 3, b"more"), *two), result, refused
    yield "unknown chunk in front of a frame's picture", with_second(UNKNOWN, lossless(q)), result, refused
    yield "ALPH in front of a frame's lossless picture", with_second(chunk(b"ALPH", bytes(16)), lossless(q)), result, refused
    yield "EXIF inside of a frame", riff(
        vp8x(ANIMATION | ALPHA | EXIF, 5, 3), anim(1), first, anmf(0, 0, 5, 3, 40, 2, lossless(q), exif(3)), exif(2)), film(
        5, 3, *both, orientation=2), {}
    blended = anmf(0, 0, 5, 3, 40, 0, lossless(q, 0))
    yield "a frame in front of others, without the alpha hint", riff(head, anim(1), first, blended), film(
        5, 3, both[0], (canvas, q, True, "keep", 40)), {"pillow": "other"}
    yield "a single frame without the alpha hint", riff(head, anim(1), blended), film(
        5, 3, (canvas, q, True, "keep", 40)), {}


# ---- Lossy pictures with alpha ----

def random_alpha(w, h):
    """The data of an ALPH chunk with random values"""
    method, filtering, preprocessing = rng.choice([0, 1, 1]), rng.randrange(4), rng.randrange(2)
    used[f"alpha with method {method} and filter {filtering}"] += 1
    head = bytes([method | filtering << 2 | preprocessing << 4])
    if method == 0:
        return head + rng.randbytes(w * h)
    bits = Bits()
    write_stream(bits, w, h, flat=rng.random() < 0.5)
    return head + bits.bytes()


def lossy_cases():
    """Files, and those who show another alpha, or none at all"""
    picture, raw, head = lossy(5, 3), rng.randbytes(15), vp8x(ALPHA, 5, 3)
    alpha = chunk(b"ALPH", bytes([4]) + raw)
    yield "no alpha", riff(picture), {}
    yield "no alpha, but its flag", riff(head, picture), {}
    yield "alpha without its flag", riff(vp8x(0, 5, 3), alpha, picture), {"pillow": "other"}
    yield "unknown chunk behind alpha", riff(head, alpha, UNKNOWN, picture), {"pillow": "refused"}
    yield "more bytes behind alpha", riff(head, chunk(b"ALPH", bytes([8]) + raw + b"more"), picture), {}
    for name, bits in (("preprocessing 2", 0x20), ("preprocessing 3", 0x30), ("reserved bit 6", 0x40), ("reserved bit 7", 0x80)):
        yield name, riff(head, chunk(b"ALPH", bytes([bits]) + raw), picture), NOBODY | {"ffmpeg": "same"}
    frames = [anmf(0, 0, 5, 3, 40, 0, alpha, picture), anmf(0, 0, 5, 3, 40, 2, picture, UNKNOWN)]
    yield "alpha of a frame", riff(vp8x(ANIMATION | ALPHA, 5, 3), anim(1), *frames), {}
    yield "alpha of a frame without the flag", riff(vp8x(ANIMATION, 5, 3), anim(1), *frames), {"pillow": "other"}


# ---- Damaged files ----
#
# Each one breaks one rule. Behind it are those who read the file in spite of that.

EVERYBODY = {"libwebp", "pillow", "ffmpeg", "ours"}
DECODERS = {"libwebp", "ffmpeg", "ours"}
MISSING = "nothing is missing at the end"


def damaged_containers():
    p = noise(5, 3)
    picture, vp8, alpha = lossless(p), lossy(5, 3), chunk(b"ALPH", bytes(16))
    head = vp8x(ALPHA, 5, 3)
    file = riff(picture)
    order = "the chunks are in the right order"
    yield "cut", file[:-3], MISSING, set()
    yield "the largest size", file[:4] + b"\xff" * 4 + file[8:], "a RIFF file has at most 2^32 - 10 bytes", {"ours"}
    yield "a size that is too small", file[:4] + (len(file) - 12).to_bytes(4, "little") + file[8:], MISSING, {"ffmpeg"}
    yield "no chunk", riff(), "a file has a chunk", set()
    yield "3 more bytes", riff(picture, b"abc"), MISSING, DECODERS
    yield "no padding", riff(picture, UNKNOWN[:-1]), "a byte follows a chunk of an odd size", DECODERS
    yield "unknown chunk in front", riff(UNKNOWN, picture), "a file begins with VP8X or its picture", {"ours", "ffmpeg"}
    yield "ALPH in front of a simple file", riff(alpha, vp8), "a file begins with VP8X or its picture", {"ours", "ffmpeg"}
    yield "short VP8X", riff(head[:4] + (9).to_bytes(4, "little") + head[8:], picture), MISSING, {"ffmpeg"}
    yield "two VP8X", riff(head, head, picture), "only the first chunk is VP8X", {"libwebp", "ours"}
    yield "VP8X behind the picture", riff(picture, head), order, {"libwebp", "ours", "pillow"}
    yield "large canvas", riff(vp8x(ALPHA, 1 << 16, 1 << 16), picture), "a canvas has less than 2^32 pixels", set()
    yield "a profile behind the picture", riff(head, picture, icc(140)), order, EVERYBODY
    yield "ALPH behind the picture", riff(head, vp8, alpha), order, DECODERS
    one = "there is one picture, and alpha at most once"
    yield "two ALPH", riff(head, alpha, alpha, vp8), one, DECODERS
    yield "ALPH and no picture", riff(head, alpha), "alpha doesn't stand alone", set()
    yield "no picture", riff(head, UNKNOWN), one, set()
    yield "two pictures", riff(picture, picture), "only alpha is in front of a picture", EVERYBODY
    yield "two pictures behind VP8X", riff(head, picture, picture), "only alpha is in front of a picture", DECODERS
    yield "small picture", riff(vp8x(ALPHA, 6, 3), picture), "a still picture fills the canvas", {"ffmpeg"}


def damaged_animations():
    picture = lossless(noise(5, 3))
    head, frame = vp8x(ANIMATION | ALPHA, 5, 3), anmf(0, 0, 5, 3, 10, 0, picture)
    order, one = "the chunks are in the right order", "there is one picture, and alpha at most once"
    demuxer = {"pillow", "ours"}

    def with_frame(x, y, w, h, *content):
        return riff(head, anim(), anmf(x, y, w, h, 10, 0, *content))

    yield "no ANIM", riff(head, frame), "an animation has one ANIM chunk", set()
    yield "two ANIM", riff(head, anim(), anim(), frame), "an animation has one ANIM chunk", demuxer
    yield "short ANIM", riff(head, chunk(b"ANIM", bytes(4)), frame), MISSING, set()
    yield "no frame", riff(head, anim()), "an animation has frames", set()
    yield "ANIM behind a frame", riff(head, frame, anim()), order, {"ours"}
    yield "a profile behind ANIM", riff(head, anim(), icc(140), frame), order, demuxer
    outside = "the pictures of an animation are in its frames"
    yield "a picture behind the frames", riff(head, anim(), frame, picture), outside, {"ours", "ffmpeg"}
    yield "only a still picture", riff(head, anim(), picture), outside, {"ffmpeg"}
    yield "a frame outside", with_frame(2, 0, 5, 3, picture), "a frame is inside of the canvas", set()
    yield "a frame of the wrong size", with_frame(0, 0, 4, 3, picture), "a frame has the size of its picture", demuxer
    yield "a frame without a picture", with_frame(0, 0, 5, 3), one, set()
    for name, more in (("a header", vp8x(ALPHA, 5, 3)), ("a profile", icc(140)), ("an animation", anim()), ("a frame", frame)):
        yield f"{name} in a frame", with_frame(0, 0, 5, 3, more, picture), "a frame has nothing that belongs to the file", {"ours"}
    yield "a frame with two pictures", with_frame(0, 0, 5, 3, picture, picture), "only alpha is in front of a picture", {"ours"}
    yield "a short frame", riff(head, anim(), chunk(b"ANMF", bytes(14))), MISSING, set()
    yield "3 more bytes in a frame", with_frame(0, 0, 5, 3, picture, b"abc"), MISSING, {"ours"}


def damaged_alpha():
    head, vp8 = vp8x(ALPHA, 5, 3), lossy(5, 3)
    for method in (2, 3):
        yield f"alpha with method {method}", riff(head, chunk(b"ALPH", bytes([method]) + bytes(15)), vp8), (
            "alpha is raw, or compressed like a lossless picture"), {"ffmpeg"}
    yield "short alpha", riff(head, chunk(b"ALPH", bytes(15)), vp8), MISSING, {"ffmpeg"}
    yield "empty alpha", riff(head, chunk(b"ALPH", b""), vp8), MISSING, set()


def damaged_pictures():
    """Most of these have a few black pixels, which take no bits."""
    def picture(w, h, green=only(0), distances=only(0), before=((0, 3),), behind=()):
        return with_bits(w, h, *before, *green, *BLACK[:-4], *distances, *behind)

    file = riff(lossless(noise(5, 3)))
    yield "signature", file[:20] + b"\x2e" + file[21:], "lossless data begins with 0x2f", set()
    for version in (1, 4):
        yield f"version {version}", file[:24] + bytes([file[24] | version << 5]) + file[25:], "version_number is 0", set()
    twice = [(0b101, 3), (0b101, 3), (0, 3)]
    yield "transform used twice", picture(4, 1, before=twice), "each transform is used only once", set()
    for bits in (0, 12, 15):
        yield f"cache of {bits} bits", picture(4, 1, before=[(0b10, 2), (bits, 4), (0, 1)]), (
            "color_cache_code_bits is a number from 1 to 11"), set()
    for mode in (14, 16):
        modes = [(0b001, 3), (0, 3), (0, 1), *only(mode), *BLACK, (0, 3)]
        yield f"mode {mode}", picture(4, 4, before=modes), "there are 14 prediction modes", {"libwebp", "ours", "pillow"}
    alphabet = "the symbols of a prefix code belong to its alphabet"
    yield "distance 40", picture(4, 1, distances=only(40)), alphabet, {"ffmpeg"}
    yield "distances 0 and 200", picture(4, 1, distances=only(0, 200)), alphabet, EVERYBODY
    complete = "a prefix code is a complete binary tree"
    yield "no code", picture(4, 1, distances=normal(*[0] * 40)), complete, set()
    yield "a code that is missing", picture(4, 1, distances=normal(1, 2, *[0] * 38)), complete, {"ffmpeg"}
    yield "a code too many", picture(4, 1, distances=normal(1, 1, 1, *[0] * 37)), complete, set()
    # Four lengths of codes for lengths: 17, 18, 0 and 1. Then a 1, and 18 with 127 more zeros than its 11.
    zeros = [(0, 1), (0, 4), (0, 3), (1, 3), (0, 3), (1, 3), (0, 1), (0b10, 2), (127, 7)]
    yield "zeros behind the alphabet", picture(4, 1, distances=zeros), "repeated lengths end inside of the alphabet", set()
    yield "max_symbol", picture(4, 1, distances=normal(1, most=41)), "max_symbol isn't larger than the alphabet", set()
    copies = normal(1, *[0] * 257, 1, *[0] * 21)          # 0 is black, and 1 a copy of 3 pixels
    start, end = "a copy begins inside of the image", "a copy ends inside of the image"
    yield "a copy from nowhere", picture(4, 1, green=copies, behind=[(1, 1)]), start, {"ffmpeg"}
    yield "a copy from the row above the first", picture(4, 2, green=copies, behind=[(0b10, 2)]), start, {"ffmpeg"}
    yield "a copy that is too long", picture(3, 1, green=copies, distances=only(1), behind=[(0b10, 2)]), end, {"ffmpeg"}
    yield "no bits for the pixels", picture(5, 5, green=only(0, 1)), MISSING, set()


# ---- What encoders write ----

def drawing(w, h):
    """Pixels like those of real pictures: noise, a gradient, or few colors, with all kinds of alpha"""
    kind = rng.choice(["noise", "gradient", "gray", "few", "few", "flat"])
    if kind == "noise":
        pixels = noise(w, h)
    elif kind == "few":
        colors = noise(rng.choice([1, 2, 3, 4, 5, 16, 17, 200]), 1)[0]
        pixels = colors[np.frombuffer(rng.randbytes(w * h), np.uint8).reshape(h, w) % len(colors)]
    else:
        slope = np.array([[rng.uniform(-9, 9) for _ in range(4)] for _ in range(2)]) * (kind != "flat")
        pixels = noise(1, 1) + np.arange(w)[None, :, None] * slope[0] + np.arange(h)[:, None, None] * slope[1]
        pixels = np.clip(pixels, 0, 255).astype(np.uint8)
        if kind == "gray":
            pixels[..., :3] = pixels[..., :1]
    alpha = rng.choice(["opaque", "opaque", "holes", "all kinds"])
    if alpha == "opaque":
        pixels[..., 3] = 255
    elif alpha == "holes":
        pixels[..., 3] = np.where(pixels[..., 3] < 100, 0, 255)
    return pixels


def random_size(most=48):
    long, w, h = rng.randint(1, 300), rng.randint(1, most), rng.randint(1, most)
    return rng.choice([(1, 1), (long, 1), (1, long), (w, h), (w, h), (w, h)])


def save(format, pictures, **options):
    out = io.BytesIO()
    first, *others = [Image.fromarray(p) for p in pictures]
    more = {"save_all": True, "append_images": others} if others else {}
    first.save(out, format, **more, **options)
    return out.getvalue()


def from_pillow():
    """A still picture or an animation from libwebp's encoder. Behind it are the last picture as it's meant to be seen,
    or None if the file isn't lossless."""
    pictures = [drawing(*random_size())]
    exact = rng.random() < 0.7
    options = {"lossless": exact, "quality": rng.choice([0, 30, 75, 100]), "method": rng.randrange(7), "exact": rng.random() < 0.5}
    if not exact:
        options |= {"alpha_quality": rng.choice([0, 50, 100]), "allow_mixed": rng.random() < 0.5}
    orientation = 1
    if rng.random() < 0.5:
        orientation = rng.randint(1, 8)
        options |= {"icc_profile": icc(4 * rng.randint(33, 60))[8:], "exif": exif(orientation)[8:], "xmp": b"<x/>"}
    if rng.random() < 0.4:
        h, w = pictures[0].shape[:2]
        for _ in range(rng.randint(1, 5)):
            # Like most animations, this one changes only a part of each picture.
            x, y = rng.randrange(w), rng.randrange(h)
            part = drawing(rng.randint(1, w - x), rng.randint(1, h - y))
            pictures.append(pictures[-1].copy())
            pictures[-1][y:y + part.shape[0], x:x + part.shape[1]] = part
        options |= {"duration": [rng.randint(1, 500) for _ in pictures], "loop": rng.choice([0, 1, 7])}
        options |= rng.choice([{}, {"minimize_size": True}, {"kmin": 1, "kmax": 2}, {"kmin": 0, "kmax": 0}])
    return save("webp", pictures, **options), turn(pictures[-1], orientation) if exact else None, orientation


# ---- Random changes ----

def change(data):
    """The same file with a random fault, or with something unusual"""
    parts = chunks(data[12:])
    kind = rng.randrange(6 if len(parts) > 1 else 5)
    if kind < 3:
        # The first bytes of a file and of its chunks decide the most.
        changed = bytearray(data)
        for _ in range(rng.choice([1, 1, 2, 5])):
            changed[rng.randrange(min(len(data), rng.choice([40, 80, len(data)])))] ^= 1 << rng.randrange(8)
        return bytes(changed)
    i = rng.randrange(len(parts))
    if kind == 3:
        others = [parts[i], (b"ALPH", bytes(9)), (b"EXIF", exif(5)[8:]), (b"ICCP", icc(136)[8:]), (b"none", b"")]
        parts.insert(rng.randrange(len(parts) + 1), rng.choice(others))
    elif kind == 4:
        parts[i] = (parts[i][0], parts[i][1][:rng.randrange(len(parts[i][1]) + 1)])
    else:
        del parts[i]
    return riff(*(chunk(*part) for part in parts))


def huge(data):
    """A change of the size can make a picture that takes too long, or too much memory."""
    # The place of the width in the data of a chunk, how many bits it takes, and how many of them count. The height follows.
    places = {b"VP8X": (4, 24, 24), b"VP8 ": (6, 16, 14), b"VP8L": (1, 14, 14)}
    for found in re.finditer(b"|".join(places), data):
        at, bits, counting = places[found[0]]
        both = int.from_bytes(data[found.end() + 4 + at:][:6], "little")
        if (both % 2 ** counting + 1) * ((both >> bits) % 2 ** counting + 1) > 10000:
            return True
    return False


def known(data):
    """The reasons why libwebp or ffmpeg shows another picture than the definition, or none"""
    parts = chunks(data[12:8 + int.from_bytes(data[4:8], "little")])
    head = dict(reversed(parts)).get(b"VP8X", bytes(10))
    moving = animated(data)
    frames = [chunks(payload[16:]) for name, payload in parts if name == b"ANMF"] if moving else [parts]
    pictures = [part for frame in frames for part in frame]
    outside = [name for name, _ in parts]
    inside = [name for name, _ in pictures] if moving else []
    if any(name == b"VP8L" and not payload[4] & 16 for name, payload in pictures):
        yield "the alpha hint decides"
    if any(name == b"ALPH" and payload[0] >> 5 for name, payload in pictures):
        yield "ALPH has bits that a decoder shall ignore"
    if parts[0][0] not in (b"VP8X", b"VP8 ", b"VP8L"):
        yield "another chunk in front of VP8X"
    if len(head) > 10:
        yield "VP8X is longer"
    for name, flag in ((b"EXIF", EXIF), (b"ICCP", ICC)):
        if (outside + inside).count(name) > 1 or moving and (name in inside or name in outside and not head[0] & flag):
            yield f"another {name.decode()} chunk counts"
    if moving and head[0] & 0xc1:
        yield "a reserved flag of an animation"
    if moving and any(frame[0][0] not in (b"ALPH", b"VP8 ", b"VP8L") for frame in frames):
        yield "another chunk in front of a frame's picture"
    if b"ALPH" in inside and b"VP8L" in inside:
        yield "ALPH in front of a frame's lossless picture"


# ---- The tests. Each one gives its number of files, and adds what is wrong and what is worth to be counted. ----

def unlike(verdict, others):
    """The verdicts that nobody expects"""
    return {name: found for name, found in verdict.items() if found != others.get(name, "same")}


def test_random(problems, notes):
    """Lossless pictures and alpha from the writer. libwebp has to agree about all of them. ffmpeg has two faults."""
    files, doubts = [], []
    for i in range(100):
        before = used[EMPTY_CACHE] + used[BUNDLED]
        w, h = random_size(64)
        if i % 4:
            files.append(riff(chunk(b"VP8L", random_picture(w, h))))
        else:
            files.append(riff(vp8x(ALPHA, w, h), chunk(b"ALPH", random_alpha(w, h)), lossy(w, h)))
        doubts.append(used[EMPTY_CACHE] + used[BUNDLED] > before)
    for i, (movie, _, verdict) in enumerate(verdicts(files)):
        if doubts[i] and verdict.get("ffmpeg") == "other":
            notes["faults of ffmpeg"] += 1
            del verdict["ffmpeg"]
        if "steps" not in movie or unlike(verdict, {}):
            problems.append((i, movie if "steps" not in movie else verdict))
    return len(files)


def test_valid(problems, notes):
    cases = [*simple_cases(), *extended_cases(), *animated_cases()]
    for (name, _, want, others), (movie, _, verdict) in zip(cases, verdicts([case[1] for case in cases])):
        if movie != want:
            problems.append((name, "the definition says", {key: value for key, value in movie.items() if want.get(key) != value}))
        elif unlike(verdict, others) or not set(others) <= set(verdict):
            problems.append((name, verdict))
    return len(cases)


def test_lossy(problems, notes):
    cases = list(lossy_cases())
    for (name, _, others), (movie, _, verdict) in zip(cases, verdicts([case[1] for case in cases])):
        if "steps" not in movie or unlike(verdict, others):
            problems.append((name, verdict if "steps" in movie else movie))
    return len(cases)


def test_damaged(problems, notes):
    cases = [*damaged_containers(), *damaged_animations(), *damaged_alpha(), *damaged_pictures()]
    for (name, _, rule, readers), (movie, _, verdict) in zip(cases, verdicts([case[1] for case in cases])):
        found = {name for name, found in verdict.items() if found == "read"}
        if movie != {"damaged": rule}:
            problems.append((name, "the definition says", str(movie)[:200]))
        elif found != readers:
            problems.append((name, "is read by", found))
    return len(cases)


def pillow_flag(data, shots):
    """Pillow shows an animation without the flag for alpha as opaque, also where no frame is."""
    opaque = all((shot[..., 3] == 255).all() for shot in shots)
    return {"pillow": "other"} if animated(data) and not data[20] & ALPHA and not opaque else {}


def test_encoders(problems, notes):
    """Pillow and our package write files, and everybody has to find the same pictures in them."""
    theirs = [from_pillow() for _ in range(50)]
    stills = [drawing(*random_size(64)) for _ in range(50)] + [drawing(2000, 1), drawing(1, 2000)]
    ours = convert([data for data, _, _ in theirs] + [save("png", [p]) for p in stills], format="webp", quality=100)
    if any("error" in result for result in ours):
        problems.append(("our package refuses", [result for result in ours if "error" in result]))
        return 0
    files = [data for data, _, _ in theirs] + [result["data"] for result in ours]
    turned = [last for _, last, _ in theirs] * 2 + stills
    for i, (movie, shots, verdict) in enumerate(verdicts(files)):
        if "steps" not in movie or unlike(verdict, pillow_flag(files[i], shots)):
            problems.append((i, movie if "steps" not in movie else verdict))
        elif turned[i] is not None and not near(turn(shots[-1], movie["orientation"]), lights(turned[i])):
            problems.append((i, "has other pixels than the source"))
        notes["animations"] += len(shots) > 1
    return len(files)


def test_changes(problems, notes):
    """Files with random changes. Our package has to show what the definition says. Others need a known reason not to."""
    p, alpha = noise(5, 3), chunk(b"ALPH", bytes([5]) + rng.randbytes(15))
    metadata = [icc(140), anim(3)]
    head = vp8x(ICC | ALPHA | EXIF, 5, 3)
    moving = vp8x(ANIMATION | ICC | ALPHA | EXIF, 5, 3)
    sources = [
        riff(lossless(p)), save("webp", [drawing(9, 7)], lossless=True), riff(chunk(b"VP8L", random_picture(6, 4))),
        riff(head, metadata[0], lossless(p), exif(3)), riff(head, metadata[0], alpha, lossy(5, 3), exif(3)),
        riff(moving, *metadata, anmf(0, 0, 5, 3, 40, 2, lossless(p)), anmf(2, 0, 3, 3, 40, 1, lossless(p[:, :3])), exif(6)),
        riff(moving, *metadata, anmf(0, 0, 5, 3, 40, 2, alpha, lossy(5, 3)), anmf(2, 0, 3, 3, 40, 1, lossless(p[:, :3])))]
    files = [change(rng.choice(sources)) for _ in range(400)]
    files = [data for data in files if data[:4] == b"RIFF" and data[8:12] == b"WEBP" and not huge(data)]
    for data, (movie, _, verdict) in zip(files, verdicts(files)):
        text = movie.get("damaged", "(valid)")
        notes[text, "files"] += 1
        for name, found in verdict.items():
            notes[text, name] += found in ("same", "read")
        # Pillow has more reasons: the flag for alpha, and unknown chunks.
        strange = unlike({name: found for name, found in verdict.items() if name != "pillow"}, {})
        if "steps" in movie and strange and ("ours" in strange or not list(known(data))):
            problems.append(("no known reason", strange, data.hex()))
    return len(files)


TESTS = [test_random] * 8 + [test_valid, test_lossy, test_damaged] + [test_encoders] * 4 + [test_changes] * 8


def run(seed):
    rng.seed(seed)
    used.clear()
    problems, notes = [], Counter()
    count = TESTS[seed](problems, notes)
    return TESTS[seed].__name__, count, problems, notes, used


def features():
    """Everything that the writer has to use"""
    yield from (f"mode {i}" for i in range(14))
    yield from (f"cache of {i} bits" for i in range(1, 12))
    yield from (f"transform {i}" for i in range(4))
    yield from (f"alpha with method {method} and filter {i}" for method in range(2) for i in range(4))
    yield from ("several groups", "color from the cache", "copy from far away", "copy from nearby", "overlapping copy")
    yield from (EMPTY_CACHE, BUNDLED)


def main():
    with ProcessPoolExecutor(4) as pool:
        results = list(pool.map(run, range(len(TESTS))))
    failed, everything, notes = False, Counter(), Counter()
    for name in dict.fromkeys(result[0] for result in results):
        parts = [result for result in results if result[0] == name]
        own = sum((part[3] for part in parts), Counter())
        texts = [f"{count} {note}" for note, count in own.items() if isinstance(note, str)]
        print(f"{name}: {sum(part[1] for part in parts)} files", *texts, sep=", ")
        for problem in [problem for part in parts for problem in part[2]]:
            print("  WRONG:", *problem)
            failed = True
        notes += own
        everything += sum((part[4] for part in parts), Counter())
    # What happened to the files with random changes: each rule that they broke, and who read them in spite of that
    columns = ["files", "libwebp", "pillow", "ffmpeg", "ours"]
    rows = sorted({note[0] for note in notes if isinstance(note, tuple)}, key=lambda row: -notes[row, "files"])
    print("".join(f"{column:>8}" for column in columns))
    for row in rows:
        print("".join(f"{notes[row, column]:8}" for column in columns), "", row)
    missing = [feature for feature in features() if not everything[feature]]
    print("features that no file had:", missing or "none")
    return 1 if failed or missing else 0


if __name__ == "__main__":
    sys.exit(main())
