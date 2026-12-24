"""JPEG files: native/proofs/Spec/Jpeg.lean against libjpeg-turbo, ffmpeg, Pillow and our package

    jpeg.py [CHECK...]        with the names in CHECKS, or all of them"""
import collections
import concurrent.futures
import contextlib
import io
import itertools
import multiprocessing
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

import numpy as np
from PIL import Image, ImageCms

import common
from common import ROOT
from writers.jpeg import (JFIF, PROGRESSIVE, SEQUENTIAL, WAVES, Part, Picture, adobe, behind, by_hand, ceil, exif, fixed_file,
    fixed_picture, icc, progressive_scans, put, random_change, random_file, replaced, segment, sequential_scans, split, steps_segment)

CPUS = len(os.sched_getaffinity(0))
BUILD = ROOT / "build/readers"
LIBJPEG = BUILD / "libjpeg"


def side_by_side(work, items, size):
    """The results of work(part) for parts of `size` items, one after the other"""
    parts = [items[i:i + size] for i in range(0, len(items), size)]
    with concurrent.futures.ThreadPoolExecutor(CPUS) as pool:
        return [result for results in pool.map(work, parts) for result in results]


def build():
    """Build libjpeg-turbo's programs, and ours that prints levels."""
    BUILD.mkdir(parents=True, exist_ok=True)
    source = ROOT / "build/native/jpeg"
    quiet = {"check": True, "capture_output": True, "env": {**os.environ, "CC": "gcc"}}
    if not (LIBJPEG / "cjpeg-static").exists():
        subprocess.run(["cmake", "-S", source, "-B", LIBJPEG, "-DCMAKE_BUILD_TYPE=Release", "-DWITH_SIMD=0",
            "-DENABLE_SHARED=0", "-DWITH_TURBOJPEG=0"], **quiet)
        subprocess.run(["cmake", "--build", LIBJPEG, f"-j{CPUS}", "--target", "jpeg-static", "cjpeg-static"], **quiet)
    program, levels = Path(__file__).with_name("jpeg-levels.c"), BUILD / "jpeg-levels"
    if not levels.exists() or levels.stat().st_mtime < program.stat().st_mtime:
        subprocess.run(["gcc", "-O2", f"-I{source}/src", f"-I{LIBJPEG}", program, LIBJPEG / "libjpeg.a", "-o", levels], **quiet)


# ---- What programs read ----

def read(files):
    return side_by_side(common.read, files, 8)


def convert(files, **options):
    return side_by_side(lambda part: common.convert(part, **options), files, 40)


def libjpeg(files):
    return side_by_side(lambda part: common.run([BUILD / "jpeg-levels"], part), files, 50)


def ffmpeg(files):
    """ffmpeg has its own decoder: the name of its format, the bytes of all planes, and its complaints. Or None for None"""
    # It doesn't have all formats, says that something is missing if refinements are, and overlooks EOI behind fill bytes.
    # Its complaints about segments of applications don't matter for the picture. SAR is the shape of pixels, which JFIF has.
    harmless = "Pixel format|component . is incomplete|EOI missing|ignoring invalid SAR|.*(APP|ICC)"

    def one(part):
        if part[0] is None:
            return [None]
        run = subprocess.run(["ffmpeg", "-hide_banner", "-nostdin", "-threads", "1", "-noautorotate", "-f", "jpeg_pipe", "-i", "-",
            "-frames:v", "1", "-f", "rawvideo", "-"], input=part[0], capture_output=True)
        text = run.stderr.decode(errors="replace")
        kind = re.search(r"Video: rawvideo.*?, (\w+)", text)
        faults = [fault for fault in re.findall(r"^\[mjpeg @ \w+\] (.*)", text, re.M) if not re.match(harmless, fault)]
        return [{"kind": kind and kind[1], "planes": run.stdout, "faults": faults}]
    return side_by_side(one, files, 1)


def pillow(data, space):
    """The samples of all components, if they have as many"""
    with Image.open(io.BytesIO(data)) as im:
        if space == "ycc":
            im.draft("YCbCr", None)
        values = np.moveaxis(np.asarray(im).reshape(im.height, im.width, -1), -1, 0).astype(float)
        # Pillow turns amounts of ink around.
        return 255 - values if im.mode == "CMYK" else values


def decoded(result):
    """The pixels of a converted picture"""
    with Image.open(io.BytesIO(result["data"])) as im:
        return np.asarray(im.convert("RGB")).astype(float)


# ---- What the definition means ----

def photo(movie):
    return movie["steps"][0]["photo"] if "steps" in movie else None


def space(photo):
    """The space, and whether the amounts of ink are inverted"""
    text = photo["space"].replace("Kotsubu.Spec.Space.", "").split()
    return text[0], "true" in text


def largest(photo):
    """The largest sampling factors"""
    return [max(c[key] for c in photo["components"]) for key in ("across", "down")]


def samples(photo, most=None):
    """The samples of each component, from 0 to 255. With `most`, they are NaN in squares with samples that are so far from the
    middle before they are clamped, as multiples of 256 (or of 4096 with 12 bits)."""
    across, down = largest(photo)
    planes = []
    for c in photo["components"]:
        planes.append(np.array(c["samples"]).reshape(ceil(photo["h"] * c["down"], down), ceil(photo["w"] * c["across"], across)))
        squares = WAVES @ (np.array(c["levels"], float) * c["steps"]).reshape(-1, 8, 8) @ WAVES.T
        # Decoders round, and this can be a little more.
        for n in np.flatnonzero(abs(squares).max((1, 2)) > most * 2 ** photo["bits"] - 2) if most else []:
            row, column = divmod(int(n), c["squares"][0])
            planes[-1][8 * row:8 * row + 8, 8 * column:8 * column + 8] = np.nan
    return planes


def enlarge(plane, times, length, smooth, axis):
    """native/proofs/Spec/Colors.lean, `enlarged`"""
    i = np.arange(length)
    near, last = i // times, plane.shape[axis] - 1
    if not smooth or times != 2:
        return plane.take(near, axis)
    beside = np.where(i % 2 == 0, np.maximum(near - 1, 0), np.minimum(near + 1, last))
    return 0.75 * plane.take(near, axis) + 0.25 * plane.take(beside, axis)


def light(kind, inverted, planes):
    """native/proofs/Spec/Files.lean, `Space.light`"""
    def color(y, cb, cr):
        r, b = y + 1.402 * (cr - 128), y + 1.772 * (cb - 128)
        return [np.clip(v, 0, 255) for v in (r, (y - 0.299 * r - 0.114 * b) / 0.587, b)]
    if kind in ("gray", "rgb"):
        return planes * (3 // len(planes))
    if kind == "ycc":
        return color(*planes)
    inks = [255 - v for v in color(*planes[:3])] + planes[3:] if kind == "ycck" else planes
    c, m, y, k = inks if inverted else [255 - v for v in inks]
    return [v * k / 255 for v in (c, m, y)]


def turned(pixels, orientation):
    """Exif 2.32, 4.6.4, tag 274: which edges of the picture the first row and the first column are"""
    if orientation > 4:
        pixels = pixels.swapaxes(0, 1)
    return pixels[::-1 if orientation in (3, 4, 7, 8) else 1, ::-1 if orientation in (2, 3, 6, 7) else 1]


def farthest(difference):
    return 0 if np.isnan(difference).all() else np.nanmax(abs(difference))


# ---- Comparisons ----

def levels_difference(photo, other):
    """The first difference to what libjpeg or the writer say, or None"""
    for key in ("w", "h", "bits", "baseline", "progressive", "scans"):
        if key in other and photo[key] != other[key]:
            return key, photo[key], other[key]
    for i, (a, b) in enumerate(zip(photo["components"], other["components"], strict=True)):
        for key in ("across", "down", "squares", "steps", "refined"):
            if key in b and a[key] != b[key]:
                return i, key, a[key], b[key]
        for n, (x, y) in enumerate(zip(a["levels"], b["levels"], strict=True)):
            if x != y:
                return i, "square", n, [(k, v, w) for k, (v, w) in enumerate(zip(x, y)) if v != w][:4]
    return None


def for_ffmpeg(data, photo):
    """Can ffmpeg read such a file? It keeps the products of levels and steps in 16 bits, and uses these for the next square. If
    a component has the identifier 255, it takes this byte in the header of a scan for a marker."""
    named = re.search(b"\xff\xda\0.(?:[\1-\4]|[\2-\4]..|[\3\4].{4}|\4.{6})\xff", data, re.S)
    return photo["bits"] == 8 and not named and all(abs(np.array(c["levels"]) * c["steps"]).max() < 2 ** 15 for c in photo["components"])


def planes_distance(photo, other):
    """How far ffmpeg's samples are away, or None if it doesn't have the planes of this kind. It can't show samples that are
    twice as far from the middle as black and white."""
    kind, planes, (meaning, inverted) = other["kind"], samples(photo, 1), space(photo)
    if not kind or other["faults"] or sum(p.size for p in planes) != len(other["planes"]):
        return None
    if kind == "gbrap" and meaning == "cmyk":
        # ffmpeg mixes these inks. It goes by their names, if there is no Adobe segment.
        planes = [p * planes[3] / 255 for p in planes[:3]] + [np.full_like(planes[3], 255)]
    elif inverted:
        return None
    if kind in ("gbrp", "gbrap"):
        planes = planes[1:3] + planes[:1] + planes[3:]
    theirs = np.frombuffer(other["planes"], np.uint8).astype(float)
    return farthest(np.concatenate([p.ravel() for p in planes]) - theirs)


def pixels_distance(photo, planes, pixels, orientation):
    """How far the pixels of our package are away. A decoder may enlarge each plane smoothly or not."""
    across, down = largest(photo)
    best = np.inf
    for smooth in itertools.product((True, False), repeat=len(planes)):
        full = [enlarge(enlarge(plane, down // c["down"], photo["h"], s, 0), across // c["across"], photo["w"], s, 1)
            for c, plane, s in zip(photo["components"], planes, smooth)]
        best = min(best, farthest(turned(np.stack(light(*space(photo), full), -1), orientation) - pixels))
    return best


# How far the pixels of our package may be away. Contract.lean allows almost 5 levels: 1 for each sample, and 2 for what
# follows from these. The package is closer.
MOST = 3


def rare(photo):
    """Does our package read such a file with libjpeg? Its own reader takes 8 bits per sample, at most 128 scans, and factors
    up to 2, if the first component has all samples."""
    first = photo["components"][0]
    return photo["bits"] != 8 or photo["scans"] > 128 or (len(photo["components"]) > 1 and
        (max(largest(photo)) > 2 or largest(photo) != [first["across"], first["down"]]))


# Libjpeg has these warnings for valid files, too.
WARNINGS = "Warning: unknown JFIF", "Unknown Adobe", "Invalid SOS"
# What our package does with some valid files
NAMED = "takes any segment whose name starts with Adobe for the one with a transform"
OVERFLOWN = "shows samples wrongly that are more than 4 * 256 from the middle, if its own reader reads them"
LATE = "chooses the colors at the first scan, and so before it sees an Adobe segment behind this one"
BEHIND = "takes an Adobe segment behind the last scan for whether the inks are inverted"
# This is a valid file of an unsupported kind, so there should be an error.
IGNORED = "ignores another height behind the first scan (DNL)"
LOST = "drops a color profile between two scans"
# How many files show it
KNOWN = dict.fromkeys([NAMED, OVERFLOWN, LATE, BEHIND, IGNORED, LOST], 0)


def known_difference(data, movie, theirs, ours):
    """Which one of them explains the result of our package? None if nothing has to be explained."""
    p, turn = photo(movie), movie["orientation"]
    assert all(w.startswith(WARNINGS) for w in theirs["warnings"]), theirs["warnings"]
    assert "data" in ours, ours
    pixels = decoded(ours)
    if pixels_distance(p, samples(p), pixels, turn) <= MOST:
        return None
    if pixels_distance({**p, "space": p["space"].replace("false", "true")}, samples(p), pixels, turn) <= MOST:
        return NAMED if re.search(b"Adobe[^\0]", data) else BEHIND
    # Our own reader still looks behind the first scan for whether the inks are inverted. libjpeg doesn't.
    late = {f"{theirs['space']} {str(bool(inverted)).lower()}" for inverted in (theirs["adobe"], space(p)[1])}
    if min(pixels_distance({**p, "space": s}, samples(p), pixels, turn) for s in late) <= MOST:
        return LATE
    distance = pixels_distance(p, samples(p, 4), pixels, turn)
    assert distance <= MOST and not rare(p), distance
    return OVERFLOWN


def check_valid(name, files, movies=None, ask_ffmpeg=lambda data: True):
    """All programs have to read the same in these files. The results say what our package does instead, or None."""
    movies = movies or read(files)
    for i, movie in enumerate(movies):
        assert photo(movie) and movie["sound"], (name, i, photo(movie) or movie)
    asked = [data if ask_ffmpeg(data) and for_ffmpeg(data, photo(movie)) else None for data, movie in zip(files, movies)]
    distances, reasons = collections.defaultdict(list), []
    for i, (data, movie, theirs, planes, ours) in enumerate(zip(files, movies, libjpeg(files), ffmpeg(asked),
            convert(files, format="webp", quality=100))):
        p = photo(movie)
        difference = levels_difference(p, theirs) if "components" in theirs else theirs
        assert not difference, (name, i, difference)
        kind, inverted = space(p)
        # libjpeg chooses the colors at the first scan. So it doesn't see Adobe's segment behind it, which T.872 allows. It also
        # takes other segments whose names begin with Adobe.
        other = b"Adobe\0" in data[data.index(b"\xff\xda"):] or re.search(b"Adobe[^\0]", data)
        assert other or kind == theirs["space"] and (kind not in ("cmyk", "ycck") or inverted == theirs["adobe"]), (name, i, p["space"])
        if planes:
            # It wants all codes that the header of a scan names, also if the scan doesn't need them.
            assert set(planes["faults"]) <= {"decode_sos: ac/dc index out of range"}, (name, i, planes["faults"])
            distance = planes_distance(p, planes)
            if distance is not None:
                distances["ffmpeg"].append(distance)
        if p["bits"] == 8 and largest(p) == [1, 1] and kind == theirs["space"] != "ycck" and theirs["complete"]:
            distances["Pillow"].append(farthest(np.stack(samples(p, 2)) - pillow(data, kind)))
        reasons.append(known_difference(data, movie, theirs, ours))
        if reasons[-1]:
            KNOWN[reasons[-1]] += 1
    # When ffmpeg mixes inks, it rounds two samples, and then rounds down.
    assert all(max(some) <= 2.2 for some in distances.values()), (name, {key: max(some) for key, some in distances.items()})
    text = ", ".join(f"{len(some)} of {key} are at most {max(some):.2f} away" for key, some in distances.items())
    print(f"{name}: {len(files)} files with the levels of libjpeg. Samples: {text}. "
        f"Our package does something else for {len(files) - reasons.count(None)}.")
    return reasons


# ---- Files of the writer ----

def random_size(rng, most):
    return [int(n) for n in rng.integers(1, most + 1, 2)]


def check_random_files(rng, count, drawn):
    # Some are very wide, for long runs of squares without levels.
    sizes = [(int(rng.integers(500, 3000)), int(rng.integers(1, 9))) if i % 50 == 0 else random_size(rng, 40) for i in range(count)]
    made = [random_file(rng, w, h, drawn) for w, h in sizes]
    files = [data for data, _ in made]
    movies = read(files)
    for i, (movie, (_, expected)) in enumerate(zip(movies, made)):
        difference = levels_difference(photo(movie), expected) if photo(movie) else movie
        assert not difference, (i, difference)
    check_valid("random files with " + ("pictures" if drawn else "any levels"), files, movies)


def odd_files():
    """Valid files that programs seldom write: (what is special, the file, does our package do something else?)"""
    color, steps = fixed_picture([(2, 2), (1, 1), (1, 1)])
    baseline = fixed_file(color, steps, 0, SEQUENTIAL)
    extended = fixed_file(color, steps, 1, [([i], 0, 63, 0, 0) for i in range(3)])
    progressive = fixed_file(color, steps, 2, PROGRESSIVE)
    everything, dc, zero, zeros, end = (0, 63, 0, 0), (0, 0, 0, 0), (0, 0, ""), (1, 0xf0, ""), (1, 0, "")
    usual = io.BytesIO()
    Image.fromarray(drawing(np.random.default_rng(5), 40, 24).astype("uint8")).save(usual, "jpeg")
    usual = split(usual.getvalue())
    comment, empty = segment(0xfe, b"text"), segment(0xfe)
    inks = fixed_file(*fixed_picture([(1, 1)] * 4), 0, [([i], 0, 63, 0, 0) for i in range(4)])

    def merged(data, marker):
        """All tables in a single segment"""
        some = [s for s in split(data) if s[1] == marker]
        data = replaced(data, marker, lambda s: segment(marker, b"".join(t[4:] for t in some)))
        return b"".join(s for s in split(data) if s not in some[1:])

    return [
        ("tables in a common segment", merged(merged(baseline, 0xdb), 0xc4), False),
        ("segments without content", behind(baseline, 0xd8, empty + segment(0xdb) + segment(0xc4) + segment(0xe1)), False),
        ("fill bytes in front of all markers", usual[0] + b"".join(b"\xff\xff" + s for s in usual[1:]), False),
        ("fill bytes in front of restart markers", re.sub(rb"(?=\xff[\xd0-\xd7])", b"\xff\xff", fixed_file(color, steps, 0, SEQUENTIAL, 1)), False),
        ("runs of 16 zeros in front of the end of a square", by_hand(0, (everything, [zero, zeros, zeros, zeros, end])), False),
        ("the same in a later scan", by_hand(2, (dc, [zero]), ((1, 63, 0, 1), [(1, 1, "1"), end]), ((1, 63, 1, 0), [(1, 0xf0, "1"), zeros, end])), False),
        ("the same for bits that no level has", by_hand(2, (dc, [zero]), ((1, 63, 0, 13), [end]),
            *[((1, 63, n + 1, n), [zeros, end]) for n in range(12, -1, -1)]), False),
        ("comments and segments of applications between scans", behind(progressive, 0xda, comment + JFIF), False),
        ("tables and comments behind the last scan", behind(baseline, 0xda, comment + steps_segment(0, steps[1]) + empty), False),
        ("other files behind EOI", baseline + baseline + bytes(99), False),
        ("the height again behind the first scan", behind(extended, 0xda, segment(0xdc, b"\0\x18")), False),
        ("typical codes aren't in the file", b"".join(s for s in usual if s[1] != 0xc4), False),
        ("a scan names codes that aren't there, but doesn't need them", replaced(progressive, 0xda, lambda s: put(6, s[6] | 3)(s)), False),
        ("the same steps again before a later scan", behind(progressive, 0xda, steps_segment(0, steps[0])), False),
        ("other steps before the first scan of another component", behind(extended, 0xda, steps_segment(1, [9] * 64)), False),
        ("steps with 16 bits in a progressive file with 8 bits", replaced(progressive, 0xdb, lambda s: steps_segment(0, steps[0], True)), False),
        ("a restart interval of 0", behind(baseline, 0xc0, segment(0xdd, b"\0\0")), False),
        ("a restart interval longer than the scan", behind(baseline, 0xc0, segment(0xdd, b"\xff\xff")), False),
        ("Se is 0 instead of 63", replaced(baseline, 0xda, put(12, 0)), False),
        # The squares behind the edges also have such levels, although nobody sees them.
        ("all bits of the first levels, one after the other", fixed_file(color, steps, 2, [([0, 1, 2], 0, 0, 0, 13),
            *[([0, 1, 2], 0, 0, n + 1, n) for n in range(12, -1, -1)], *[([n], 1, 63, 0, 0) for n in range(3)]]), False),
        ("a sample is for 3 × 4 pixels, and there are more for a color", fixed_file(*fixed_picture([(1, 1), (3, 1), (1, 4)]), 0, SEQUENTIAL), False),
        ("a single pixel", fixed_file(*fixed_picture([(1, 1)] * 3, w=1, h=1), 0, SEQUENTIAL), False),
        ("4 × 2 pixels, and samples for 4 of them", fixed_file(*fixed_picture([(4, 1), (1, 1), (1, 1)], w=4, h=2), 0, SEQUENTIAL), False),
        ("another major version of JFIF", behind(baseline, 0xd8, put(9, 2)(JFIF)), False),
        ("an unknown transform in Adobe's segment", behind(baseline, 0xd8, adobe(9)), False),
        ("an Adobe segment behind the first scan", behind(inks, 0xda, adobe(0)), False),
        ("an Adobe segment behind the last scan", behind(inks, 0xda, adobe(0), 3), True),
        ("a segment with a similar name", behind(inks, 0xd8, segment(0xee, b"AdobeX" + bytes(6))), True),
        ("arithmetic coding in a file without it", behind(baseline, 0xc0, segment(0xcc, b"\0\x10")), False),
        ("codes for a lossless file that no scan needs", behind(extended, 0xd8, segment(0xc4, bytes([3, 1] + [0] * 15 + [16]))), False),
        ("all scans behind the first one are missing", fixed_file(color, steps, 2, PROGRESSIVE[:1]), False),
    ]


def check_odd_files():
    odd = odd_files()
    for (name, _, other), reason in zip(odd, check_valid("unusual files", [data for _, data, _ in odd])):
        assert bool(reason) == other, (name, reason)
    # All markers may have some fill bytes in front of them (T.81, B.1.1.2). libjpeg refuses those of the first one.
    plain = [data for _, data, _ in odd[:3]]
    filled = [b"\xff" * n + data for n, data in enumerate(plain, 1)]
    assert read(filled) == read(plain) and convert(filled, format="png") == convert(plain, format="png")


def check_spaces():
    """All combinations of identifiers, JFIF segments and Adobe segments"""
    identifiers = {1: [(1,), (82,)], 3: [(1, 2, 3), (0, 1, 2), tuple(b"RGB"), tuple(b"rgb"), tuple(b"BGR")], 4: [(1, 2, 3, 4), tuple(b"CMYK")]}
    jfif = [b"", JFIF, segment(0xe0, JFIF[4:-1]), segment(0xe0, b"JFXX\0" + bytes(9)), segment(0xe0, b"JFIF" + bytes(10))]
    others = [b"", adobe(0), adobe(1), adobe(2), adobe(2, 11), adobe(1, 30), adobe(0) + adobe(1), adobe(1) + adobe(0), segment(0xee, b"adobe" + bytes(9))]
    files = []
    for count, names in ((count, names) for count, all_names in identifiers.items() for names in all_names):
        picture = fixed_picture([(1, 1)] * count, names=names, w=8, h=8)
        data = fixed_file(*picture, 0, [(list(range(count)), 0, 63, 0, 0)])
        files += [behind(data, 0xd8, a + b if i % 2 else b + a) for i, (a, b) in enumerate(itertools.product(jfif, others))]
        # JFIF only counts in front of the first scan, and Adobe's segment in front of any scan.
        files.append(behind(fixed_file(*picture, 0, [([i], 0, 63, 0, 0) for i in range(count)]), 0xda, adobe(1) + JFIF))
    # ffmpeg can't find the end of an Adobe segment that is too short, and takes the names CMYK for such a segment.
    check_valid("files with JFIF and Adobe segments", files, ask_ffmpeg=lambda data: False)


def check_metadata():
    data = fixed_file(*fixed_picture([(1, 1)] * 3), 0, SEQUENTIAL)
    profile = ImageCms.ImageCmsProfile(ImageCms.createProfile("sRGB")).tobytes()
    xmp = segment(0xe1, b"http://ns.adobe.com/xap/1.0/\0<x:xmpmeta/>")
    # What is in front of the picture, the orientation, and the profile
    cases = [(exif(n, order), n if 1 <= n <= 8 else 1, None) for n in range(10) for order in ("big", "little")] + [
        (xmp + exif(6), 6, None),
        (exif(6) + exif(3), 6, None),
        (exif(6, name=b"Exif\0\1"), 1, None),
        (exif(6, kind=4), 1, None),
        (exif(6, tag=275), 1, None),
        (icc(profile, [1], 1), 1, profile),
        (icc(profile, [1, 2, 3], 3), 1, profile),
        (icc(profile, [2], 3) + exif(8) + icc(profile, [3, 1], 3), 8, profile),
        (icc(profile, [1], 2) + icc(profile, [2], 2) + icc(b"", [1], 1), 1, None),
        (icc(profile, [1, 3], 3), 1, None),
        (icc(profile, [1, 2, 2], 3), 1, None),
        (icc(profile, [0, 1, 2], 3), 1, None),
        (icc(profile, [1], 1, b"ICC_PROFILE\1"), 1, None),
        (icc(b"", [1], 1), 1, None)]
    files = [(behind(data, 0xd8, more), *expected) for more, *expected in cases]
    files.append((behind(data, 0xda, exif(6) + icc(profile, [1], 1)), 1, None))
    # Between two scans, only a profile with a single part counts.
    scans = fixed_file(*fixed_picture([(1, 1)] * 3), 0, [([i], 0, 63, 0, 0) for i in range(3)])
    late = len(files)
    files += [(behind(scans, 0xda, exif(6) + icc(profile, [1], 1)), 1, profile), (behind(scans, 0xda, icc(profile, [1, 2], 2)), 1, None),
        (behind(behind(scans, 0xd8, icc(profile, [1], 2)), 0xda, icc(profile, [2], 2)), 1, None),
        (behind(scans, 0xda, icc(profile, [1], 1), 2), 1, None)]
    names = [data for data, _, _ in files]
    movies = read(names)
    for i, ((_, orientation, wanted), movie, ours) in enumerate(zip(files, movies, convert(names, format="webp", quality=100))):
        found = bytes(movie["profile"]) if movie["profile"] else None
        with Image.open(io.BytesIO(ours["data"])) as im:
            assert (movie["orientation"], found) == (orientation, wanted), i
            if i == late and "icc_profile" not in im.info:
                KNOWN[LOST] += 1
            else:
                assert im.info.get("icc_profile") == wanted, i
    check_valid("files with orientations and profiles", names, movies)
    # Our own results keep a profile, also if it needs more than one segment.
    for size in (len(profile), 200_000):
        wanted, source = size.to_bytes(4, "big") + profile[4:] + bytes(size - len(profile)), io.BytesIO()
        Image.new("RGB", (8, 8), "red").save(source, "png", icc_profile=wanted)
        [movie] = read([result["data"] for result in convert([source.getvalue()], format="jpeg")])
        assert bytes(movie["profile"]) == wanted, size


# ---- Files of encoders ----

def drawing(rng, w, h):
    """An RGB picture with waves, an edge and some noise"""
    y, x = np.mgrid[:h, :w]
    a = rng.random((4, 3, 1, 1))
    planes = 128 + 80 * np.sin(a[0] * x + a[1] * y) + np.where(a[2] * x > a[3] * y, 40, -40) + rng.normal(0, 4, (3, h, w))
    return np.moveaxis(planes, 0, -1).clip(0, 255)


def pillow_file(rng, pixels):
    im = Image.fromarray(pixels.astype("uint8")).convert(str(rng.choice(["L", "RGB", "RGB", "RGB", "CMYK"])))
    options = {"quality": int(rng.integers(1, 101)), "progressive": bool(rng.integers(2)), "optimize": bool(rng.integers(2))}
    if im.mode == "RGB":
        options["keep_rgb"] = bool(rng.random() < 0.2)
        options["subsampling"] = 0 if options["keep_rgb"] else int(rng.integers(3))
    if rng.random() < 0.3:
        options[str(rng.choice(["restart_marker_blocks", "restart_marker_rows"]))] = int(rng.integers(1, 5))
    if rng.random() < 0.3:
        options["qtables"] = rng.integers(1, 60, (int(rng.integers(1, 2 if im.mode == "L" else 5)), 64)).tolist()
    out = io.BytesIO()
    im.save(out, "jpeg", **options)
    return out.getvalue()


def cjpeg_file(rng, pixels):
    """A file of libjpeg-turbo's program, with more unusual options"""
    h, w, _ = pixels.shape
    kind = str(rng.choice(["-grayscale", "-rgb", "", "", ""]))
    options = ["-quality", str(rng.integers(1, 101)), *([kind] if kind else [])]
    parts = [Part(i, 1, 1, 0) for i in range(1 if kind == "-grayscale" else 3)]
    if not kind:
        # An MCU has at most 10 squares.
        across = parts[0].across = int(rng.integers(1, 5))
        down = parts[0].down = int(rng.integers(1, 1 + min(4, 8 // across)))
        options += ["-sample", f"{across}x{down},1x1,1x1"]
    if rng.random() < 0.3:
        options += ["-restart", f"{rng.integers(1, 9)}B"]
    if rng.random() < 0.3:
        options += ["-optimize"]
    bits = 12 if rng.random() < 0.3 else 8
    with tempfile.TemporaryDirectory() as folder:
        if rng.random() < 0.7:
            picture = Picture(w, h, bits, parts)
            # It takes at most 100 scans.
            scans = progressive_scans(rng, picture, most=3)[0] if rng.random() < 0.7 else sequential_scans(rng, picture)
            Path(folder, "scans").write_text("".join(f"{' '.join(map(str, s.parts))}: {s.first}-{s.last}, {s.high}, {s.low};\n" for s in scans))
            options += ["-scans", f"{folder}/scans"]
        elif rng.random() < 0.5:
            options += ["-progressive"]
        most = 2 ** bits - 1
        source = b"P6 %d %d %d\n" % (w, h, most) + (pixels * most / 255).astype("u1" if bits == 8 else ">u2").tobytes()
        return subprocess.run([LIBJPEG / "cjpeg-static", "-precision", str(bits), *options], input=source, capture_output=True, check=True).stdout


def check_encoders(rng, count):
    def pictures():
        return [drawing(rng, *random_size(rng, 48)) for _ in range(count)]
    check_valid("files of Pillow", [pillow_file(rng, pixels) for pixels in pictures()])
    check_valid("files of cjpeg", [cjpeg_file(rng, pixels) for pixels in pictures()])
    # Our own results come from pictures without losses, and from photos, whose squares can stay as they are.
    for name, kind, options in ("PNG files", "png", {}), ("JPEG files", "jpeg", {"quality": 95, "subsampling": 2}):
        sources = []
        for pixels in pictures():
            sources.append(io.BytesIO())
            Image.fromarray(pixels.astype("uint8")).save(sources[-1], kind, **options)
        files, movies = [], []
        for n, quality in enumerate((1, 30, 75, 90, 98, 100)):
            for wanted, process in ("jpeg", "progressive"), ("baseline-jpeg", "baseline"):
                results = [result["data"] for result in convert([s.getvalue() for s in sources[n::6]], format=wanted, quality=quality)]
                files += results
                movies += read(results)
                assert all(photo(movie)[process] for movie in movies[-len(results):]), wanted
        check_valid(f"our own results from {name}", files, movies)


# ---- Damaged files ----

def broken_files():
    """Files that break a rule each: (the rule, the file)"""
    color, steps = fixed_picture([(2, 2), (1, 1), (1, 1)])
    baseline = fixed_file(color, steps, 0, SEQUENTIAL)
    extended = fixed_file(color, steps, 1, [([i], 0, 63, 0, 0) for i in range(3)])
    progressive = fixed_file(color, steps, 2, PROGRESSIVE)
    restarts = fixed_file(color, steps, 0, SEQUENTIAL, 1)
    everything, dc, ac, zero, end = (0, 63, 0, 0), (0, 0, 0, 0), (1, 63, 0, 0), (0, 0, ""), (1, 0, "")
    small = by_hand(0, (everything, [zero, end]))

    def scan(n, at, *values):
        return replaced(progressive, 0xda, put(at, *values), n)

    def without(data, marker, n=0):
        return replaced(data, marker, lambda s: b"", n)

    def codes(kind, counts, values):
        return replaced(small, 0xc4, lambda s: segment(0xc4, bytes([kind, *counts, *[0] * (16 - len(counts)), *values])))

    def frame(at, *values):
        return replaced(baseline, 0xc0, put(at, *values))

    def picture(factors, scans=SEQUENTIAL, **options):
        return fixed_file(*fixed_picture(factors, **options), 0, scans)

    cases = {
        # Markers and segments
        "each segment begins with a marker": [behind(baseline, 0xc0, b"\0")],
        "a marker isn't FF 00": [behind(baseline, 0xc0, b"\xff\0"), behind(small, 0xda, b"\xff\xff\0")],
        "restart markers count from 0 to 7, and again from 0": [restarts.replace(b"\xff\xd1", b"\xff\xd2", 1)],
        "TEM, SOI and restart markers aren't between segments": [behind(baseline, 0xc0, bytes([0xff, m])) for m in (1, 0xd0, 0xd7, 0xd8)],
        "the length of a segment includes its own two bytes": [behind(baseline, 0xc0, b"\xff\xfe\0\1")],
        "nothing is missing at the end": [baseline[:n] for n in (3, 5, 100, 200, 500, -2, -1)] + [by_hand(0, (everything, [zero])),
            behind(baseline, 0xc0, segment(0xdb, bytes(range(1, 41)))), codes(3, [0, 2], [1]), without(restarts, 0xdd)],
        "a file has one frame, then its scans, and no unknown segments": [replaced(baseline, 0xc0, lambda s: s + s),
            without(small, 0xda).replace(b"\xff\xc0", split(small)[-2] + b"\xff\xc0"),
            *[behind(baseline, 0xc0, segment(marker, b"text")) for marker in (0x02, 0xbf, 0xc8, 0xf0, 0xfd)]],
        "a file has a frame": [b"\xff\xd8\xff\xd9"],
        # Tables
        "steps have one or two bytes": [replaced(baseline, 0xdb, put(4, 0x20))],
        "tables of steps have the numbers 0 to 3": [behind(baseline, 0xdb, steps_segment(4, [1] * 64)), frame(12, 4)],
        "no step is 0": [replaced(baseline, 0xdb, put(9, 0))],
        "codes are for first or for other levels, and have the numbers 0 to 3": [codes(0x20, [1], [0]), codes(0x14, [1], [0])],
        "a table has at most 256 codes": [codes(0, [0] * 8 + [255, 2], [0] * 257)],
        "no code only has ones": [codes(0, [2], [0, 1]), codes(0, [0, 4], [0, 1, 2, 3])],
        "codes for first levels say how many bits there are": [codes(0, [1], [16]), codes(0, [1, 1], [0, 16])],
        "the length of a restart interval has two bytes": [replaced(restarts, 0xdd, lambda s: segment(0xdd, data)) for data in (b"\0\1\0", b"\1")],
        # The frame
        "samples have 8 bits, or 12 in files that aren't baseline": [frame(4, 12), replaced(extended, 0xc1, put(4, 9))],
        "a picture has a width": [frame(7, 0, 0)],
        "a height that only comes behind the first scan": [behind(replaced(extended, 0xc1, put(5, *h)), 0xda, segment(0xdc, lines))
            for h, lines in ((b"\0\0", b"\0\x18"), (b"\0\x18", b"\0\x17"), (b"\0\x20", b"\0\x18"), (b"\xff\xff", b"\0\x18"))],
        "a picture has a height": [frame(5, 0, 0)],
        "a picture has components": [frame(9, 0)],
        "a picture has at least one bit for 32 × 32 pixels": [by_hand(0, (everything, [zero, end]), w=2056)],
        "two components": [picture([(1, 1), (1, 1)], [([0, 1], 0, 63, 0, 0)])],
        "more than four components": [picture([(1, 1)] * 5, [([0, 1, 2, 3], 0, 63, 0, 0), ([4], 0, 63, 0, 0)], names=(1, 2, 3, 4, 5))],
        "a frame header has the length for its components": [replaced(baseline, 0xc0, lambda s: segment(0xc0, data)) for data in
            (split(baseline)[3][4:] + b"\0", split(baseline)[3][4:-3])],
        "each component has its own identifier": [picture([(1, 1)] * 3, names=(1, 2, 2))],
        "sampling factors go from 1 to 4": [frame(11, 0x02), frame(11, 0x51)],
        "sampling factors that aren't divisors of the largest one": [picture([(3, 1), (2, 1), (1, 1)]), picture([(1, 2), (1, 1), (1, 3)])],
        "lossless JPEG": [frame(1, 0xc3)],
        "arithmetic coding": [replaced(extended, 0xc1, put(1, 0xc9))],
        "hierarchical JPEG": [frame(1, 0xc5), behind(baseline, 0xdb, segment(0xde, split(baseline)[3][4:]))],
        # The headers of scans
        "a scan has one to four components": [replaced(baseline, 0xda, put(4, n)) for n in (0, 5)],
        "a scan header has the length for its components": [replaced(baseline, 0xda, put(4, 2))],
        "the components of a scan have the order of the frame": [replaced(baseline, 0xda, change) for change in
            (put(5, 9), put(5, 2, 0x11, 1, 0), put(7, 1))],
        "codes have the numbers 0 to 3, or 0 and 1 in baseline files": [replaced(codes(2, [1], [0]), 0xda, put(6, 0x20)),
            replaced(extended, 0xda, put(6, 4))],
        "an MCU of several components has at most 10 squares": [picture([(3, 3), (1, 1), (1, 1)])],
        "a sequential scan has all bits of all levels": [replaced(baseline, 0xda, change) for change in (put(11, 1), put(12, 5), put(13, 1))],
        "a progressive scan has the first level, or some others of a single component": [scan(0, 12, 1), scan(0, 11, 1, 5), scan(1, 7, 6, 5), scan(1, 8, 64)],
        "a scan leaves out at most 13 bits": [scan(1, 9, 0x0e)],
        "a later scan adds one bit": [scan(5, 9, 0x20), scan(5, 9, 0x12)],
        "the first level comes before the others (G.1.1.1.1)": [without(progressive, 0xda)],
        "each level has a first scan, and then one for each missing bit (G.1.1.1.2)": [without(progressive, 0xda, 1), scan(5, 9, 0x10),
            replaced(progressive, 0xda, lambda s: s + s, 1), replaced(extended, 0xda, lambda s: s + s)],
        "the steps of a component come before its scans": [without(baseline, 0xdb, 1)],
        "a component has the same steps in all of its scans (B.2.2)": [behind(progressive, 0xda, steps_segment(0, [40] * 64))],
        "baseline files have steps up to 255 (Table B.4)": [replaced(baseline, 0xdb, lambda s: steps_segment(0, [256] * 64, True))],
        "the codes of a scan come before it": [without(progressive, 0xc4), replaced(extended, 0xda, put(6, 0x33))],
        "the number of lines is right behind the first scan": [replaced(extended, 0xda, lambda s: segment(0xdc, b"\0\x18") + s),
            behind(extended, 0xda, segment(0xdc, b"\0\x18"), 1)],
        "the number of lines has two bytes": [behind(extended, 0xda, segment(0xdc, data)) for data in (b"\x18", b"\0\x18\0")],
        "the number of lines isn't 0": [behind(extended, 0xda, segment(0xdc, b"\0\0"))],
        "each component has a scan": [without(extended, 0xda, 1)],
        "in the end, first levels lack at most 10 bits, or 14 if samples have 12": [by_hand(2, ((0, 0, 0, 11), [(0, 1, "0")]))],
        # The data of scans
        "each code is in its table": [by_hand(0, (everything, [zero, (None, None, "1" * 16)]))],
        "the first level has at most 11 bits, or 15 if samples have 12": [
            by_hand(0, (everything, [(0, 11, "1" + "0" * 10), end])),
            by_hand(0, (everything, [(0, 10, "0" * 10), end, (0, 1, "0"), end, (0, 1, "0"), end]), w=24),
            by_hand(1, (everything, [(0, 15, "1" + "0" * 14), end]), bits=12),
            by_hand(2, ((0, 0, 0, 1), [(0, 10, "1" * 10)]))],
        "only progressive files have a common end of several squares": [by_hand(0, (everything, [zero, (1, 0x10, "0")]))],
        "16 zeros aren't the end of a square": [
            by_hand(0, (everything, [zero] + [(1, 0xf0, "")] * 4)),
            by_hand(2, (dc, [zero]), ((1, 16, 0, 0), [(1, 0xf0, "")])),
            by_hand(2, (dc, [zero]), ((1, 16, 0, 1), [end]), ((1, 16, 1, 0), [(1, 0xf0, "")]))],
        "other levels have at most 10 bits, or 14 if samples have 12": [
            by_hand(0, (everything, [zero, (1, 11, "1" + "0" * 10), end])),
            by_hand(1, (everything, [zero, (1, 15, "1" + "0" * 14), end]), bits=12),
            by_hand(2, (dc, [zero]), ((1, 63, 0, 1), [(1, 10, "1" + "0" * 9), end]))],
        "no square has more levels than its scan": [
            by_hand(0, (everything, [zero] + [(1, 0xf1, "1")] * 4)),
            by_hand(2, (dc, [zero]), ((1, 5, 0, 0), [(1, 0x51, "1")])),
            by_hand(2, (dc, [zero]), ((1, 5, 0, 1), [end]), ((1, 5, 1, 0), [(1, 0x51, "1")]))],
        "a later scan has a single bit of each level": [by_hand(2, (dc, [zero]), ((1, 5, 0, 1), [end]), ((1, 5, 1, 0), [(1, 0x02, "10"), end]))],
        "a common end of squares is inside of a restart interval": [by_hand(2, (dc, [zero]), (ac, [(1, 0x10, "0")]))],
        "there is nothing behind the last square of a restart interval": [behind(small, 0xda, b"\0"), behind(baseline, 0xda, bytes(99)),
            behind(baseline, 0xc0, segment(0xdd, b"\0\1")), restarts.replace(b"\xff\xd1", b"\0\0\xff\xd1", 1)],
        "a scan has all restart intervals": [replaced(restarts, 0xda, lambda s: s[:s.rindex(b"\xff\xd4")])],
        "a restart marker is between two restart intervals": [behind(small, 0xda, b"\xff\xd0"), behind(restarts, 0xda, b"\xff\xd5")],
    }
    return [(rule, data) for rule, some in cases.items() for data in some]


# T.81 has these rules, but libjpeg reads files that break them without a warning, at least some of them.
UNNOTICED = {
    "a marker isn't FF 00", "TEM, SOI and restart markers aren't between segments", "the length of a segment includes its own two bytes",
    "no step is 0", "samples have 8 bits, or 12 in files that aren't baseline", "a height that only comes behind the first scan",
    "two components", "sampling factors that aren't divisors of the largest one", "each component has its own identifier",
    "codes have the numbers 0 to 3, or 0 and 1 in baseline files",
    "each level has a first scan, and then one for each missing bit (G.1.1.1.2)", "a component has the same steps in all of its scans (B.2.2)",
    "baseline files have steps up to 255 (Table B.4)", "the number of lines is right behind the first scan",
    "the number of lines has two bytes", "the number of lines isn't 0", "each component has a scan",
    "in the end, first levels lack at most 10 bits, or 14 if samples have 12",
    "the first level has at most 11 bits, or 15 if samples have 12", "only progressive files have a common end of several squares",
    "16 zeros aren't the end of a square", "other levels have at most 10 bits, or 14 if samples have 12",
    "no square has more levels than its scan", "a common end of squares is inside of a restart interval",
    "there is nothing behind the last square of a restart interval", "a restart marker is between two restart intervals",
}
# Our package also ignores warnings about these. Some cameras write a few bytes too many, and some old files
# don't say that a scan has all levels. It reads arithmetic coding with libjpeg, and almost any bytes are such codes.
TOLERATED = UNNOTICED | {"each segment begins with a marker", "a sequential scan has all bits of all levels", "arithmetic coding"}


def verdict(movie):
    """The rule that a file breaks, or None"""
    return None if "steps" in movie else next(iter(movie.values()))


def check_broken_files():
    broken = broken_files()
    files = [data for _, data in broken]
    unnoticed = set()
    for (rule, _), movie, theirs, ours in zip(broken, read(files), libjpeg(files), convert(files, format="png")):
        assert verdict(movie) == rule, (rule, movie if verdict(movie) else "valid")
        if "error" not in theirs and not theirs["warnings"]:
            unnoticed.add(rule)
        assert "error" in ours or rule in TOLERATED, rule
        if "unsupported" in movie and ours.get("error") not in common.REASONS:
            assert rule == "a height that only comes behind the first scan", (rule, ours.get("error"))
            KNOWN[IGNORED] += 1
    assert unnoticed == UNNOTICED, unnoticed ^ UNNOTICED
    # The largest size needs gigabytes, if a program makes room for all squares. So only the definition gets it.
    color, steps = fixed_picture([(1, 1)] * 3)
    for process, scans in (0, SEQUENTIAL), (2, PROGRESSIVE):
        data = replaced(fixed_file(color, steps, process, scans), 0xc0 + process, put(5, *b"\xff\xff\xff\xff"))
        assert verdict(*read([data])) == "a picture has at least one bit for 32 × 32 pixels"
    text = "".join(path.read_text() for path in (ROOT / "native/proofs/Spec").glob("Jpeg*.lean"))
    rules = set(re.findall(r'\b(?:rule|supported|damaged|undefined) "([^"]+)"', text))
    # Files without SOI don't come to readJpeg, and only results have to keep the other rules.
    rules -= {"a file begins with SOI", "the last byte is filled up with ones",
        "the names of the components are 1, 2 and 3 (T.871, 10)", "a finished picture has all bits of all levels"}
    assert rules == {rule for rule, _ in broken}, rules ^ {rule for rule, _ in broken}
    print(f"broken files: {len(files)} files for {len(rules)} rules. libjpeg reads some files that break {len(unnoticed)} of them.")


def side(data):
    """The larger side of a picture, from its header"""
    m = re.search(rb"\xff[\xc0-\xc2]...(..)(..)", data, re.S)
    return max(int.from_bytes(m[1], "big"), int.from_bytes(m[2], "big")) if m else 0


def check_changes(rng, count):
    """Change some bytes at random. libjpeg has to find a fault if there is one."""
    files = [random_change(rng, pillow_file(rng, drawing(rng, *random_size(rng, 32))) if i % 2 else
        random_file(rng, *random_size(rng, 24), i % 4 == 0)[0]) for i in range(count)]
    movies = read(files)
    # Some sizes are far too large for so few bytes. libjpeg would still make room for all levels.
    kept = [i for i, data in enumerate(files) if not verdict(movies[i]) or side(data) < 100]
    files, movies = [files[i] for i in kept], [movies[i] for i in kept]
    unnoticed = collections.Counter()
    for i, (movie, theirs) in enumerate(zip(movies, libjpeg(files))):
        if verdict(movie) and "error" not in theirs and not theirs["warnings"]:
            unnoticed[verdict(movie)] += 1
    assert set(unnoticed) <= UNNOTICED, set(unnoticed) - UNNOTICED
    assert all(ours.get("error") in common.REASONS for ours in convert([data for data, movie in zip(files, movies) if "unsupported" in movie]))
    valid = [i for i, movie in enumerate(movies) if not verdict(movie)]
    print(f"changed files: {len(files)} files, {len(valid)} of them are still valid. libjpeg overlooks faults of {unnoticed.total()} others.")
    # ffmpeg only finds a restart marker if the unused bits in front of it are all the same.
    check_valid("changed files that are still valid", [files[i] for i in valid], [movies[i] for i in valid], lambda data: b"\xff\xd0" not in data)


CHECKS = {
    "changes": lambda: check_changes(np.random.default_rng(4), 600),
    "levels": lambda: check_random_files(np.random.default_rng(1), 200, False),
    "pictures": lambda: check_random_files(np.random.default_rng(2), 200, True),
    "encoders": lambda: check_encoders(np.random.default_rng(3), 40),
    "spaces": check_spaces,
    "metadata": check_metadata,
    "odd": check_odd_files,
    "broken": check_broken_files,
}


def result_of(name):
    """What a check prints, and how often it saw each known difference"""
    KNOWN.update(dict.fromkeys(KNOWN, 0))
    with contextlib.redirect_stdout(io.StringIO()) as text:
        CHECKS[name]()
    return text.getvalue(), KNOWN


def main(names):
    build()
    seen = collections.Counter()
    with multiprocessing.get_context("fork").Pool(CPUS) as pool:
        for text, known in pool.imap(result_of, names or CHECKS, 1):
            print(text, end="", flush=True)
            seen.update(known)
    for reason in KNOWN:
        assert seen[reason] or names, f"not seen any more, so take it off the list: {reason}"
        print(f"Our package {reason} ({seen[reason]} files).")


if __name__ == "__main__":
    main(sys.argv[1:])
