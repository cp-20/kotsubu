"""What native/proofs/Spec says about files, to compare it with other programs."""
import json
import os
import subprocess
import tempfile
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
SHOW = ROOT / "build/native/lake/bin/show"


def run(command, files):
    """Give files to a program that prints a line of JSON for each of them."""
    lines = []
    with tempfile.TemporaryDirectory() as folder:
        names = []
        for i, data in enumerate(files):
            names.append(os.path.join(folder, str(i)))
            Path(names[-1]).write_bytes(data)
        # A command line can't have any length.
        for at in range(0, len(names), 200):
            lines += subprocess.run([*command, *names[at:at + 200]], check=True, capture_output=True, text=True).stdout.splitlines()
    assert len(lines) == len(files)
    return [json.loads(line) for line in lines]


def read(files):
    """What the definitions say about files, each given as bytes. native/proofs/Show.lean describes the results."""
    return run([SHOW], files)


def convert(files, **options):
    """Convert files with the package in dist. The results have `data`, or `error` with the code."""
    results = []
    for at in range(0, len(files), 200):
        with tempfile.TemporaryDirectory() as out:
            some = run(["node", ROOT / "native/test/readers/convert.mjs", json.dumps(options), out], files[at:at + 200])
            for i, result in enumerate(some):
                if "error" not in result:
                    result["data"] = Path(out, str(i)).read_bytes()
            results += some
    return results


# Why our package may refuse a file of an unsupported kind (`Request.Reason` in Contract.lean). If a file is damaged, it can
# give any reason.
REASONS = "UNSUPPORTED_FORMAT", "LIMIT_EXCEEDED"


def pixels(step):
    """The pixels of a step as rows of (r, g, b, a), multiplied with alpha, from 0 to 255"""
    p = step["pixels"]
    values = [Fraction(v) for v in p["pixels"]]
    each = [tuple(values[i:i + 4]) for i in range(0, len(values), 4)]
    return [each[y * p["w"]:(y + 1) * p["w"]] for y in range(p["h"])]


def screens(movie):
    """What the screen shows after each step"""
    clear = (Fraction(0),) * 4
    screen = [[clear] * movie["w"] for _ in range(movie["h"])]
    result = []
    for step in movie["steps"]:
        x0, y0, w, h = step["place"]
        before = [row[:] for row in screen]
        for y, row in enumerate(pixels(step)):
            for x, p in enumerate(row):
                behind = screen[y0 + y][x0 + x]
                screen[y0 + y][x0 + x] = tuple(v + b * (255 - p[3]) / 255 for v, b in zip(p, behind)) if step["front"] else p
        result.append([row[:] for row in screen])
        if step["after"] == "restore":
            screen = before
        elif step["after"] == "clear":
            for y in range(y0, y0 + h):
                screen[y][x0:x0 + w] = [clear] * w
    return result
