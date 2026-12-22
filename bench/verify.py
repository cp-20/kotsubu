"""Validate emitted bytes and compare them to an independent decoded reference."""
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path
import sys

import cairosvg
import numpy as np
from PIL import Image
from skimage.metrics import structural_similarity

HERE = Path(__file__).resolve().parent


def webp_modes(data):
    """Read actual WebP bitstream tags, including every ANMF payload."""
    if data[:4] != b"RIFF" or data[8:12] != b"WEBP" or int.from_bytes(data[4:8], "little") + 8 != len(data):
        raise ValueError("Invalid WebP container")

    def frames(start, end):
        while start < end:
            if start + 8 > end:
                raise ValueError("Truncated chunk")
            tag = data[start:start+4]
            size = int.from_bytes(data[start+4:start+8], "little")
            body = start + 8
            start = body + size + (size % 2)
            if start > end:
                raise ValueError("Truncated payload")
            if tag == b"ANMF":
                nested = list(frames(body + 16, body + size))
                if len(nested) != 1:
                    raise ValueError("Missing frame image")
                yield nested[0]
            elif tag in (b"VP8 ", b"VP8L"):
                yield tag == b"VP8L"

    return list(frames(12, len(data)))


def decode(data, target, svg):
    if svg:
        data = cairosvg.svg2png(bytestring=data, output_width=target[0], output_height=target[1])
    with Image.open(BytesIO(data)) as img:
        count = getattr(img, "n_frames", 1)
        loops = img.info.get("loop", 1)
        if img.format == "GIF" and "loop" in img.info and loops:
            # GIF stores extra repeats. The WebP field counts total plays.
            loops += 1
        frames, durations = [], []
        for i in range(count):
            img.seek(i)
            frame = img.convert("RGBA")
            if tuple(target) != img.size:
                frame = frame.resize(target, Image.Resampling.LANCZOS)
            frames.append(frame)
            durations.append(img.info.get("duration", 0))
        return dict(frames=frames, durations=durations, loops=loops, size=list(img.size))


def composites(frame):
    # Examine both black and white mattes so lost transparency affects the
    # score, but RGB hidden by alpha zero cannot dominate it.
    result = []
    for bg in ("black", "white"):
        flat = Image.new("RGB", frame.size, bg)
        flat.paste(frame, mask=frame.getchannel("A"))
        result.append(np.asarray(flat))
    return result


def compare(a, b):
    scores = []
    for left, right in zip(a, b, strict=True):
        if np.array_equal(left, right):
            scores.append(1.0)
        else:
            scores.append(structural_similarity(left, right, data_range=255, channel_axis=2))
    return sum(scores) / len(scores)


def inspect(data, item, source, references, content_type):
    target = item["target"]
    result = decode(data, target, content_type == "image/svg+xml")
    flags = []
    count = len(result["frames"])
    mode = "source"
    if content_type == "image/webp":
        modes = webp_modes(data)
        if not modes or len(modes) != count:
            raise ValueError("WebP frame count disagrees with decoder")
        mode = "lossless" if all(modes) else "mixed" if any(modes) else "lossy"
        if result["size"] != target:
            flags.append("dimensions")
    if count != item["frames"]:
        flags.append("frames")
    elif count > 1 and result["durations"] != source["durations"]:
        flags.append("durations")
    if item["frames"] > 1 and result["loops"] != source["loops"]:
        flags.append("loops")
    score = None
    if count == item["frames"]:
        scores = [compare(reference, composites(frame))
                  for reference, frame in zip(references, result["frames"], strict=True)]
        score = round(float(np.mean(scores)), 6)
    return dict(mode=mode, flags=flags, frames=count, duration=sum(result["durations"]),
                loops=result["loops"] if count > 1 else None, ssim=score, size=result["size"])


def verify(root):
    measurement = json.loads((root / "measure.json").read_text())
    for item in measurement["cases"]:
        source_data = (HERE / "fixtures" / item["file"]).read_bytes()
        assert sha256(source_data).hexdigest() == item["sha256"]
        source = decode(source_data, item["target"], item["group"] == "svg")
        item["duration"] = sum(source["durations"])
        item["loops"] = source["loops"] if item["frames"] > 1 else None
        references = [composites(frame) for frame in source["frames"]]
        cache = {}
        for row in (r for r in measurement["rows"] if r["id"] == item["id"]):
            key = f"{item['id']}.{row['q']}.{row['engine']}"
            data = (root / "outputs" / key).read_bytes()
            assert sha256(data).hexdigest() == row["sha256"] and len(data) == row["bytes"]
            if row["status"] != 200:
                row.update(mode=None, flags=["conversion"], frames=None, duration=None,
                           loops=None, ssim=None, size=None)
            else:
                if row["action"] == "original":
                    assert data == source_data
                elif row["action"] == "svg":
                    assert row["type"] == "image/svg+xml" and item["group"] == "svg"
                else:
                    assert row["action"] == "encoded" and row["type"] == "image/webp"
                if row["engine"] == "keep" and row["action"] != "original":
                    assert len(data) < item["bytes"]
                cache_key = (row["sha256"], row["type"])
                if cache_key not in cache:
                    cache[cache_key] = inspect(data, item, source, references, row["type"])
                row.update(cache[cache_key])
                if row["q"] == 100 and row["mode"] in ("mixed", "lossy"):
                    row["flags"] = row["flags"] + ["lossy-q100"]
            if row["engine"] in ("keep", "kotsubu") and row["flags"]:
                raise ValueError(f"{key} failed validation: {row['flags']}")
    (root / "verified.json").write_text(json.dumps(measurement, separators=(",", ":"), allow_nan=False) + "\n")
    print("Verified", len(measurement["rows"]), "outputs")
    for engine in ["kotsubu", "keep", "v208", "v215"]:
        rows = [r for r in measurement["rows"] if r["engine"] == engine]
        print(engine, {k: sum(k in r["flags"] for r in rows) for k in sorted({f for r in rows for f in r["flags"]})})


if __name__ == "__main__":
    verify(HERE / "local" / ("smoke" if "--smoke" in sys.argv else "run"))
