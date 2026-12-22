"""Build a small, redistributable workload without network access or user files."""
from hashlib import sha256
from importlib.resources import files
from io import BytesIO
import json
import math
from pathlib import Path

import numpy as np
from PIL import Image, ImageDraw

ROOT = Path(__file__).resolve().parent / "fixtures"
PALETTE = ["#12243b", "#006c79", "#40c7ab", "#ffd166", "#f56954", "#fcf7e9", "#7683f2", "#f892b8"]


def photograph(name):
    path = files("skimage.data").joinpath(name + (".jpg" if name == "rocket" else ".png"))
    with Image.open(BytesIO(path.read_bytes())) as img:
        return img.convert("RGB")


def graphic(number, w, h):
    if number == 3:
        y, x = np.mgrid[:h, :w]
        return Image.fromarray(np.stack([150 + np.sin(x / 42) * 99, y * 238 / h,
                                         x * 238 / w, (x + y) * 255 / (w + h)], 2).astype("uint8"))
    img = Image.new("RGBA", (w, h), "#00000000" if number % 2 == 0 else PALETTE[5])
    pen = ImageDraw.Draw(img)
    if number < 2:
        for i in range(8):
            x = w * (0.5 + math.sin(i * math.pi / 4) * 0.3)
            y = h * (0.5 + math.cos(i * math.pi / 4) * 0.3)
            r = w * 0.14
            pen.ellipse((x - r, y - r, x + r, y + r), PALETTE[i])
        pen.polygon([(w * 0.4, h * 0.44), (w * 0.65, h * 0.5), (w * 0.4, h * 0.56)], PALETTE[0])
    elif number in (2, 4):
        for i in range(32):
            for j in range(32):
                if (i ^ (j * 3)) % 7:
                    pen.rectangle((i*w//32, j*h//32, (i+1)*w//32-1, (j+1)*h//32-1),
                                  PALETTE[(i ^ j) % 8])
        return img.quantize(16, method=Image.Quantize.FASTOCTREE)
    else:
        pen.rectangle((0, 0, w, h // 10), PALETTE[0])
        for i in range(12):
            x, y = (i % 3) * w // 3 + w // 50, h // 7 + (i // 3) * h // 5
            pen.rounded_rectangle((x, y, x + w * 0.29, y + h * 0.17), w // 75, PALETTE[i % 4 + 1])
            for j in range(3):
                pen.rectangle((x + 8, y + 9 + 10 * j, x + w // (6 + j) + i, y + 13 + 10 * j), PALETTE[5])
        if number == 7:
            return img.convert("RGB")
    return img


def animated(number, edge, count, rich):
    if rich and number >= 6:
        photo = photograph(("chelsea", "coffee")[number - 6])
        photo = photo.resize((edge * 3 // 2, edge), Image.Resampling.LANCZOS)
        for i in range(count):
            x = i * edge // (2 * count)
            yield photo.crop((x, 0, x + edge, edge)).quantize(128, dither=Image.Dither.NONE)
        return
    palette = [0, 0, 0] + [int(color[i:i+2], 16) for color in PALETTE for i in (1, 3, 5)]
    for i in range(count):
        frame = Image.new("P", (edge, edge), 0 if number % 2 == 0 else 1)
        frame.putpalette(palette)
        draw = ImageDraw.Draw(frame)
        rings = 1 + (number % 3) + (3 if rich else 0)
        for ring in range(rings):
            d = edge * (ring + 1) * 0.40 / rings
            for p in range(3 + ring * 2):
                angle = 2 * math.pi * (i / count * (-1)**ring + p / (3 + ring * 2)) + 0.4 * ring
                x = edge / 2 + math.sin(angle) * d
                y = edge / 2 + math.cos(angle) * d
                radius = max(2, edge // (10 + 2 * rings) - p % 3)
                draw.ellipse((x - radius, y - radius, x + radius, y + radius), 2 + (p + ring) % 7)
        yield frame


def save_gif(path, number, edge, frames, rich):
    first, *rest = animated(number, edge, frames, rich)
    transparent = number % 2 == 0 and not (rich and number >= 6)
    options = {"transparency": 0} if transparent else {}
    first.save(path, save_all=True, append_images=rest, optimize=False,
               duration=[40 + (i % 3) * 20 for i in range(frames)],
               loop=0 if number % 3 else 3, disposal=(2 if number % 4 == 0 else 3) if transparent else 1,
               **options)


def vector(number):
    if number < 3:
        shapes = [f'<circle cx="{7 + 11*(n%3)}" cy="{7 + 11*(n//3)}" r="5" fill="{PALETTE[n%8]}"/>'
                  for n in range(1 + 4 * number)]
        return '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 36 36">' + "".join(shapes) + "</svg>"
    parts = ['<svg xmlns="http://www.w3.org/2000/svg" width="384" height="384" viewBox="0 0 384 384">',
             '<rect width="384" height="384" fill="#fcf7e9" />']
    for n in range(8 * (number - 2)**2):
        x, y = 12 + (n * 73) % 360, 12 + (n * 131) % 360
        parts.append(f'  <circle cx="{x}" cy="{y}" r="{7 + n % 13}" fill="{PALETTE[n%8]}" />')
    parts.append("</svg>")
    return "\n".join(parts)


def generate():
    ROOT.mkdir(exist_ok=True)
    cases = []

    def add(group, path, divisor, svg_size=None):
        data = path.read_bytes()
        if svg_size:
            w = h = svg_size
            frames = 1
        else:
            with Image.open(path) as img:
                w, h = img.size
                frames = getattr(img, "n_frames", 1)
        assert w % divisor == h % divisor == 0 and 0 < len(data) <= 8 << 20
        cases.append(dict(id=path.stem, group=group, file=path.name, width=w, height=h, frames=frames,
                          target=[w // divisor, h // divisor], bytes=len(data), sha256=sha256(data).hexdigest()))

    photos = ["astronaut", "coffee", "camera", "chelsea", "rocket", "grass", "brick", "gravel"]
    for i, name in enumerate(photos):
        image = photograph(name)
        for ext, group in [("jpg", "jpeg"), ("png", "photo-png")]:
            path = ROOT / f"{ext}-{name}.{ext}"
            divisor = [4, 2, 1, 3, 4, 8, 2, 4][i]
            w, h = image.size
            cropped = image.crop((0, 0, w - w % divisor, h - h % divisor))
            params = dict(progressive=bool(i % 2), quality=92, subsampling=i % 3) if ext == "jpg" else {}
            cropped.save(path, **params)
            add(group, path, divisor)
    for i, (w, h, scale) in enumerate([(64, 64, 1), (128, 128, 2), (256, 256, 4), (480, 288, 3),
                                      (512, 512, 4), (960, 600, 4), (1024, 768, 2), (1600, 900, 5)]):
        path = ROOT / f"graphic-{i + 1}.png"
        graphic(i, w, h).save(path)
        add("graphics", path, scale)
    for rich in (False, True):
        group = "gif-long" if rich else "gif-short"
        for i in range(8):
            path = ROOT / f"{group}-{i + 1}.gif"
            edge = ([96, 128, 144, 160, 192, 224, 160, 192] if rich else [32, 48, 64, 64, 96, 128, 128, 160])[i]
            frames = ([16, 24, 32, 40, 48, 24, 16, 24] if rich else [3, 4, 5, 6, 7, 8, 10, 12])[i]
            save_gif(path, i, edge, frames, rich)
            add(group, path, 2 if rich or i >= 4 else 1)
            assert cases[-1]["frames"] == frames
    for i in range(8):
        path = ROOT / f"vector-{i + 1}.svg"
        path.write_text(vector(i), encoding="utf8")
        add("svg", path, 1 if i < 3 else 3, 36 if i < 3 else 384)

    assert len({c["id"] for c in cases}) == len(cases) == 48
    (ROOT / "cases.json").write_text(json.dumps(cases, indent=2) + "\n")
    print(f"Generated {len(cases)} inputs ({sum(c['bytes'] for c in cases):,} bytes)")


if __name__ == "__main__":
    generate()
