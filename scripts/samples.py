"""Draw the small pictures which warmUp() converts.
usage: python3 scripts/samples.py > src/engine/samples.mjs

They only have to reach the code that common conversions run. Each comment
names what would be left out without the picture. Pillow is the only
dependency (see native/test/requirements.txt)."""
from base64 import b64encode
from io import BytesIO
from math import cos, sin
from random import Random

from PIL import Image, ImageDraw, ImageFilter

random = Random(3)
CLEAR, WHITE = (0, 0, 0, 0), (255, 255, 255, 255)


def scene(size, time=0.0, noise=5):
    """Like a photo: smooth shapes, hard edges, some texture and a plain quarter."""
    img = Image.new("RGB", (size, size))
    for y in range(size):
        for x in range(size):
            if x < size / 2 <= y:
                color = 180, 200 - x // 8, 220
            else:
                u, v, n = x / size, y / size, random.randint(-noise, noise)
                color = (120 + 90 * sin(5 * u + time) + n, 110 + 80 * cos(4 * v + 3 * u) + n, 90 + 100 * u * v + n)
            img.putpixel((x, y), tuple(int(max(0, min(255, c))) for c in color))
    pen, s = ImageDraw.Draw(img), size / 100
    pen.ellipse([55 * s, 50 * s, 95 * s, 90 * s], (230, 170, 60))
    pen.rectangle([55 * s, 10 * s, 90 * s, 40 * s], "white")
    for x in range(58, 90, 8):
        pen.rectangle([x * s, 10 * s, (x + 3) * s, 40 * s], "black")
    return img


def face(size, back, smooth=True):
    """Like an emoji: few colors and long runs."""
    n = size * 4 if smooth else size
    img = Image.new("RGBA", (n, n), back)
    pen, s = ImageDraw.Draw(img), n / 64
    pen.ellipse([2 * s, 2 * s, 62 * s, 62 * s], (255, 204, 77, 255))
    for x in 18, 37:
        pen.ellipse([x * s, 18 * s, (x + 9) * s, 31 * s], (102, 69, 0, 255))
    pen.pieslice([16 * s, 26 * s, 48 * s, 54 * s], 0, 180, (102, 69, 0, 255))
    return img.resize((size, size), Image.Resampling.BOX) if smooth else img


def cutout(size):
    mask = Image.new("L", (size, size))
    ImageDraw.Draw(mask).ellipse([2, 2, size - 3, size - 3], 255)
    img = scene(size, 1.0, 3)
    img.putalpha(mask.filter(ImageFilter.GaussianBlur(1)))
    return img


def wink(step):
    img = face(64, CLEAR, smooth=False)
    x, y = 24 + 3 * step, 40 - step
    ImageDraw.Draw(img).ellipse([x, y, x + 10, y + 8], (230 - 20 * step, 40 + 30 * step, 60, 255))
    return img


def save(img, kind, **options):
    file = BytesIO()
    img.save(file, kind, **options)
    return file.getvalue()


def movie(frames, **options):
    return save(frames[0], "GIF", save_all=True, append_images=frames[1:], duration=50, loop=0, **options)


SVG = b"""<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 36 36"><path fill="#FFCC4D" d="M36 18c0 9.941-8.059 18-18 \
18S0 27.941 0 18 8.059 0 18 0s18 8.059 18 18"/><ellipse fill="#664500" cx="12" cy="13.5" rx="2.5" ry="3.5"/><path \
fill="#664500" d="M18 22c-3.6 0-6-.4-9-1-.7-.1-2 0-2 2 0 4 4.6 9 11 9s11-5 11-9c0-2-1.3-2.1-2-2-3 .6-5.4 1-9 1z"/></svg>"""

# Everything which leads to the general reader and is common in drawings.
DRAWING = b"""<?xml version="1.0"?><svg xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" \
viewBox="0 0 48 48" width="48" height="48"><title>a</title><defs><linearGradient id="a" x1="0" y1="0" x2="1" y2="1"><stop \
offset="0" stop-color="#08f"/><stop offset="1" stop-color="#fff" stop-opacity=".4"/></linearGradient><radialGradient id="b" \
cx="24" cy="24" r="20" gradientUnits="userSpaceOnUse"><stop offset=".2" stop-color="red"/><stop offset="1" \
style="stop-color:#ff0"/></radialGradient><clipPath id="c"><circle cx="24" cy="24" r="20"/></clipPath><path id="d" \
d="M4 40q8-8 16 0t16 0"/></defs><g clip-path="url(#c)" transform="rotate(9 24 24)"><path fill="url(#a)" d="M0 0h48v48H0z"/>\
<circle fill="url(#b)" cx="20" cy="18" r="12"/></g><g style="fill:none;stroke:#024;stroke-width:3" stroke-linecap="round" \
opacity=".8"><use xlink:href="#d"/><path d="M8 30 20 12C24 6 30 9 34 20A9 7 0 0 1 40 32" stroke-dasharray="6 3" \
stroke-linejoin="round"/></g><rect x="30" y="4" width="14" height="9" rx="3" fill="#0a5" fill-rule="evenodd"/>\
<polygon points="4,4 12,4 8,11"/></svg>"""

samples = [
    ("RGB and the lossy encoder", 32, save(scene(40), "PNG", optimize=True)),
    ("soft alpha", 32, save(cutout(40), "PNG", optimize=True)),
    ("alpha with runs", 32, save(face(64, CLEAR), "PNG", optimize=True)),
    ("RGB with runs", 32, save(face(64, WHITE, smooth=False).convert("RGB"), "PNG", optimize=True)),
    ("palettes", 32, save(face(44, CLEAR).convert("P", palette=Image.Palette.ADAPTIVE, colors=12), "PNG", optimize=True)),
    ("large smooth areas", 96, save(scene(96, 0.0, 2), "JPEG", quality=70, subsampling=2)),
    ("progressive JPEG", 32, save(scene(64), "JPEG", quality=75, subsampling=2, progressive=True)),
    ("animations with few colors", 32, movie([wink(i) for i in range(5)], disposal=2, optimize=True)),
    ("animations like videos, five frames to fill the wide range coder", 32,
     movie([scene(36, float(i), 1).quantize(40, dither=Image.Dither.NONE) for i in range(5)])),
    ("emoji", 32, SVG),
    ("other drawings", 32, DRAWING),
]

print("// Generated by scripts/samples.py: [size of the output, file in Base64]")
print("export const samples = [")
for purpose, size, data in samples:
    print(f'    // {purpose}\n    [{size}, "{b64encode(data).decode()}"],')
print("];")
