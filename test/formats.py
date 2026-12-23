"""Cross-check the package against independently encoded files and decoders."""
import json
from pathlib import Path
import random
import subprocess
import tempfile

from PIL import Image, ImageChops, ImageDraw, ImageOps
from pillow_heif import register_heif_opener

register_heif_opener()
DURATIONS = [40, 60, 100, 80]


def patches(picture, count):
    """Parts of a picture appear and disappear at any row and column. WebP
    has to extend those that start at an odd one."""
    # These colors fit into a palette. And no average of up to nine ends in a
    # half, which could be rounded either way.
    picture = picture.point(lambda v: v & ~31)
    rng = random.Random(7)
    frames = [Image.new("RGBA", picture.size)]
    for i in range(1, count):
        frame = frames[-1].copy()
        if i % 3:
            x, y = rng.randrange(80), rng.randrange(48)
            box = x, y, x + rng.randrange(12, 60), y + rng.randrange(8, 40)
            frame.paste(ImageChops.offset(picture, 17 * i, 5 * i).crop(box), (x, y))
        else:
            frame.paste((0, 0, 0, 0), (x + 1, y + 2, x + 8, y + 7))
        frames.append(frame)
    return frames


def generate(folder):
    cases = []
    rgb = Image.new("RGB", (96, 60))
    rgb.putdata([(x * 2, y * 4, x ^ y) for y in range(60) for x in range(96)])
    rgba = rgb.copy()
    rgba.putalpha(Image.linear_gradient("L").resize(rgb.size))

    def add(file, img, *, simple=False, size=None, count=1, **opts):
        img.save(folder / file, **opts)
        w, h = size or img.size
        cases.append(dict(file=file, width=w, height=h, frames=count, simple=simple,
                          format={"jpg": "jpeg"}.get(file.split(".")[-1], file.split(".")[-1])))

    for mode in ["1", "L", "LA", "RGB", "RGBA"]:
        add(mode.lower() + ".png", rgba.convert(mode), simple=True)
    for depth in (1, 2, 4, 8):
        palette = rgb.quantize(2 ** depth)
        add(f"palette-{depth}.png", palette, simple=True, transparency=0, bits=depth)
    add("gray16.png", Image.linear_gradient("L").resize(rgb.size).convert("I;16"))
    add("rgb-key.png", rgb, transparency=(0, 0, 0), simple=True)
    add("still.webp", rgba, lossless=True, simple=True)
    add("still.bmp", rgb, simple=True)
    add("palette.bmp", rgb.quantize(32), simple=True)
    add("still.gif", rgb.quantize(16), simple=True)
    add("rgb.jpg", rgb)
    add("cmyk.jpg", rgb.convert("CMYK"))
    add("gray.jpg", rgb.convert("L"))
    for n in range(1, 9):
        marker = Image.Exif()
        marker[274] = n
        add(f"orientation-{n}.jpg", rgb, progressive=True, exif=marker,
            size=(60, 96) if n >= 5 else rgb.size)
    for method in ["raw", "packbits", "tiff_adobe_deflate", "tiff_lzw"]:
        add(method + ".tiff", rgb, compression=method, simple=True)
    add("still.avif", rgba, quality=90, max_threads=1)
    add("still.heic", rgb, quality=95, enc_params={"x265:pools": "none", "x265:frame-threads": "1"})

    frames = []
    for i in range(4):
        frame = Image.new("RGBA", (96, 60))
        ImageDraw.Draw(frame).rectangle((i * 20, 6, i * 20 + 20, 49), (50 * i, 40, 240, 255))
        frames.append(frame)
    for ext in ["png", "webp", "gif", "avif"]:
        options = dict(save_all=True, append_images=frames[1:], loop=0, duration=DURATIONS)
        if ext == "gif":
            options.update(disposal=2)
        if ext == "avif":
            options.update(max_threads=1)
        # Pillow shows what no frame of the WebP file covers in black.
        add("animated." + ext, frames[0], count=4, simple=ext in ["png", "gif"], **options)
    frames = patches(rgb, 16)
    for ext, options in {"png": {}, "webp": {"lossless": True}, "gif": {"disposal": 2}}.items():
        add("patches." + ext, frames[0], count=16, simple=True, save_all=True, append_images=frames[1:],
            loop=0, duration=DURATIONS * 4, **options)
    (folder / "cases.json").write_text(json.dumps(cases))
    return cases


def visible(frame):
    rgba = frame.convert("RGBA")
    return tuple(Image.alpha_composite(Image.new("RGBA", rgba.size, bg), rgba).tobytes()
                 for bg in ["black", "white"])


def alpha(frame):
    return frame.convert("RGBA").getchannel("A").tobytes()


def check(folder, item):
    path = folder / item["file"]
    count = item["frames"]
    size = (32, 20) if item["width"] >= item["height"] else (20, 32)
    with Image.open(str(path) + ".png") as expected:
        assert expected.size == size and expected.n_frames == count, path.name
        for quality in [90, 95, 100]:
            with Image.open(f"{path}-{quality}.webp") as output:
                assert output.size == size and output.n_frames == count, path.name
                for n in range(count):
                    output.seek(n)
                    output.load()
                    if count > 1:
                        assert output.info["duration"] == DURATIONS[n % 4], (path.name, n, output.info)
                    if quality == 100:
                        expected.seek(n)
                        assert visible(output) == visible(expected), (path.name, n)
    if item["simple"]:
        with Image.open(path) as source, Image.open(str(path) + "-full.webp") as output, \
                Image.open(str(path) + "-lossy.webp") as lossy:
            for n in range(count):
                for image in source, output, lossy:
                    image.seek(n)
                assert visible(output) == visible(source), (path.name, n)
                assert alpha(lossy) == alpha(source), (path.name, n)
    if path.name.startswith("orientation-"):
        with Image.open(path) as source, Image.open(str(path) + "-100.webp") as out:
            ref = ImageOps.exif_transpose(source).convert("RGB").resize(size)
            # Compare corners against an independent JPEG decoder and filter.
            for p in [(2, 2), (size[0]-3, 2), (2, size[1]-3)]:
                a, b = ref.getpixel(p), out.convert("RGB").getpixel(p)
                assert max(abs(x-y) for x, y in zip(a, b)) < 12, (path.name, p, a, b)
    if count > 1 or path.name == "rgba.png":
        with Image.open(str(path) + ".avif") as out:
            assert out.size == size and out.n_frames == count, path.name
            for n in range(count):
                out.seek(n)
                out.load()


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        items = generate(folder)
        subprocess.run(["node", "test/formats.mjs", tmp], check=True)
        for item in items:
            check(folder, item)
        for mode in ["jpeg", "baseline-jpeg"]:
            with Image.open(folder / (mode + ".jpg")) as jpg:
                assert bool(jpg.info.get("progressive")) == (mode == "jpeg")
                assert min(jpg.getpixel((0, 0))) >= 235
        print(f"Validated {len(items)} input cases against Pillow, including 8 EXIF orientations.")
