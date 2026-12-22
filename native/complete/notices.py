"""Collect code and font acknowledgements outside the Worker entry graph."""
import json
import os
from pathlib import Path
import shutil
import subprocess


def write():
    build = Path(os.environ["BUILD_DIR"])
    heic = Path(os.environ["HEIC_BUILD_DIR"])
    avif = Path(os.environ["AVIF_BUILD_DIR"])
    output = Path(os.environ["OUT_DIR"])
    em = Path(shutil.which("emcc")).resolve().parent / "system/lib"
    filename = output / "THIRD_PARTY.txt"
    sections = [filename.read_text().rstrip()]

    def add(title, text):
        sections.extend([f"----- {title} -----", text.strip()])

    add("Additional image codecs", """HEIC uses libheif 1.23.7 and libde265 1.1.3, under the GNU LGPL.
Local changes to libheif (2026-12-21): omit the optional Emscripten JS binding
registration and retain the HEVC deblocking and SAO filters on Emscripten.
The decoder is a separate module. See native/complete/heic-deps.sh, heic.cpp
and heic-link.sh in the source archive to modify and relink it.
The LGPL, GPL and library notices follow. No restriction on debugging
changes to the LGPL libraries is intended.""")
    for name, path in [
        ("TIFF 4.7.2", build / "tiff-4.7.2/LICENSE.md"),
        ("libheif 1.23.7", heic / "libheif-1.23.7/COPYING"),
        ("libde265 1.1.3", heic / "libde265-1.1.3/COPYING"),
        ("libde265 authors", heic / "libde265-1.1.3/AUTHORS"),
        ("libavif 1.4.2", avif / "avif/LICENSE"),
        ("libaom 3.15.3", avif / "aom/LICENSE"),
        ("libaom patents", avif / "aom/PATENTS"),
        ("Abel Regular", build / "font/OFL.txt"),
        *((name, em / name / "LICENSE.TXT") for name in ["compiler-rt", "libcxx", "libcxxabi", "libunwind"]),
    ]:
        add(name, path.read_text())
    meta = json.loads(subprocess.check_output([
        "cargo", "metadata", "--locked", "--offline", "--format-version=1",
        "--filter-platform", "wasm32-unknown-unknown", "--manifest-path", "complete/rare/Cargo.toml",
    ]))
    for package in sorted(meta["packages"], key=lambda p: (p["name"], p["version"])):
        if not package["source"]:
            continue
        directory = Path(package["manifest_path"]).parent
        files = [f for f in sorted(directory.iterdir()) if f.is_file() and
                 f.name.upper().startswith(("LICENSE", "LICENCE", "COPYING", "NOTICE"))]
        if not files:
            raise ValueError("missing license for " + package["name"])
        name = f"{package['name']} {package['version']} ({package['license']})"
        add(name, "\n\n".join(f.read_text().strip() for f in files))
    text = "\n\n".join(sections)
    for name in ["libpng", "libjpeg-turbo", "libwebp and libsharpyuv (WebAssembly adaptations)",
                 "zlib-ng", "libdeflate", "libnsgif", "Abel Regular", "TIFF 4.7.2", "libavif 1.4.2",
                 "libaom 3.15.3", "libheif 1.23.7", "libde265 1.1.3"]:
        if f"----- {name} -----" not in text:
            raise ValueError("missing codec notice for " + name)
    filename.write_text("\n".join(line.rstrip() for line in text.splitlines()) + "\n")


if __name__ == "__main__":
    write()
