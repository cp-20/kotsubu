"""Collect code and font acknowledgements outside the Worker entry graph."""
import os
from pathlib import Path
import shutil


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
        ("Abel Regular", build / "src/Abel-OFL.txt"),
        *((name, em / name / "LICENSE.TXT") for name in ["compiler-rt", "libcxx", "libcxxabi", "libunwind"]),
    ]:
        add(name, path.read_text())
    text = "\n\n".join(sections)
    for name in ["libpng", "libjpeg-turbo", "libwebp and libsharpyuv (WebAssembly adaptations)",
                 "zlib-ng", "Abel Regular", "TIFF 4.7.2", "libavif 1.4.2",
                 "libaom 3.15.3", "libheif 1.23.7", "libde265 1.1.3"]:
        if f"----- {name} -----" not in text:
            raise ValueError("missing codec notice for " + name)
    filename.write_text("\n".join(line.rstrip() for line in text.splitlines()) + "\n")


if __name__ == "__main__":
    write()
