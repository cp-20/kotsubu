// Collect the licenses of everything in the modules from the pinned sources: THIRD_PARTY.txt.
// complete/build.sh runs this, with its environment. Nothing of the file gets into a Worker.
import { execFileSync } from "node:child_process";
import { readFileSync, realpathSync, writeFileSync } from "node:fs";
import { dirname, join } from "node:path";

const { BUILD_DIR: build, HEIC_BUILD_DIR: heic, AVIF_BUILD_DIR: avif, OUT_DIR: out } = process.env;
const emscripten = dirname(realpathSync(execFileSync("which", ["emcc"], { encoding: "utf8" }).trim()));
const clean = text => text.replace(/[^\S\n]+$/gm, "").trim();
const notice = (title, ...path) => `----- ${title} -----\n\n${clean(readFileSync(join(...path), "utf8"))}`;

writeFileSync(join(out, "THIRD_PARTY.txt"), [
    "Third-party notices for Kotsubu.",
    notice("libwebp (tables of the VP8 format)", build, "webp/COPYING"),
    notice("libwebp patents", build, "webp/PATENTS"),
    "This software is based in part on the work of the Independent JPEG Group.",
    notice("libjpeg-turbo", build, "jpeg/LICENSE.md"),
    notice("Independent JPEG Group", build, "jpeg/README.ijg"),
    notice("Emscripten", emscripten, "LICENSE"),
    notice("musl", emscripten, "system/lib/libc/musl/COPYRIGHT"),
    `----- Additional image codecs -----

HEIC uses libheif 1.23.7 and libde265 1.1.3, under the GNU LGPL.
Local changes (2026-12-25): native/complete/heic.patch corrects the quantizer for
colors in libde265 and the video range in libheif, omits the optional Emscripten JS
binding registration, and retains the HEVC deblocking and SAO filters on Emscripten.
The decoder is a separate module. See heic-deps.sh, heic-link.sh and heic.cpp there
to modify and relink it.
The LGPL, GPL and library notices follow. No restriction on debugging
changes to the LGPL libraries is intended.`,
    notice("TIFF 4.7.2", build, "tiff-4.7.2/LICENSE.md"),
    notice("libheif 1.23.7", heic, "libheif-1.23.7/COPYING"),
    notice("libde265 1.1.3", heic, "libde265-1.1.3/COPYING"),
    notice("libde265 authors", heic, "libde265-1.1.3/AUTHORS"),
    notice("libavif 1.4.2", avif, "avif/LICENSE"),
    notice("libaom 3.15.3", avif, "aom/LICENSE"),
    notice("libaom patents", avif, "aom/PATENTS"),
    notice("Abel Regular", build, "src/Abel-OFL.txt"),
    ...["compiler-rt", "libcxx", "libcxxabi", "libunwind"].map(name => notice(name, emscripten, "system/lib", name, "LICENSE.TXT")),
].join("\n\n") + "\n");
