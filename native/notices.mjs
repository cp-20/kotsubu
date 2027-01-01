// Collect the licenses of everything in the modules from the pinned sources: THIRD_PARTY.txt.
// complete/build.sh runs this, with its environment. Nothing of the file gets into a Worker.
import { execFileSync } from "node:child_process";
import { readFileSync, realpathSync, writeFileSync } from "node:fs";
import { dirname, join } from "node:path";

const { BUILD_DIR: build, OUT_DIR: out } = process.env;
const emscripten = dirname(realpathSync(execFileSync("which", ["emcc"], { encoding: "utf8" }).trim()));
const licenses = join(import.meta.dirname, "../licenses");
const clean = text => text.replace(/[^\S\n]+$/gm, "").trim();
const notice = (title, ...path) => `----- ${title} -----\n\n${clean(readFileSync(join(...path), "utf8"))}`;

writeFileSync(join(out, "THIRD_PARTY.txt"), [
    "Third-party notices for Kotsubu.",
    notice("libwebp (tables of the VP8 format)", licenses, "libwebp/COPYING"),
    notice("libwebp patents", licenses, "libwebp/PATENTS"),
    notice("libtiff (table of the colors in SGI LogLuv data)", licenses, "libtiff/LICENSE.md"),
    notice("Emscripten", emscripten, "LICENSE"),
    notice("musl", emscripten, "system/lib/libc/musl/COPYRIGHT"),
    notice("AV1 specification (tables of the AV1 format)", licenses, "av1-spec/LICENSE"),
    notice("AV1 patents", licenses, "aom/PATENTS"),
    notice("Abel Regular", build, "src/Abel-OFL.txt"),
    ...["compiler-rt", "libcxx", "libcxxabi", "libunwind"].map(name => notice(name, emscripten, "system/lib", name, "LICENSE.TXT")),
].join("\n\n") + "\n");
