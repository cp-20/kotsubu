#!/usr/bin/env bash
# Collect notices from the pinned dependency sources, outside Wrangler's
# module graph. Run with the same BUILD_DIR and emsdk as compact.sh.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
build=${BUILD_DIR:-"$here/build"}
em=${EMSCRIPTEN_ROOT:-$(dirname "$(readlink -f "$(command -v emcc)")")}
rust="$(rustc --print sysroot)/share/doc/rust"
out=${1:?usage: notices.sh DIST}
test -f "$out/raster.wasm"
notice() {
    printf '\n----- %s -----\n\n' "$1"
    dd if="$2" status=none
    printf '\n'
}

{
    printf '%s\n' 'Third-party notices for Kotsubu.'
    notice 'libwebp and libsharpyuv (WebAssembly adaptations)' "$build/webp/COPYING"
    notice 'libwebp patents' "$build/webp/PATENTS"
    notice 'libnsgif' "$here/libnsgif/COPYING"
    notice 'libdeflate' "$build/libdeflate/COPYING"
    notice 'zlib-ng' "$build/zlib-ng/LICENSE.md"
    notice 'libpng' "$build/png/LICENSE"
    printf '%s\n' 'This software is based in part on the work of the Independent JPEG Group.'
    notice 'libjpeg-turbo' "$build/jpeg/LICENSE.md"
    notice 'Independent JPEG Group' "$build/jpeg/README.ijg"
    notice 'Emscripten' "$em/LICENSE"
    notice 'musl' "$em/system/lib/libc/musl/COPYRIGHT"
    notice 'Rust' "$rust/licenses/MIT.txt"
    notice 'Rust' "$rust/licenses/Apache-2.0.txt"
    notice 'LLVM exceptions' "$rust/licenses/LLVM-exception.txt"
    cargo metadata --format-version=1 --manifest-path "$here/resize/Cargo.toml" \
        --features emoji --locked --offline --filter-platform wasm32-unknown-emscripten |
        python3 -c '
import json
from pathlib import Path
import sys
for pkg in json.load(sys.stdin)["packages"]:
    if pkg["source"] is None:
        continue
    folder = Path(pkg["manifest_path"]).parent
    path = folder / ("LICENSE-MIT" if "MIT" in pkg["license"] else "LICENSE")
    print("\n-----", pkg["name"], pkg["version"], "-----\n")
    print(path.read_text())
    if (folder / "NOTICE").is_file():
        print((folder / "NOTICE").read_text())
'
} | python3 -c '
import sys
print("\n".join(line.rstrip() for line in sys.stdin).rstrip())
' > "$out/THIRD_PARTY.txt"
# The toolchain supplies the standard library dependency acknowledgements
# with rust-docs. Keep the file in distribution archives, not in the Worker.
gzip -n -9 -c "$rust/COPYRIGHT-library.html" > "$out/COPYRIGHT-library.html.gz"
