#!/usr/bin/env bash
# Collect notices from the pinned dependency sources, outside Wrangler's
# module graph. Run with the same BUILD_DIR and emsdk as compact.sh.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
build=${BUILD_DIR:-"$here/build"}
em=${EMSCRIPTEN_ROOT:-$(dirname "$(readlink -f "$(command -v emcc)")")}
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
    notice 'zlib-ng' "$build/zlib-ng/LICENSE.md"
    notice 'libpng' "$build/png/LICENSE"
    printf '%s\n' 'This software is based in part on the work of the Independent JPEG Group.'
    notice 'libjpeg-turbo' "$build/jpeg/LICENSE.md"
    notice 'Independent JPEG Group' "$build/jpeg/README.ijg"
    notice 'Emscripten' "$em/LICENSE"
    notice 'musl' "$em/system/lib/libc/musl/COPYRIGHT"
} | python3 -c '
import sys
print("\n".join(line.rstrip() for line in sys.stdin).rstrip())
' > "$out/THIRD_PARTY.txt"
