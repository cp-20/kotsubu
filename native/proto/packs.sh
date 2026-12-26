#!/usr/bin/env bash
# packs.sh: on the lab server: complete packages with the old and the new encoder as ~/kotsubu-lab/rate/webp-{old,h}
set -euo pipefail
cd "$(dirname "$0")/../.."
pack() { bash native/compact.sh > "$LOG/pack.log" 2>&1 || { tail -20 "$LOG/pack.log"; exit 1; }; node scripts/assets.mjs; node scripts/assemble.mjs > "$LOG/assemble.log" 2>&1 || { tail -5 "$LOG/assemble.log"; exit 1; }
    rm -rf ~/kotsubu-lab/rate/"$1"; cp -rL dist ~/kotsubu-lab/rate/"$1"; ls ~/kotsubu-lab/rate/"$1" | head -20 | tr '\n' ' '; sha1sum ~/kotsubu-lab/rate/"$1"/wasm/raster.wasm; }
pack webp-h
mv native/vp8 native/vp8keep; cp -r native/vp8old native/vp8; pack webp-old
rm -rf native/vp8; mv native/vp8keep native/vp8
