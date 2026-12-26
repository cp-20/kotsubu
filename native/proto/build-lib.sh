#!/usr/bin/env bash
# build-lib.sh: libwebp with switches (lib.c) as build/proto/lib.mjs
set -euo pipefail
cd "$(dirname "$0")/../.."
from=${WEBP:-build/native/webp} at=build/proto/webp; rm -rf "$at" build/proto/lib.*; mkdir -p "$at"
cp -r "$from/src" "$from/sharpyuv" "$at/"; cp native/proto/lib.c "$at/"
change() { grep -qF -- "$2" "$at/$1" || { echo "not found in $1: $2"; exit 1; }; A=$2 B=$3 perl -0pi -e 's/\Q$ENV{A}\E/$ENV{B}/' "$at/$1"; }
e=src/enc/webp_enc.c q=src/enc/quant_enc.c
change $e 'enc->rd_opt_level = (method >= 6)' 'extern int lib_rd; enc->rd_opt_level = lib_rd >= 0 ? (VP8RDLevel)lib_rd : (method >= 6)'
change $q '#define SHARPEN_BITS 11' $'extern int lib_segments, lib_colors, lib_texture, lib_sharpen, lib_r16, lib_r4, lib_ruv, lib_steps;\n#define SHARPEN_BITS 11'
change $q 'const double amp = SNS_TO_DQ' 'const double amp = lib_segments * SNS_TO_DQ'
change $q 'enc->dq_uv_dc = dq_uv_dc;' 'enc->dq_uv_dc = lib_colors ? dq_uv_dc : 0;'
change $q 'enc->dq_uv_ac = dq_uv_ac;' 'enc->dq_uv_ac = lib_colors ? dq_uv_ac : 0;'
change $q '(tlambda_scale * q_i4) >> 5' 'lib_texture * ((tlambda_scale * q_i4) >> 5)'
change $q 'm->sharpen[i] = (kFreqSharpening[i] * m->q[i]) >> SHARPEN_BITS;' 'm->sharpen[i] = lib_sharpen * ((kFreqSharpening[i] * m->q[i]) >> SHARPEN_BITS);'
change $q 'rd_cur->R = VP8GetCostLuma16(it, rd_cur);' 'rd_cur->R = lib_r16 * VP8GetCostLuma16(it, rd_cur);'
change $q 'rd_tmp.R += VP8GetCostLuma4(it, tmp_levels);' 'rd_tmp.R += lib_r4 * VP8GetCostLuma4(it, tmp_levels);'
change $q 'VP8GetCostUV(it, &rd_uv);' 'lib_ruv * VP8GetCostUV(it, &rd_uv);'
change $q 'SetupFilterStrength(enc);   // initialize' 'if (lib_steps) { enc->dq_y1_dc = -15; enc->dq_y2_dc = enc->dq_y2_ac = -8; enc->dq_uv_dc = -15; } SetupFilterStrength(enc);   // initialize'
cd "$at"
emcc -O2 -DNDEBUG -I. -DWEBP_DISABLE_STATS $(ls src/enc/*.c src/utils/*.c src/dsp/*.c sharpyuv/*.c src/dec/*.c | grep -vE 'sse|avx|neon|mips|msa') lib.c -sENVIRONMENT=node -sMODULARIZE=1 -sEXPORT_ES6=1 -sALLOW_MEMORY_GROWTH=1 -sSTACK_SIZE=524288 -sINITIAL_MEMORY=33554432 \
    -sEXPORTED_FUNCTIONS=_malloc,_free -sEXPORTED_RUNTIME_METHODS=HEAPU8,HEAPF32,HEAP32 --no-entry -o ../lib.mjs 2>&1 | grep -E "error" || true
ls -la ../lib.wasm
