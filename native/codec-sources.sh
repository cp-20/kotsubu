#!/usr/bin/env bash
# Each helper appends options and generated sources to the caller's "extra"
# array, leaving the original codec files intact.

worker_jpeg_sources() {
    if [[ ${JPEG_AC:-1} == 1 ]]; then
        patch -s -f -F 0 -o "$tmp/jdhuff.c" "$build/jpeg/src/jdhuff.c" \
            < "$here/jpeg-ac.patch"
        extra+=(-I"$here" -I"$build/jpeg/src" -I"$build/jpeg/out" "$tmp/jdhuff.c")
    fi
    if [[ ${JPEG_PROGRESSIVE:-1} == 1 ]]; then
        patch -s -f -F 0 -o "$tmp/jdphuff.c" "$build/jpeg/src/jdphuff.c" \
            < "$here/jpeg-progressive.patch"
        extra+=(-I"$here" -I"$build/jpeg/src" -I"$build/jpeg/out" "$tmp/jdphuff.c")
    fi
}

worker_webp_sources() {
    local chain palette
    if [[ ${WEBP_SIMD:-1} == 1 ]]; then
        patch -s -f -F 0 -o "$tmp/frame.c" "$build/webp/src/enc/frame_enc.c" \
            < "$here/webp-frame.patch"
        patch -s -f -F 0 -o "$tmp/range.c" "$build/webp/src/utils/bit_writer_utils.c" \
            < "$here/webp-range.patch"
        extra+=(-DHAVE_CONFIG_H -I"$build/webp" -I"$build/webp/out"
            "$here/webp-simd.c" "$tmp/frame.c" "$tmp/range.c")
    fi
    if [[ ${WEBP_TREES:-1} == 1 ]]; then
        extra+=(-DHAVE_CONFIG_H -I"$build/webp" -I"$build/webp/out" "$here/webp-trees.c")
    fi
    if [[ ${WEBP_PACK:-1} == 1 ]]; then
        patch -s -f -F 0 -o "$tmp/pack.c" "$build/webp/src/enc/vp8l_enc.c" \
            < "$here/webp-pack.patch"
        extra+=(-DHAVE_CONFIG_H -I"$here" -I"$build/webp" -I"$build/webp/out" "$tmp/pack.c")
    fi
    chain="$build/webp/src/enc/backward_references_enc.c"
    # Use the same VP8L search settings for the optimized and control builds.
    # The search changes encoded bytes without changing any decoded pixels.
    if [[ ${WEBP_SEARCH:-1} == 1 ]]; then
        patch -s -f -F 0 -o "$tmp/predictor.c" "$build/webp/src/enc/predictor_enc.c" \
            < "$here/webp-predict.patch"
        extra+=(-DHAVE_CONFIG_H -I"$build/webp" -I"$build/webp/out" "$tmp/predictor.c")
        patch -s -f -F 0 -o "$tmp/search.c" "$chain" < "$here/webp-search.patch"
        chain="$tmp/search.c"
    fi
    if [[ ${WEBP_CHAIN:-1} == 1 ]]; then
        patch -s -f -F 0 -o "$tmp/chain.c" "$chain" \
            < "$here/webp-chain.patch"
        chain="$tmp/chain.c"
    fi
    if [[ $chain == "$tmp/"* ]]; then
        extra+=(-DHAVE_CONFIG_H -I"$build/webp" -I"$build/webp/out" "$chain")
    fi
    if [[ ${WEBP_PALETTE:-1} == 1 ]]; then
        palette="$tmp/palette.c"
        patch -s -f -F 0 -o "$palette" "$build/webp/src/utils/palette.c" \
            < "$here/webp-palette.patch"
        extra+=(-DHAVE_CONFIG_H -I"$here" -I"$build/webp" -I"$build/webp/out" "$palette")
    fi
}
