#!/usr/bin/env bash
# A single threaded HEVC decoder. No plugin loader, encoders or tools.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
root=${HEIC_BUILD_DIR:-${BUILD_DIR:-$here/build}/heic}
prefix="$root/prefix"
mkdir -p "$root"
cd "$root"

fetch() {
    local name=$1 version=$2 digest=$3
    local base="$name-$version"
    if [[ ! -f "$base.tar.gz" ]]; then
        curl -fSsL --retry 8 --retry-all-errors "https://github.com/strukturag/$name/releases/download/v$version/$base.tar.gz" -o "$base.tar.gz.tmp"
        mv "$base.tar.gz.tmp" "$base.tar.gz"
    fi
    echo "$digest  $base.tar.gz" | sha256sum --check --status
}
fetch libde265 1.1.3 554228bd17788c99a7e63b37ab5634722190e6e2bf60c1dcb01cef328e133905
fetch libheif 1.23.7 f7483e818503ea6224c8863e4a56ac02c7089021a98472c811c12aa19faf2475
changes=$here/complete/heic.patch
stamp=.changed-$(sha256sum "$changes" | cut -c1-16)
if [[ ! -f "$stamp" ]]; then
    rm -rf .changed-* libde265-1.1.3 libheif-1.23.7
    tar -xzf libde265-1.1.3.tar.gz
    tar -xzf libheif-1.23.7.tar.gz
    patch -s -f -F 0 -p1 < "$changes"
    touch "$stamp"
fi
unset PKG_CONFIG_PATH PKG_CONFIG_LIBDIR
export EM_PKG_CONFIG_PATH="$prefix/lib/pkgconfig"
export CMAKE_BUILD_PARALLEL_LEVEL=1 EMCC_CORES=1 BINARYEN_CORES=1
export CFLAGS="-Oz -flto -fvisibility=hidden"
export CXXFLAGS="$CFLAGS -fwasm-exceptions"
export LDFLAGS="-flto -L$prefix/lib"
common=(-G Ninja -DCMAKE_BUILD_TYPE=MinSizeRel -DCMAKE_INSTALL_PREFIX="$prefix"
    -DCMAKE_TRY_COMPILE_TARGET_TYPE=STATIC_LIBRARY
    -DCMAKE_C_FLAGS_MINSIZEREL="-Oz -DNDEBUG" -DCMAKE_CXX_FLAGS_MINSIZEREL="-Oz -DNDEBUG"
    -DCMAKE_INSTALL_LIBDIR=lib -DCMAKE_FIND_ROOT_PATH="$prefix" -DBUILD_SHARED_LIBS=OFF)
emcmake cmake -S libde265-1.1.3 -B de265-out "${common[@]}" \
    -DENABLE_SIMD=OFF -DENABLE_SDL=OFF -DENABLE_DECODER=OFF -DENABLE_ENCODER=OFF
cmake --build de265-out --target install
emcmake cmake -S libheif-1.23.7 -B heif-out "${common[@]}" \
    -DENABLE_PLUGIN_LOADING=OFF -DWITH_LIBDE265=ON -DWITH_LIBDE265_PLUGIN=OFF \
    -DWITH_X265=OFF -DWITH_X264=OFF -DWITH_OpenH264_DECODER=OFF -DWITH_AOM_DECODER=OFF \
    -DWITH_AOM_ENCODER=OFF -DWITH_LIBSHARPYUV=OFF -DWITH_EXAMPLES=OFF -DWITH_GDK_PIXBUF=OFF \
    -DBUILD_TESTING=OFF -DENABLE_MULTITHREADING_SUPPORT=OFF -DENABLE_PARALLEL_TILE_DECODING=OFF \
    -DBUILD_DOCUMENTATION=OFF
cmake --build heif-out --target install
