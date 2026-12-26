#!/usr/bin/env bash
# Single-thread, generic libaom with 8/10/12-bit support. Keep animation.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
root=${AVIF_BUILD_DIR:-${BUILD_DIR:-$here/build}/avif}
prefix="$root/prefix"
mkdir -p "$root"
cd "$root"

fetch() {
    local name=$1 url=$2 digest=$3
    if [[ ! -f "$name.tar.gz" ]]; then
        curl -fSsL --retry 8 --retry-all-errors "$url" -o "$name.tar.gz.tmp"
        mv "$name.tar.gz.tmp" "$name.tar.gz"
    fi
    echo "$digest  $name.tar.gz" | sha256sum --check --status
    if [[ ! -e "$name/.source-$digest" ]]; then
        local dir
        dir=$(mktemp -d "$root/$name.XXXXXXXX")
        tar xzf "$name.tar.gz" --strip-components=1 -C "$dir"
        touch "$dir/.source-$digest"
        mv -T "$dir" "$name-$digest"
        ln -sfn "$name-$digest" "$name"
    fi
}

fetch aom https://storage.googleapis.com/aom-releases/libaom-3.15.3.tar.gz \
    12c01dc731ed7b5a999e28120b45bf58a002ba3435a4ba2cfbc1e084a27c9c04
fetch avif https://github.com/AOMediaCodec/libavif/archive/refs/tags/v1.4.2.tar.gz \
    2b645287340ba5a631d268b551dc2d72bd73ac33335962dd36dcdb6d8366921d
unset PKG_CONFIG_PATH PKG_CONFIG_LIBDIR
export EM_PKG_CONFIG_PATH="$prefix/lib/pkgconfig"
export CMAKE_BUILD_PARALLEL_LEVEL=1 EMCC_CORES=1 BINARYEN_CORES=1
export CFLAGS="-Oz -flto -msimd128 -fvisibility=hidden"
export CXXFLAGS="$CFLAGS"
export LDFLAGS="-flto -L$prefix/lib"
common=(-G Ninja -DCMAKE_BUILD_TYPE=MinSizeRel -DCMAKE_INSTALL_PREFIX="$prefix"
    -DCMAKE_TRY_COMPILE_TARGET_TYPE=STATIC_LIBRARY
    -DCMAKE_C_FLAGS_MINSIZEREL="-Oz -DNDEBUG" -DCMAKE_CXX_FLAGS_MINSIZEREL="-Oz -DNDEBUG"
    -DCMAKE_INSTALL_LIBDIR=lib -DCMAKE_FIND_ROOT_PATH="$prefix" -DBUILD_SHARED_LIBS=OFF)
emcmake cmake -S aom -B aom-out "${common[@]}" -DAOM_TARGET_CPU=generic \
    -DCONFIG_MULTITHREAD=0 -DCONFIG_RUNTIME_CPU_DETECT=0 -DCONFIG_WEBM_IO=0 \
    -DCONFIG_LIBYUV=0 -DCONFIG_DENOISE=0 -DENABLE_TESTS=0 -DENABLE_DOCS=0 \
    -DENABLE_APPS=0 -DENABLE_EXAMPLES=0 -DENABLE_TOOLS=0 -DCONFIG_REALTIME_ONLY=1
cmake --build aom-out --target install
emcmake cmake -S avif -B avif-out "${common[@]}" -DAVIF_CODEC_AOM=SYSTEM \
    -DAVIF_LIBYUV=OFF -DAVIF_LIBSHARPYUV=OFF -DAVIF_BUILD_APPS=OFF -DAVIF_BUILD_TESTS=OFF
cmake --build avif-out --target install
