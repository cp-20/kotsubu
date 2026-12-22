#!/usr/bin/env bash
# Build pinned static dependencies for the raster module.
set -euo pipefail
export JOBS=${JOBS:-1}
export EMCC_CORES=${EMCC_CORES:-$JOBS} BINARYEN_CORES=${BINARYEN_CORES:-$JOBS}
here=$(cd "$(dirname "$0")" && pwd)
build=${BUILD_DIR:-"$here/build"}
mkdir -p "$build/src"
cd "$build"
prefix="$PWD/prefix"
src="$PWD/src"
mkdir -p "$prefix"
unset PKG_CONFIG_PATH PKG_CONFIG_LIBDIR
export EM_PKG_CONFIG_PATH="$prefix/lib/pkgconfig"
export CFLAGS="-Os -flto -msimd128 -fvisibility=hidden"
export CXXFLAGS="$CFLAGS"
export LDFLAGS="-flto -L$prefix/lib"
export CPPFLAGS="-I$prefix/include"
export MAKEFLAGS="-j$JOBS"
export CMAKE_BUILD_PARALLEL_LEVEL="$JOBS"
cmake_args=(-G Ninja -DCMAKE_BUILD_TYPE=MinSizeRel -DCMAKE_INSTALL_PREFIX="$prefix"
    -DCMAKE_INSTALL_LIBDIR=lib -DCMAKE_FIND_ROOT_PATH="$prefix" -DBUILD_SHARED_LIBS=OFF)

fetch() {
    local file="$src/$1" url=$2 sum=$3
    if [[ ! -f $file ]]; then
        curl --retry 3 -fLsS "$url" -o "$file.part"
        mv "$file.part" "$file"
    fi
    echo "$sum  $file" | sha256sum --check --status || {
        echo "Checksum mismatch for $file" >&2
        exit 1
    }
}

unpack() {
    local dest=$1 archive=$2
    mkdir -p "$dest"
    tar xf "$src/$archive" -C "$dest" --strip-components=1
    cd "$dest"
}

# Emscripten lowers these SSE intrinsics to wasm SIMD, with no x86
# runtime probing. See kleisauke/wasm-vips' cross-compilation recipes.
fetch zlib-ng.tar.gz https://github.com/zlib-ng/zlib-ng/archive/refs/tags/2.3.3.tar.gz f9c65aa9c852eb8255b636fd9f07ce1c406f061ec19a2e7d508b318ca0c907d1
if [[ ! -f $prefix/lib/libz.a ]]; then (
    unpack zlib-ng zlib-ng.tar.gz
    sed -i 's/BASEARCH_X86_FOUND/& OR BASEARCH_WASM32_FOUND/g' CMakeLists.txt
    emcmake cmake -S . -B out "${cmake_args[@]}" -DCMAKE_BUILD_TYPE=Release \
        -DBUILD_TESTING=OFF -DWITH_RUNTIME_CPU_DETECTION=OFF -DZLIB_COMPAT=ON \
        -DCMAKE_C_FLAGS="$CFLAGS -msse4.2 -mssse3"
    cmake --build out --target install
); fi

fetch deflate-1.25.tar.gz https://github.com/ebiggers/libdeflate/archive/refs/tags/v1.25.tar.gz d11473c1ad4c57d874695e8026865e38b47116bbcb872bfc622ec8f37a86017d
# libdeflate's gzip option also supplies the PNG chunk CRC32 routine.
if [[ ! -f $prefix/lib/libdeflate.a ]] ||
    ! grep -q '^LIBDEFLATE_GZIP_SUPPORT:BOOL=ON$' libdeflate/out/CMakeCache.txt; then (
    unpack libdeflate deflate-1.25.tar.gz
    emcmake cmake -S . -B out "${cmake_args[@]}" -DCMAKE_BUILD_TYPE=Release \
        -DCMAKE_TRY_COMPILE_TARGET_TYPE=STATIC_LIBRARY -DLIBDEFLATE_BUILD_SHARED_LIB=OFF \
        -DLIBDEFLATE_COMPRESSION_SUPPORT=OFF -DLIBDEFLATE_GZIP_SUPPORT=ON \
        -DLIBDEFLATE_BUILD_GZIP=OFF
    cmake --build out --target install
); fi


fetch 3.1.3.tar.gz https://github.com/libjpeg-turbo/libjpeg-turbo/archive/refs/tags/3.1.3.tar.gz 3a13a5ba767dc8264bc40b185e41368a80d5d5f945944d1dbaa4b2fb0099f4e5
fetch v1.6.59.tar.gz https://github.com/pnggroup/libpng/archive/refs/tags/v1.6.59.tar.gz 2540302a1844ad2b2b501977abecfa850f265f97b78f065a712ab4074a89f5b5
if [[ ! -f $prefix/lib/libjpeg.a ]]; then (
    unpack jpeg 3.1.3.tar.gz
    emcmake cmake -S . -B out "${cmake_args[@]}" -DENABLE_SHARED=OFF \
        -DWITH_SIMD=OFF -DWITH_TURBOJPEG=OFF -DWITH_TOOLS=OFF -DWITH_TESTS=OFF \
        -DCMAKE_C_FLAGS="$CFLAGS -DNO_GETENV -DNO_PUTENV"
    cmake --build out --target install
); fi
if [[ ! -f $prefix/lib/libpng.a ]]; then (
    unpack png v1.6.59.tar.gz
    sed -i '/if(PNG_TARGET_ARCHITECTURE MATCHES "^(i/s/if(PNG_TARGET_ARCHITECTURE/if(EMSCRIPTEN OR PNG_TARGET_ARCHITECTURE/' CMakeLists.txt
    emcmake cmake -S . -B out "${cmake_args[@]}" -DPNG_SHARED=OFF \
        -DPNG_TESTS=OFF -DPNG_TOOLS=OFF -DZLIB_ROOT="$prefix" \
        -DCMAKE_BUILD_TYPE=Release -DCMAKE_C_FLAGS="$CFLAGS -msse4.1"
    cmake --build out --target install
); fi
fetch v1.6.0.tar.gz https://github.com/webmproject/libwebp/archive/refs/tags/v1.6.0.tar.gz 93a852c2b3efafee3723efd4636de855b46f9fe1efddd607e1f42f60fc8f2136
if [[ ! -f $prefix/lib/libwebp.a ]]; then (
    unpack webp v1.6.0.tar.gz
    # libwebp 1.6.0 tests the old EMSCRIPTEN macro and stops its SIMD
    # probes before SSE2. Include SSE2 and SSE4.1 for wasm SIMD128.
    sed -i 's/defined(EMSCRIPTEN)/defined(__EMSCRIPTEN__)/' src/dsp/cpu.c
    sed -i '/if(EMSCRIPTEN AND /s/GREATER_EQUAL 2/GREATER_EQUAL 3/' cmake/cpu.cmake
    emcmake cmake -S . -B out "${cmake_args[@]}" -DWEBP_ENABLE_SIMD=ON -DCMAKE_BUILD_TYPE=Release \
        -DWEBP_BUILD_ANIM_UTILS=OFF -DWEBP_BUILD_CWEBP=OFF -DWEBP_BUILD_DWEBP=OFF \
        -DWEBP_BUILD_GIF2WEBP=OFF -DWEBP_BUILD_IMG2WEBP=OFF -DWEBP_BUILD_VWEBP=OFF \
        -DWEBP_BUILD_WEBPINFO=OFF -DWEBP_BUILD_WEBPMUX=OFF -DWEBP_BUILD_EXTRAS=OFF \
        -DWEBP_USE_THREAD=OFF -DCMAKE_C_FLAGS="$CFLAGS -U__AVX2__ -DWEBP_DISABLE_STATS"
    cmake --build out --target install
); fi
