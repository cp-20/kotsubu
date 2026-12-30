#!/usr/bin/env bash
# Build the libraries that the tests compare our code with. No module of the package has them.
set -euo pipefail
source "$(dirname "$0")/../fetch.sh"
build=${BUILD_DIR:?} prefix=$BUILD_DIR/prefix
export JOBS=${JOBS:-1}
export EMCC_CORES=$JOBS BINARYEN_CORES=$JOBS MAKEFLAGS=-j$JOBS CMAKE_BUILD_PARALLEL_LEVEL=$JOBS
unset PKG_CONFIG_PATH PKG_CONFIG_LIBDIR
export EM_PKG_CONFIG_PATH="$prefix/lib/pkgconfig"
flags="-O2 -flto -msimd128 -fvisibility=hidden"
export CPPFLAGS="-I$prefix/include" LDFLAGS="-flto -L$prefix/lib"

library() { # NAME DIRECTORY URL SHA256 OPTIONS...: build prefix/lib/libNAME.a, unless it is there already
    local name=$1 dir=$build/$2 archive=$build/src/$2.tar.gz
    [[ ! -f $prefix/lib/lib$name.a ]] || return 0
    fetch "$archive" "$3" "$4"
    rm -rf "$dir" && mkdir -p "$dir"
    tar xf "$archive" -C "$dir" --strip-components=1
    [[ $(type -t "change_$name") != function ]] || (cd "$dir" && "change_$name")
    emcmake cmake -G Ninja -S "$dir" -B "$dir/out" -DCMAKE_BUILD_TYPE=Release -DCMAKE_C_FLAGS="$flags" \
        -DCMAKE_INSTALL_PREFIX="$prefix" -DCMAKE_INSTALL_LIBDIR=lib -DCMAKE_FIND_ROOT_PATH="$prefix" \
        -DBUILD_SHARED_LIBS=OFF "${@:5}"
    cmake --build "$dir/out" --target install
}

# Emscripten turns SSE intrinsics into SIMD of WebAssembly. These libraries only have to be told that they may use them.
change_z() {
    sed -i 's/BASEARCH_X86_FOUND/& OR BASEARCH_WASM32_FOUND/g' CMakeLists.txt
}
change_png() {
    sed -i '/if(PNG_TARGET_ARCHITECTURE MATCHES "^(i/s/if(PNG_TARGET_ARCHITECTURE/if(EMSCRIPTEN OR PNG_TARGET_ARCHITECTURE/' CMakeLists.txt
}
change_webp() {
    sed -i 's/defined(EMSCRIPTEN)/defined(__EMSCRIPTEN__)/' src/dsp/cpu.c
    sed -i '/if(EMSCRIPTEN AND /s/GREATER_EQUAL 2/GREATER_EQUAL 3/' cmake/cpu.cmake
}

# The text from which av1/encoder-tables.mjs takes its numbers
spec=https://raw.githubusercontent.com/AOMediaCodec/av1-spec/5e04f3f75e73a5898d7616c47c52f032144b8f80
fetch "$build/av1-spec/08.decoding.process.md" "$spec/08.decoding.process.md" 1238128008ff673bceecc5e1e16bab0ee41ea59210953756ac61bd8ad990b64d
fetch "$build/av1-spec/10.additional.tables.md" "$spec/10.additional.tables.md" 9d9a54994541adbd61e83f9af95aad818ea8e5608d090a9553d2178bbef52998

library z zlib-ng https://github.com/zlib-ng/zlib-ng/archive/refs/tags/2.3.3.tar.gz \
    f9c65aa9c852eb8255b636fd9f07ce1c406f061ec19a2e7d508b318ca0c907d1 \
    -DCMAKE_C_FLAGS="$flags -msse4.2 -mssse3" -DBUILD_TESTING=OFF -DWITH_RUNTIME_CPU_DETECTION=OFF -DZLIB_COMPAT=ON
library jpeg jpeg https://github.com/libjpeg-turbo/libjpeg-turbo/archive/refs/tags/3.1.3.tar.gz \
    3a13a5ba767dc8264bc40b185e41368a80d5d5f945944d1dbaa4b2fb0099f4e5 \
    -DENABLE_SHARED=OFF -DWITH_SIMD=OFF -DWITH_TURBOJPEG=OFF -DWITH_TOOLS=OFF -DWITH_TESTS=OFF
library png png https://github.com/pnggroup/libpng/archive/refs/tags/v1.6.59.tar.gz \
    2540302a1844ad2b2b501977abecfa850f265f97b78f065a712ab4074a89f5b5 \
    -DCMAKE_C_FLAGS="$flags -msse4.1" -DPNG_SHARED=OFF -DPNG_TESTS=OFF -DPNG_TOOLS=OFF -DZLIB_ROOT="$prefix"
library webp webp https://github.com/webmproject/libwebp/archive/refs/tags/v1.6.0.tar.gz \
    93a852c2b3efafee3723efd4636de855b46f9fe1efddd607e1f42f60fc8f2136 \
    -DCMAKE_C_FLAGS="$flags -U__AVX2__" -DWEBP_ENABLE_SIMD=ON -DWEBP_USE_THREAD=OFF \
    -DWEBP_BUILD_{ANIM_UTILS,CWEBP,DWEBP,GIF2WEBP,IMG2WEBP,VWEBP,WEBPINFO,WEBPMUX,EXTRAS}=OFF
library aom libaom https://storage.googleapis.com/aom-releases/libaom-3.15.3.tar.gz \
    12c01dc731ed7b5a999e28120b45bf58a002ba3435a4ba2cfbc1e084a27c9c04 \
    -DAOM_TARGET_CPU=generic -DCONFIG_{MULTITHREAD,RUNTIME_CPU_DETECT,WEBM_IO,LIBYUV,DENOISE}=0 -DENABLE_{TESTS,DOCS,APPS,EXAMPLES,TOOLS}=0
library avif libavif https://github.com/AOMediaCodec/libavif/archive/refs/tags/v1.4.2.tar.gz \
    2b645287340ba5a631d268b551dc2d72bd73ac33335962dd36dcdb6d8366921d \
    -DAVIF_CODEC_AOM=SYSTEM -DAVIF_{LIBYUV,LIBSHARPYUV}=OFF -DAVIF_BUILD_{APPS,TESTS}=OFF
if [[ ! -f $prefix/lib/libtiff.a ]]; then
    library tiff tiff https://download.osgeo.org/libtiff/tiff-4.7.2.tar.gz \
        672bd7d10aee4606171afb864f3570b83340f6a33e2c186dc0512f7145ffdf6a \
        -DCMAKE_TRY_COMPILE_TARGET_TYPE=STATIC_LIBRARY -Dtiff-{cxx,tools,opengl,docs,tests,contrib}=OFF \
        -Dlibdeflate=OFF -Djbig=OFF -Dzstd=OFF -Dlzma=OFF -Dlerc=OFF -Djpeg=ON -Djpeg-prefer-standard=ON -Dzlib=ON -Dwebp=ON
    for codec in CCITT PACKBITS LZW ZIP JPEG WEBP; do
        cat "$prefix/include/tiffconf.h" "$build/tiff/out/libtiff/tif_config.h" | grep "^#define ${codec}_SUPPORT 1" > /dev/null || {
            rm "$prefix/lib/libtiff.a"
            echo "libtiff is without $codec" >&2
            exit 1
        }
    done
fi
