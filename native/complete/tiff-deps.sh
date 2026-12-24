#!/usr/bin/env bash
# The tests compare native/tiff-reader.c with libtiff.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
build=${BUILD_DIR:-$here/build}
prefix="$build/prefix"
cd "$build"
tiff="tiff-4.7.2"
digest=672bd7d10aee4606171afb864f3570b83340f6a33e2c186dc0512f7145ffdf6a
if [[ ! -f "src/$tiff.tar.gz" ]]; then
    curl --retry 2 -fsSL "https://download.osgeo.org/libtiff/$tiff.tar.gz" -o "src/$tiff.tar.gz.tmp"
    mv "src/$tiff.tar.gz.tmp" "src/$tiff.tar.gz"
fi
echo "$digest  src/$tiff.tar.gz" | sha256sum -c --status
if [[ ! -e "$tiff/.source-$digest" ]]; then
    tar -xzf "src/$tiff.tar.gz"
    touch "$tiff/.source-$digest"
fi
unset PKG_CONFIG_PATH PKG_CONFIG_LIBDIR
export EM_PKG_CONFIG_PATH="$prefix/lib/pkgconfig"
export CMAKE_BUILD_PARALLEL_LEVEL=1 EMCC_CORES=1 BINARYEN_CORES=1
export CFLAGS="-Oz -flto -fvisibility=hidden -ffile-prefix-map=$build=build"
export LDFLAGS="-flto -L$prefix/lib"
emcmake cmake -S "$tiff" -B tiff-out -G Ninja \
    -DCMAKE_INSTALL_PREFIX="$prefix" -DCMAKE_INSTALL_LIBDIR=lib \
    -DCMAKE_BUILD_TYPE=MinSizeRel -DCMAKE_C_FLAGS_MINSIZEREL="-Oz -DNDEBUG" \
    -DCMAKE_FIND_ROOT_PATH="$prefix" -DCMAKE_TRY_COMPILE_TARGET_TYPE=STATIC_LIBRARY \
    -DBUILD_SHARED_LIBS=OFF -Dtiff-cxx=OFF -Dtiff-tools=OFF -Dtiff-opengl=OFF \
    -Dtiff-docs=OFF -Dtiff-tests=OFF -Dtiff-contrib=OFF -Dtiff-install=ON \
    -DCMAKE_DISABLE_FIND_PACKAGE_JBIG=ON -DCMAKE_DISABLE_FIND_PACKAGE_LERC=ON \
    -DCMAKE_DISABLE_FIND_PACKAGE_liblzma=ON -DCMAKE_DISABLE_FIND_PACKAGE_ZSTD=ON \
    -Dlibdeflate=OFF -Djbig=OFF -Dzstd=OFF -Dlzma=OFF -Dlerc=OFF \
    -Djpeg=ON -Djpeg-prefer-standard=ON -Dzlib=ON -Dwebp=ON
cmake --build tiff-out --target install
grep -q '^#define WEBP_SUPPORT 1' tiff-out/libtiff/tif_config.h
for tag in CCITT PACKBITS LZW ZIP JPEG; do
    grep -q "^#define ${tag}_SUPPORT 1" "$prefix/include/tiffconf.h" || {
        echo "missing TIFF decoder: $tag" >&2
        exit 1
    }
done
