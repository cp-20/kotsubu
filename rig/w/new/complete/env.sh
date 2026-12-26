# shellcheck shell=bash
# Sourced by the local build and verification scripts.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
cd "$here"
# Scripts which build nothing for the package can set ANY_CPUS.
if [[ -z ${ANY_CPUS:-} ]] && [[ ! -r /proc/self/status || ! $(awk '/^Cpus_allowed_list:/{print $2}' /proc/self/status) =~ ^[0-9]+$ ]]; then
    echo "Pin the full process tree to one logical CPU, e.g. taskset -c 3 bash $0" >&2
    exit 2
fi
# Windows PATH entries can make CMake dependency probes very slow in
# WSL. All build tools here are Linux binaries.
if [[ -n ${WSL_DISTRO_NAME:-} ]]; then
    export PATH
    PATH=$(printf '%s\n' "$PATH" | tr : '\n' | awk '!/^\/mnt\/[A-Za-z]\//&&length' | paste -sd :)
fi
export JOBS=1 CMAKE_BUILD_PARALLEL_LEVEL=1
export EMCC_CORES=1 BINARYEN_CORES=1 LLVM_PARALLEL_LINK_JOBS=1 MAKEFLAGS=-j1
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
export GOMAXPROCS=1 LEAN_NUM_THREADS=1 WRANGLER_SEND_METRICS=false
export BUILD_DIR=${BUILD_DIR:-$here/build} OUT_DIR=${OUT_DIR:-$here/dist-complete}
export HEIC_BUILD_DIR=${HEIC_BUILD_DIR:-$BUILD_DIR/heic} AVIF_BUILD_DIR=${AVIF_BUILD_DIR:-$BUILD_DIR/avif}
for dir in "$BUILD_DIR" "$OUT_DIR" "$HEIC_BUILD_DIR" "$AVIF_BUILD_DIR"; do
    [[ $dir == /* ]] || { echo "Use absolute paths for build directories." >&2; exit 2; }
done
