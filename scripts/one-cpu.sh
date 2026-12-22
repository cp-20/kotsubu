#!/usr/bin/env bash
# Workers execute a request on one thread. Honor the current cpuset
# (including in CI containers) instead of assuming that CPU 0 is available.
set -euo pipefail
if [[ ! -r /proc/self/status ]] || ! command -v taskset >/dev/null; then
    echo 'Building codecs and collecting CPU samples require Linux with taskset.' >&2
    exit 2
fi
allowed=$(awk '/^Cpus_allowed_list:/{print $2}' /proc/self/status)
first=${allowed%%[,-]*}
if [[ ! $first =~ ^[0-9]+$ ]]; then
    echo "Cannot identify an allowed CPU from $allowed" >&2
    exit 2
fi
export CMAKE_BUILD_PARALLEL_LEVEL=1 MAKEFLAGS=-j1 CARGO_BUILD_JOBS=1
export EMCC_CORES=1 BINARYEN_CORES=1 LLVM_PARALLEL_LINK_JOBS=1
export RAYON_NUM_THREADS=1 RUST_TEST_THREADS=1 GOMAXPROCS=1
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
export WRANGLER_SEND_METRICS=false
exec taskset -c "$first" "$@"
