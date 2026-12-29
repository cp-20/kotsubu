#!/usr/bin/env bash
# bash bench/runtimes/run.sh [--smoke | --every=N]: the same conversions in other WebAssembly runtimes. See bench/README.md.
# It downloads the official packages of the runtimes into build/runtimes, stops if one isn't the file that packages.txt describes, and writes bench/local/runtimes/results.json. Needs a source build, Go, a C compiler, CMake and GNU time.
# ONLY="wazero bun" only measures these and Node.js.
set -euo pipefail
cd "$(dirname "$0")/../.."
[[ $# -le 1 && ${1:---smoke} =~ ^--(smoke|every=[0-9]+)$ ]] || { echo "Usage: bash bench/runtimes/run.sh [--smoke | --every=N]" >&2; exit 2; }
[[ -x /usr/bin/time ]] || { echo "GNU time is missing (/usr/bin/time)" >&2; exit 2; }
[[ -e $PWD/build/native/font/font.h ]] || { echo "Run npm run build:wasm first." >&2; exit 2; }
export RAW=${RAW:-$PWD/bench/local/runtimes/raw} AT=$PWD/build/runtimes BUILD_DIR=$PWD/build/native
rm -rf "$RAW"; mkdir -p "$RAW" "$AT/jobs"
bash bench/runtimes/get.sh
node bench/fetch.mjs "$@" > "$AT/fetch.log" 2>&1 || tail -3 "$AT/fetch.log"
node bench/runtimes/jobs.mjs "$AT/jobs" "$@"
bash scripts/one-cpu.sh bash bench/runtimes/turns.sh
node bench/runtimes/join.mjs "$RAW" bench/local/runtimes/results.json
