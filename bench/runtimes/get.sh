# For run.sh: both modules, and all runtimes from their official packages. Each one is on its own, so one that fails doesn't stop the others.
set -uo pipefail
root=$PWD
# ADDRESS FOLDER: also prints the digest of the archive
unpack() { local file=$AT/${1##*/}; [[ -s $file ]] || curl -sSfL --retry 3 -o "$file" "$1" || return 1; echo "$(sha256sum < "$file" | cut -c1-64) $1"; mkdir -p "$2"; case $file in *.zip) unzip -qo "$file" -d "$2";; *) tar xf "$file" -C "$2";; esac; }
host() { gcc -O2 -Wall -Ibench/runtimes/c "$@"; }
usual() { OUT_DIR=$AT/usual bash native/compact.sh; }
# wazero and WAMR don't know relaxed SIMD.
plain() { RELAXED=0 OUT_DIR=$AT/plain bash native/compact.sh; }
wazero() { cd bench/runtimes/wazero && go build -o "$AT/wazero" .; }
# The Go package of this repository, which has its own copy of the module
go_() { [[ -e go/go.mod ]] || return 0; cd bench/runtimes/go && go build -o "$AT/go" .; }
wasmtime() { local n=wasmtime-v52.0.1-x86_64-linux-c-api; unpack https://github.com/bytecodealliance/wasmtime/releases/download/v52.0.1/$n.tar.xz "$AT/wasmtime-files" || return 1
    local at=$AT/wasmtime-files/$n; host -DWASMTIME -I"$at/include" bench/runtimes/c/capi.c -o "$AT/wasmtime" -L"$at/lib" -lwasmtime -Wl,-rpath,"$at/lib"; }
wasmer() { local at=$AT/wasmer-files; unpack https://github.com/wasmerio/wasmer/releases/download/v7.6.0/wasmer-linux-amd64.tar.gz "$at" || return 1
    host -DWASMER -I"$at/include" bench/runtimes/c/capi.c -o "$AT/wasmer" -L"$at/lib" -lwasmer -Wl,-rpath,"$at/lib"; "$at/bin/wasmer" compile --help > "$RAW/wasmer-help.txt"; }
wasmedge() { local at=$AT/wasmedge-files; unpack https://github.com/WasmEdge/WasmEdge/releases/download/0.19.0/WasmEdge-0.19.0-manylinux_2_28_x86_64.tar.xz "$at" || return 1
    host -I"$at/include" bench/runtimes/c/wasmedge.c -o "$AT/wasmedge" -L"$at/lib64" -lwasmedge -Wl,-rpath,"$at/lib64"; }
# WAMR has no library to download. So this is the source of the release, and the compiler (wamrc) from the package.
wamr() { local v=2.4.6 at=$AT/wamr-files r=https://github.com/wasm-micro-runtime/wasm-micro-runtime; unpack $r/releases/download/WAMR-2.4.6/wamrc-$v-x86_64-ubuntu-22.04.tar.gz "$at" && unpack $r/archive/refs/tags/WAMR-$v.tar.gz "$at" || return 1
    local source=$at/wasm-micro-runtime-WAMR-$v; cmake -S "$source/product-mini/platforms/linux" -B "$at/out" -DCMAKE_BUILD_TYPE=Release -DWAMR_BUILD_LIBC_WASI=0 -DWAMR_BUILD_LIBC_BUILTIN=0 && cmake --build "$at/out" -j4 || return 1
    host -DWAMR "-DVERSION=\"$v\"" -I"$source/core/iwasm/include" bench/runtimes/c/capi.c -o "$AT/wamr" "$at/out/libiwasm.a" -lm -ldl -lpthread; }
bun() { unpack https://github.com/oven-sh/bun/releases/download/bun-v1.5.0/bun-linux-x64.zip "$AT/bun-files"; }
spidermonkey() { unpack https://archive.mozilla.org/pub/firefox/releases/162.0.2/jsshell/jsshell-linux-x86_64.zip "$AT/spidermonkey-files"; }
all="usual plain ${ONLY:-wazero go wasmtime wasmer wasmedge wamr bun spidermonkey}"
for one in $all; do ([[ $one != go ]] || one=go_; $one > "$AT/$one.log" 2>&1 || { echo "== $one failed"; tail -20 "$AT/$one.log"; }) & done; wait
grep -hE '^[0-9a-f]{64} https' "$AT"/*.log || true  # wazero alone downloads no archive
