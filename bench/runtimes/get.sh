# For run.sh: both modules, and all runtimes from their official packages. Each one is on its own, so one that fails doesn't stop the others.
set -uo pipefail
root=$PWD
all="usual plain ${ONLY:-wazero go wasmtime wasmer wasmedge wamr bun spidermonkey}"
# packages.txt has the address and the SHA-256 digest of each archive. Nothing is unpacked before all of them are right.
fetch() { local file=$AT/${2##*/}; [[ -s $file ]] || { curl -sSfL --retry 3 -o "$file.part" "$2" && mv "$file.part" "$file"; } || { echo "No answer: $2" >&2; return 1; }
    echo "$1  $file" | sha256sum --check --status || { echo "Another file than the one that was measured, with the digest $(sha256sum < "$file" | cut -c1-64): $file from $2" >&2; return 1; }; }
wait_for=(); while read -r name digest address; do [[ " $all " != *" $name "* ]] || { fetch "$digest" "$address" & wait_for+=($!); }; done < bench/runtimes/packages.txt
for one in "${wait_for[@]}"; do wait "$one" || bad=1; done; [[ -z ${bad:-} ]] || exit 1
# NAME: its archives into $AT/NAME-files
unpack() { local name address file; mkdir -p "$AT/$1-files"; while read -r name _ address; do [[ $name == "$1" ]] || continue
    file=$AT/${address##*/}; case $file in *.zip) unzip -qo "$file" -d "$AT/$1-files";; *) tar xf "$file" -C "$AT/$1-files";; esac || return 1; done < bench/runtimes/packages.txt; }
host() { gcc -O2 -Wall -Ibench/runtimes/c "$@"; }
usual() { OUT_DIR=$AT/usual bash native/compact.sh; }
# wazero and WAMR don't know relaxed SIMD.
plain() { RELAXED=0 OUT_DIR=$AT/plain bash native/compact.sh; }
wazero() { cd bench/runtimes/wazero && go build -o "$AT/wazero" .; }
# The Go package of this repository, which has its own copy of the module
go_() { [[ -e go/go.mod ]] || return 0; cd bench/runtimes/go && go build -o "$AT/go" .; }
wasmtime() { local at=$AT/wasmtime-files/wasmtime-v52.0.1-x86_64-linux-c-api; unpack wasmtime || return 1
    host -DWASMTIME -I"$at/include" bench/runtimes/c/capi.c -o "$AT/wasmtime" -L"$at/lib" -lwasmtime -Wl,-rpath,"$at/lib"; }
wasmer() { local at=$AT/wasmer-files; unpack wasmer || return 1
    host -DWASMER -I"$at/include" bench/runtimes/c/capi.c -o "$AT/wasmer" -L"$at/lib" -lwasmer -Wl,-rpath,"$at/lib"; }
wasmedge() { local at=$AT/wasmedge-files; unpack wasmedge || return 1
    host -I"$at/include" bench/runtimes/c/wasmedge.c -o "$AT/wasmedge" -L"$at/lib64" -lwasmedge -Wl,-rpath,"$at/lib64"; }
# WAMR has no library to download. So this is the source of the release, and the compiler (wamrc) from the package.
# Its fast interpreter, which nothing here uses, would download another library while it is built.
wamr() { local v=2.4.6 at=$AT/wamr-files; unpack wamr || return 1
    local source=$at/wasm-micro-runtime-WAMR-$v; cmake -S "$source/product-mini/platforms/linux" -B "$at/out" -DCMAKE_BUILD_TYPE=Release -DWAMR_BUILD_FAST_INTERP=0 -DWAMR_BUILD_LIBC_WASI=0 -DWAMR_BUILD_LIBC_BUILTIN=0 && cmake --build "$at/out" -j4 || return 1
    host -DWAMR "-DVERSION=\"$v\"" -I"$source/core/iwasm/include" bench/runtimes/c/capi.c -o "$AT/wamr" "$at/out/libiwasm.a" -lm -ldl -lpthread; }
bun() { unpack bun; }
spidermonkey() { unpack spidermonkey; }
for one in $all; do ([[ $one != go ]] || one=go_; $one > "$AT/$one.log" 2>&1 || { echo "== $one failed"; tail -20 "$AT/$one.log"; }) & done; wait
