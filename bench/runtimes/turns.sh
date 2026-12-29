# For run.sh: every runtime in ONLY (all of them without it) with every module that it accepts, TURNS times one after another, on the CPU that one-cpu.sh chose. $RAW gets NAME-TURN.json and compile.txt
set -uo pipefail
code=$AT/code R=${ROUNDS:-12} S=${SKIPPED:-4}; rm -rf "$code"; mkdir -p "$code"
memory() { /usr/bin/time -o "$AT/memory.txt" -f %M "$@"; }
wanted() { [[ -z ${ONLY:-} || " v8 $ONLY " == *" ${1%%-*} "* ]]; }
# NAME COMMAND: compiles to $code/NAME. compile.txt gets the milliseconds, the most memory in MB, and the bytes of the machine code, or the error
compile() {
    wanted $1 || return 0; local name=$1 start took ms; shift; start=$(date +%s%N)
    if memory "$@" > "$code/$name.out" 2> "$code/$name.err" && [[ -s $code/$name ]]; then
        took=$((($(date +%s%N) - start) / 1000000)); ms=$(tail -1 "$code/$name.out"); [[ $ms =~ ^[0-9]+\.[0-9]$ ]] || ms=$took
        echo "$ms" > "$code/$name.ms"; echo "$name $ms $(($(tail -1 "$AT/memory.txt") / 1024)) $(stat -c %s "$code/$name")"
    else echo "$name failed: $(cat "$code/$name.err" "$code/$name.out" | grep -v '^Command exited' | tr '\n' ' ' | head -c 400)"; fi | tee -a "$RAW/compile.txt"
}
for m in usual plain; do W=$AT/$m/raster.wasm
    for c in cranelift winch; do compile wasmtime-$c-$m "$AT/wasmtime" --compile $c "$W" "$code/wasmtime-$c-$m"; done
    for c in cranelift singlepass; do compile wasmer-$c-$m "$AT/wasmer" --compile $c "$W" "$code/wasmer-$c-$m"; done
    # Only the program of Wasmer has LLVM, not its library. The library runs what the program has compiled.
    compile wasmer-llvm-$m "$AT/wasmer-files/bin/wasmer" compile --llvm --enable-simd --enable-relaxed-simd -o "$code/wasmer-llvm-$m" "$W"
    compile wasmedge-aot-$m "$AT/wasmedge-files/bin/wasmedgec" "$W" "$code/wasmedge-aot-$m"
    compile wamr-aot-$m "$AT/wamr-files/wamrc" -o "$code/wamr-aot-$m" "$W"
done
# HOST NAME [PROGRAM]
finish() { local file=$RAW/$1-$turn.json; if [[ -s $file ]]; then node -e 'const f = require("fs"), [file, kb] = process.argv.slice(1), r = JSON.parse(f.readFileSync(file)); r.high ??= kb / 1024; f.writeFileSync(file, JSON.stringify(r))' "$file" "$(tail -1 "$AT/memory.txt")"; else echo "$1 stopped: $(tr '\n' ' ' < "$AT/run.txt" | head -c 400)" | tee -a "$RAW/stopped.txt"; fi; }
engine() { wanted $1 || return 0; local name=$1 module=$2; shift 2; memory "$@" bench/runtimes/engine.mjs "$AT/$module/raster.wasm" "$J" $R $S "$RAW/$name-$turn.json" > "$AT/run.txt" 2>&1; finish $name; }
native() { local name=$1; [[ -s $code/$name.ms ]] || return 0; memory "$AT/${name%%-*}" "$code/$name" "$J" $R $S "$RAW/$name-$turn.json" "$(cut -d- -f2 <<< $name)" "$(cat "$code/$name.ms")" > "$AT/run.txt" 2>&1; finish $name; }
J=$AT/jobs/jobs.txt
# The last turn, m, only converts one large photo and is for the memory: with all files in a process, its garbage collector may keep much more than it needs.
for turn in $(seq ${TURNS:-3}) m; do
    [[ $turn != m ]] || J=$AT/jobs/memory.txt R=12 S=4
    for m in usual plain; do
        engine v8-$m $m node; engine bun-$m $m "$AT/bun-files/bun-linux-x64/bun"; engine spidermonkey-$m $m env LD_LIBRARY_PATH="$AT/spidermonkey-files" "$AT/spidermonkey-files/js"
        for name in wasmtime-{cranelift,winch} wasmer-{cranelift,singlepass,llvm} wasmedge-aot wamr-aot; do native $name-$m; done
    done
    if wanted wazero; then for m in usual plain; do memory "$AT/wazero" "$AT/$m/raster.wasm" "$J" $R $S "$RAW/wazero-$m-$turn.json" > "$AT/run.txt" 2>&1; finish wazero-$m; done; fi
    if wanted go && [[ -x $AT/go ]]; then memory "$AT/go" - "$J" $R $S "$RAW/go-plain-$turn.json" > "$AT/run.txt" 2>&1; finish go-plain; fi
done
