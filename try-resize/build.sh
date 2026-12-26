# build.sh NAME [FOLDER with changed files]: a module with the resizers alone, in ~/kotsubu-lab/w/…/resize/
set -euo pipefail
d=$PWD/../resize; mkdir -p "$d/$1.src"; rm -f "$d/$1.src"/*
cp native/*.h native/{resize,lanczos,areas,planes,strips}.c "$d/$1.src/"
[[ $1 = now* ]] || cp try-resize/base/* "$d/$1.src/" # the code of merge-next. "now" is that of this folder
[ -z "${2:-}" ] || cp "$2"/*.[ch] "$d/$1.src/"
extra=; [[ $1 != now* ]] || extra="$d/$1.src/strips.c"
emcc -O3 -flto -DNDEBUG -msimd128 -mrelaxed-simd --profiling-funcs --no-entry -I"$d/$1.src" -Ibuild/native \
    "$d/$1.src"/{resize,lanczos,areas,planes}.c $extra try-resize/bench.c -sBINARYEN_EXTRA_PASSES=--one-caller-inline-max-function-size=30 \
    -sMODULARIZE=1 -sEXPORT_ES6=1 -sENVIRONMENT=node -sINITIAL_MEMORY=536870912 -sEXPORTED_FUNCTIONS=_malloc,_free -sEXPORTED_RUNTIME_METHODS=HEAPU8 -o "$d/$1.mjs"
node try-resize/mark.mjs "$d/$1.wasm" "$1"; wc -c "$d/$1.wasm"
