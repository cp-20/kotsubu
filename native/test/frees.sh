#!/usr/bin/env bash
# Can a function free a pointer that nobody has set? Tests only see that if they come to the same place, so the static analyzer of
# Clang looks at all ways through each file. The Clang of Emscripten doesn't have it, but that of most systems does.
#
#   frees.sh [FILE...]        ANALYZER=clang-18 frees.sh
jobs=${JOBS:-$(nproc)}
ANY_CPUS=1 source "$(dirname "$0")/../complete/env.sh"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
sysroot=$(dirname "$(readlink -f "$(command -v emcc)")")/cache/sysroot
printf '#include <stdlib.h>\n#include <wasm_simd128.h>\nstatic int find(int a, char **p) { if (a) return 1; *p = malloc(9); return 0; }\nint mistake(int a) { char *p; const int s = find(a, &p); free(p); return s; }\n' > "$tmp/mistake.c"

# look FILE [OPTION]: prints the lines that free something without a value. Older versions don't have all functions of our compiler, and with more nodes this takes
# several times as long.
look() {
    local found
    if ! found=$("$analyzer" --analyze --target=wasm32-unknown-emscripten --sysroot="$sysroot" -isystem "$sysroot/include" -std=gnu11 -msimd128 -mrelaxed-simd -I. -I"$BUILD_DIR/font" \
        '-D__builtin_ctzg(x, ...)=__builtin_ctzll(x)' '-D__builtin_clzg(x, ...)=__builtin_clzll(x)' -Xanalyzer -analyzer-config -Xanalyzer max-nodes=40000 \
        -Xanalyzer -analyzer-output=text -Xanalyzer -analyzer-disable-checker=deadcode,unix,security "$@" -o /dev/null 2>&1); then
        echo "$* can't be read:" && grep "error:" <<< "$found"
        return
    fi
    grep -A1 "warning: .* function call argument is an uninitialized value" <<< "$found" | grep -B1 "free(" || true
}
export -f look
export sysroot BUILD_DIR

for analyzer in ${ANALYZER:-clang-21 clang-20 clang-19 clang-18 clang-17 clang-16 clang}; do
    ! command -v "$analyzer" > /dev/null || [[ -z $(look "$tmp/mistake.c" | grep "free(p)") ]] || break
    analyzer=
done
if [[ ! $analyzer ]]; then
    echo "No Clang here has the static analyzer, so nobody looked for pointers without a value." >&2
    [[ ! ${CI:-} ]]
    exit
fi
export analyzer
# Some files are only for the proofs.
if (( ! $# )); then
    mapfile -t files < <(find . -name "*.c" -not -path "./test/*" -not -path "./proofs/*" -print0 | xargs -0 grep -lE "free\(" | xargs grep -L "This is only for the proofs" | sort)
    set -- "${files[@]}"
fi
# What reads AVIF files also reads HEIC files, with another Cell. Each kind has one file of its own.
looks=()
for file; do
    case $file in
    *avif-cell.c) looks+=("$file") ;;
    *heic-cell.c) looks+=("$file -DHEIC") ;;
    *)
        looks+=("$file")
        ! grep -qE '"(../)?avif-(cell|colors|file)\.h"' "$file" || looks+=("$file -DHEIC") ;;
    esac
done
found=$(printf '%s\n' "${looks[@]}" | xargs -P "$jobs" -I{} bash -c 'look {}')
if [[ $found ]]; then
    echo "$found"
    exit 1
fi
echo "$# files never free a pointer without a value, says $analyzer."
