#!/usr/bin/env bash
# Bootstrap the native toolchain in an ignored directory: toolchain.sh [emscripten] [lean] [cbmc] [z3]
set -euo pipefail
(( $# )) || set -- emscripten lean cbmc z3
wanted=" $* "
for name in "$@"; do
    [[ $name =~ ^(emscripten|lean|cbmc|z3)$ ]] || { echo "Unknown tool: $name" >&2; exit 2; }
done
cd "$(dirname "$0")/.."
root="$PWD/build/tools"
mkdir -p "$root"
emsdk=7f4280111b8477703938110161e480c85229f710
em=7.0.5
lean=4.37.1
lean_sha=dd354d8f12414de3ca9c53290c70c38f4272bd6d6c9b659da24fd3438873bea1
cbmc=6.11.0
cbmc_sha=b3721aa541038384d7801ea3aeabbcddc3e8845ac8f1cbff637cf8dec7481ac8
z3=5.5.0
z3_sha=fd14a8733748c4e5a6f8aa458ab592753436c97ee0900a17bcfd6f618bc7d060
[[ $(uname -sm) == 'Linux x86_64' ]] || { echo "Expected Linux x86_64" >&2; exit 1; }

if [[ $wanted == *' emscripten '* ]]; then
    if [[ ! -d "$root/emsdk/.git" ]]; then
        git init -q "$root/emsdk"
    fi
    if ! git -C "$root/emsdk" cat-file -e "$emsdk^{commit}" 2>/dev/null; then
        git -C "$root/emsdk" fetch -q --depth 1 https://github.com/emscripten-core/emsdk.git "$emsdk"
    fi
    git -C "$root/emsdk" checkout -q --detach "$emsdk"
    "$root/emsdk/emsdk" install "$em"
    "$root/emsdk/emsdk" activate "$em"
fi

if [[ $wanted == *' lean '* && ! -x "$root/lean-$lean-linux/bin/lean" ]]; then
    url="https://github.com/leanprover/lean4/releases/download/v$lean/lean-$lean-linux.tar.zst"
    curl -fsSL --retry 8 --retry-all-errors "$url" -o "$root/lean.tar.zst"
    echo "$lean_sha  $root/lean.tar.zst" | sha256sum -c -
    tar --zstd -xf "$root/lean.tar.zst" -C "$root"
    rm "$root/lean.tar.zst"
fi
if [[ $wanted == *' cbmc '* && ! -x "$root/cbmc-$cbmc/usr/bin/cbmc" ]]; then
    url="https://github.com/diffblue/cbmc/releases/download/cbmc-$cbmc/ubuntu-24.04-cbmc-$cbmc-Linux.deb"
    curl -fsSL --retry 8 --retry-all-errors "$url" -o "$root/cbmc.deb"
    echo "$cbmc_sha  $root/cbmc.deb" | sha256sum -c -
    mkdir -p "$root/cbmc-$cbmc"
    ar p "$root/cbmc.deb" data.tar.gz | tar -xz -C "$root/cbmc-$cbmc"
    rm "$root/cbmc.deb"
fi
if [[ $wanted == *' z3 '* && ! -x "$root/z3-$z3/bin/z3" ]]; then
    # This is only the program, from an archive of the project that is made for older systems, too.
    url="https://files.pythonhosted.org/packages/7e/46/fae38234604627a175c91baa0a02bcb4c42786e33102a0f83cd3604e5965/z3_solver-$z3.0-py3-none-manylinux_2_27_x86_64.whl"
    curl -fsSL --retry 8 --retry-all-errors "$url" -o "$root/z3.zip"
    echo "$z3_sha  $root/z3.zip" | sha256sum -c -
    mkdir -p "$root/z3-$z3/bin"
    unzip -p "$root/z3.zip" "z3_solver-$z3.0.data/data/bin/z3" > "$root/z3-$z3/bin/z3"
    chmod +x "$root/z3-$z3/bin/z3"
    rm "$root/z3.zip"
fi
printf 'export EMSDK_QUIET=1\n' > "$root/env.sh"
[[ ! -e $root/emsdk/emsdk_env.sh ]] || printf 'source %q\n' "$root/emsdk/emsdk_env.sh" >> "$root/env.sh"
printf 'export PATH=%q:%q:%q:"$PATH"\n' "$root/lean-$lean-linux/bin" "$root/cbmc-$cbmc/usr/bin" "$root/z3-$z3/bin" >> "$root/env.sh"
echo "Ready. Run: source build/tools/env.sh"
