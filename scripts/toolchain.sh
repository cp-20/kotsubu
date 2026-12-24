#!/usr/bin/env bash
# Bootstrap the native toolchain in an ignored directory. rustup shares
# its normal cache. No changes to the user's default Rust or shell startup.
set -euo pipefail
cd "$(dirname "$0")/.."
root="$PWD/build/tools"
mkdir -p "$root"
rust=1.99.1
emsdk=7f4280111b8477703938110161e480c85229f710
em=7.0.5
lean=4.37.1
lean_sha=dd354d8f12414de3ca9c53290c70c38f4272bd6d6c9b659da24fd3438873bea1
cbmc=6.11.0
cbmc_sha=b3721aa541038384d7801ea3aeabbcddc3e8845ac8f1cbff637cf8dec7481ac8
[[ $(uname -sm) == 'Linux x86_64' ]] || { echo "Expected Linux x86_64" >&2; exit 1; }

# rustc embeds source locations for panic messages. An installation with
# rust-src resolves some of them differently from the minimal toolchain.
rustup toolchain install "$rust" --no-self-update --profile minimal --component rust-docs,rust-src \
    --target wasm32-unknown-unknown
if [[ ! -d "$root/emsdk/.git" ]]; then
    git init -q "$root/emsdk"
fi
if ! git -C "$root/emsdk" cat-file -e "$emsdk^{commit}" 2>/dev/null; then
    git -C "$root/emsdk" fetch -q --depth 1 https://github.com/emscripten-core/emsdk.git "$emsdk"
fi
git -C "$root/emsdk" checkout -q --detach "$emsdk"
"$root/emsdk/emsdk" install "$em"
"$root/emsdk/emsdk" activate "$em"

if [[ ! -x "$root/lean-$lean-linux/bin/lean" ]]; then
    url="https://github.com/leanprover/lean4/releases/download/v$lean/lean-$lean-linux.tar.zst"
    curl -fsSL --retry 3 "$url" -o "$root/lean.tar.zst"
    echo "$lean_sha  $root/lean.tar.zst" | sha256sum -c -
    tar --zstd -xf "$root/lean.tar.zst" -C "$root"
    rm "$root/lean.tar.zst"
fi
if [[ ! -x "$root/cbmc-$cbmc/usr/bin/cbmc" ]]; then
    url="https://github.com/diffblue/cbmc/releases/download/cbmc-$cbmc/ubuntu-24.04-cbmc-$cbmc-Linux.deb"
    curl -fsSL --retry 3 "$url" -o "$root/cbmc.deb"
    echo "$cbmc_sha  $root/cbmc.deb" | sha256sum -c -
    mkdir -p "$root/cbmc-$cbmc"
    ar p "$root/cbmc.deb" data.tar.gz | tar -xz -C "$root/cbmc-$cbmc"
    rm "$root/cbmc.deb"
fi
printf 'export RUSTUP_TOOLCHAIN=%q EMSDK_QUIET=1\n' "$rust" > "$root/env.sh"
printf 'source %q\n' "$root/emsdk/emsdk_env.sh" >> "$root/env.sh"
printf 'export PATH=%q:%q:"$PATH"\n' "$root/lean-$lean-linux/bin" "$root/cbmc-$cbmc/usr/bin" >> "$root/env.sh"
echo "Ready. Run: source build/tools/env.sh"
