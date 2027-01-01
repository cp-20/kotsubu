#!/usr/bin/env bash
# runtimes.sh FOLDER: gets Bun and Deno for test/serve.test.mjs, and says where they are, as lines for $GITHUB_ENV or a shell:
#   export $(bash scripts/runtimes.sh /tmp/runtimes) && node --test test/serve.test.mjs
# They aren't in package.json, because nobody needs 200 MB of them for anything else. npm checks what it downloads, and none of their scripts run.
set -euo pipefail
bun=1.5.0 deno=2.7.14; mkdir -p "$1"; to=$(cd "$1" && pwd)
case $(uname -m) in x86_64) a=x64 b=x64 ;; aarch64) a=aarch64 b=arm64 ;; *) echo "No Bun and Deno for $(uname -m)" >&2; exit 1 ;; esac
[[ $(cat "$to/versions" 2> /dev/null) == "$bun $deno" ]] || {
    npm install --prefix "$to" --no-save --ignore-scripts --no-audit --no-fund "@oven/bun-linux-$a@$bun" "@deno/linux-$b-glibc@$deno" >&2
    chmod +x "$to/node_modules/@oven/bun-linux-$a/bin/bun" "$to/node_modules/@deno/linux-$b-glibc/deno"
    echo "$bun $deno" > "$to/versions"
}
BUN=$to/node_modules/@oven/bun-linux-$a/bin/bun DENO=$to/node_modules/@deno/linux-$b-glibc/deno
[[ $("$BUN" --version) == "$bun" && $("$DENO" --version) == "deno $deno "* ]] || { echo "These aren't Bun $bun and Deno $deno." >&2; exit 1; }
# With ALL_PLATFORMS, a test that would be left out fails.
printf '%s\n' "BUN=$BUN" "DENO=$DENO" ALL_PLATFORMS=1
