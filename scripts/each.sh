#!/usr/bin/env bash
# Run a script once for each name, also after one that fails: each.sh SCRIPT NAME...
set -euo pipefail
script=$1 failed=()
shift
for name in "$@"; do bash "$script" "$name" || failed+=("$name"); done
echo "$# tests ran, ${#failed[@]} of them failed${failed:+: ${failed[*]}}"
(( ! ${#failed[@]} ))
