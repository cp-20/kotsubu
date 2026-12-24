#!/usr/bin/env bash
# Everything from the downloads to the page. See bench/README.md.
set -euo pipefail
cd "$(dirname "$0")/.."
if (( $# > 1 )) || [[ -n ${1:-} && ! $1 =~ ^--(smoke|every=[0-9]+)$ ]]; then
    echo "Usage: npm run bench [-- --smoke | --every=N]" >&2
    exit 2
fi
node scripts/assemble.mjs --check
for step in fetch measure verify stages report; do
    node "bench/$step.mjs" "$@"
done
