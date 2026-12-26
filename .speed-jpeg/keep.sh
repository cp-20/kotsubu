#!/usr/bin/env bash
# Keep the sources as they are now as variant NAME (or those of a commit: keep.sh NAME COMMIT)
set -euo pipefail
mkdir -p .speed-jpeg/v; t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
if [ "${2:-}" ]; then git archive "$2" native | tar x -C "$t"; else cp -a native "$t/"; fi
# Of the proofs, the C files include some headers.
(cd "$t"; find native -type f \( -path 'native/proofs/memory/*.h' -o -not -path 'native/proofs/*' -a -not -path 'native/test/readers/*' -a -not -path 'native/build/*' \) > list; tar czf out.src -T list)
mv "$t/out.src" ".speed-jpeg/v/$1.src"; ls -la ".speed-jpeg/v/$1.src"
