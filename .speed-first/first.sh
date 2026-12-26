#!/usr/bin/env bash
# first.sh NAME=COMMIT NAME=COMMIT...: compare the first conversions after warmUp() on GitHub Actions. Call it in the root of a worktree
# that has this folder as .speed-first. The first one is the base. PARTS=8, EACH=6 pictures of each group, NODE and WORKERD: seconds.
# LATER=SECONDS measures requests 10 and 200 and the bytes of lossless results instead.
# NAME=COMMIT:FILE uses FILE instead of src/engine/warm-up.mjs.
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"; names=(); rm -f .speed-first/v/*
for x; do name=${x%%=*} rest=${x#*=}; commit=${rest%%:*}; names+=("$name"); t=$(mktemp -d); git archive "$commit" native | tar x -C "$t"
    git diff --quiet "$commit" HEAD -- src ':!src/engine/warm-up.mjs' || echo "careful: src/ of $commit differs from this worktree, which is used for both"
    (cd "$t"; find native -type f \( -path 'native/proofs/memory/*.h' -o -not -path 'native/proofs/*' -a -not -path 'native/test/readers/*' \) > list; tar czf out.src -T list); mv "$t/out.src" ".speed-first/v/$name.src"; rm -rf "$t"
    if [[ $rest == *:* ]]; then cp "${rest#*:}" ".speed-first/v/$name-warm-up.mjs"; else git show "$commit:src/engine/warm-up.mjs" > ".speed-first/v/$name-warm-up.mjs"; fi; done
LINES_EACH=12 ~/.local/share/kotsubu-workers/gha -p "${PARTS:-8}" -t 60 -T emscripten -b first "LATER=${LATER:-} EACH=${EACH:-6} NODE=${NODE:-420} WORKERD=${WORKERD:-420} bash .speed-first/job.sh ${names[*]}" || echo "careful: some parts failed"
node ".speed-first/show${LATER:+-later}.mjs" "$(ls -td ~/.local/share/kotsubu-workers/reports/gha/"$(basename "$PWD" | sed "s/^t3-//" | cut -c1-8)"-first-* | head -1)"
