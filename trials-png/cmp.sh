# cmp.sh VARIANT...: build and compare in about 40 s
bash trials-png/build.sh base "$@" || exit 1
MS=${MS:-20} timeout ${LIMIT:-80} node --no-liftoff --wasm-enforce-bounds-checks trials-png/run.mjs ../streams base "$@"
