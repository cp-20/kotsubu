#!/usr/bin/env bash
# rest.sh: on the lab server: the pictures at 360 px that the failed part 10 of "check" had after its thin picture
set -euo pipefail
cd "$(dirname "$0")/../.."
bash native/proto/build-real.sh old h 2>&1 | grep error || true
echo '[{"name":"0.3.0","module":"old"},{"name":"h","module":"h","knobs":{}}]' > build/rest.json
for i in 36 37 38 39; do BUTTER=1 Q=50,60,65,70,75,78,80,82,84,85,88,90,93 WIDTH=360 FROM=1 EVERY=2 SHARD=$i/40 OUT=$PWD/build/check-360.10.$((i-36)).json node --wasm-enforce-bounds-checks native/proto/tune.mjs build/rest.json; done; ls -la build/check-360.*
