# repeats.sh: ways to copy long matches, against today's reader and a twin of it
node trials-png/repeats.mjs; PICTURES=$PWD/../pictures/ node trials-png/tiff-streams.mjs ../streams & cp native/zlib-reader.c trials-png/twin.c; sed -i "s/#include \"/#include \"..\/native\//" trials-png/twin.c; echo "const char twin_name[] __attribute__((used)) = \"other bytes\";" >> trials-png/twin.c
for v in base twin again joined fixed fixed64; do bash trials-png/build.sh $v & done; wait
for order in "base twin again joined fixed fixed64" "base fixed64 fixed joined again twin"; do MS=${MS:-45} TOP=${TOP:-16} node --no-liftoff --wasm-enforce-bounds-checks trials-png/run.mjs ../streams $order; done
