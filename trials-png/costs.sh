node trials-png/plain-streams.mjs ../streams
node trials-png/costs.mjs && cp native/zlib-reader.c trials-png/twin.c && sed -i 's/#include "/#include "..\/native\//' trials-png/twin.c && echo 'const char twin_name[] __attribute__((used)) = "other bytes";' >> trials-png/twin.c
rm -rf build/inf; for v in base twin noload splat hot nostore nocopy chain events; do bash trials-png/build.sh $v & done; wait; ls build/inf/*.cjs | wc -l; ls ../streams | wc -l
node --no-liftoff --wasm-enforce-bounds-checks trials-png/costs-run.mjs ../streams
