# mixed.sh: is a kernel for four rows with different filters worth it?
grep -m1 'model name' /proc/cpuinfo; mkdir -p build/mixed ../enc ../oxi
node trials-png/make-mixed.mjs; emcc -std=gnu11 -O3 -flto -DNDEBUG -msimd128 -mrelaxed-simd -Inative -Itrials-png trials-png/mixed.c -sERROR_ON_UNDEFINED_SYMBOLS=0 -sBINARYEN_EXTRA_PASSES=--one-caller-inline-max-function-size=30 -sALLOW_MEMORY_GROWTH=1 -sMODULARIZE=1 -sENVIRONMENT=node -sEXPORTED_RUNTIME_METHODS=HEAPU8 -o build/mixed/mixed.cjs 2>&1 | grep -E "error" ; ls -l build/mixed | tail -2
curl -sL https://github.com/shssoichiro/oxipng/releases/download/v9.1.3/oxipng-9.1.3-x86_64-unknown-linux-musl.tar.gz | tar xz -C ../oxi; export OXIPNG=$(find ../oxi -name oxipng -type f | head -1); echo "oxipng: $OXIPNG"
export BUILD_DIR=$PWD/build/native; rm -rf build/old; cp -r dist build/old
time node trials-png/encoders.mjs ../enc
node trials-png/mixed.mjs ../enc/{sharp,kotsubu,ffmpeg,magick,paeth,oxipng}
