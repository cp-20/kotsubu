mkdir -p build/lanes; emcc -std=gnu11 -O2 -msimd128 -mrelaxed-simd -Wall -Inative trials-lanes/compare.c -sALLOW_MEMORY_GROWTH=1 -sSTACK_SIZE=1MB -o build/lanes/compare.cjs 2>&1 | grep -E 'error|warning: [^u]' | head -20
timeout 50 node build/lanes/compare.cjs
