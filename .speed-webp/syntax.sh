# syntax.sh NAME...: only the syntax, within a second
for n; do clang --target=wasm32-unknown-unknown -msimd128 -mrelaxed-simd -ffreestanding -fsyntax-only -Wall -Wno-unused-function -Wno-macro-redefined -isystem /tmp/claude-1002/-home-cp20--t3-worktrees-kotsubu-t3-83f7d369-09592bab5b1ac515/902069b2-7c64-4bc9-909a-38f3a9f1afa7/scratchpad/stub -Isrc/$n/native bench.c && echo "$n is fine"; done
