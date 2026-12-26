# look.sh FILE: warnings of the preprocessor for the proofs, e.g. macros with the same name
cd native && gcc -E -DCBMC -DNDEBUG -std=gnu11 -include proofs/memory/wasm32.h -Iproofs/memory -I. "$1" 2>&1 >/dev/null </dev/null | grep -E "warning|error" | head
