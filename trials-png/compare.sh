# compare.sh: whole conversions with the three packages, in turns. FLAGS for V8
grep -m1 'model name' /proc/cpuinfo; echo "flags: ${FLAGS:-}"
H="node ${FLAGS:-} --wasm-enforce-bounds-checks trials-png/whole.mjs build/old,build/control,build/new"
TITLE=photos MS=200 $H ../streams/p*.png
TITLE=screens MS=${MS:-60} $H ../pictures/screens/*.png
