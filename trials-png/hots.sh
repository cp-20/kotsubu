# hots.sh: where whole conversions spend their time, new package
P=../pictures/screens
EACH=1 TITLE=photos node trials-png/groups.mjs ../streams/p*.png; TITLE=screens node trials-png/groups.mjs $P/*.png
H="node --no-liftoff --wasm-enforce-bounds-checks trials-png/hot.mjs build/new.symbols"
export PACK=build/new
TOP=24 TITLE=photos TIMES=20 $H ../streams/p*.png
TOP=24 TITLE="slow screens" TIMES=20 $H $P/0{81,43,06,18,99,64,47,72,54,33}.png
TOP=24 TITLE="other screens" TIMES=20 $H $(ls $P/*.png | grep -vE "/0(81|43|06|18|99|64|47|72|54|33).png" | awk 'NR%3==0')
