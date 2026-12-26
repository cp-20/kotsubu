# order.sh: whole conversions with the two packages in both orders, and with a control that has other bytes
cp -r build/control build/twin
node -e 'const f="build/twin/wasm/raster.wasm",fs=require("fs");fs.writeFileSync(f,Buffer.concat([fs.readFileSync(f),Buffer.from([0,6,4,116,119,105,110,1])]))'
H="node --wasm-enforce-bounds-checks trials-png/whole.mjs"; mkdir -p $OUT
node trials-png/apng.mjs ../apng
for l in build/old,build/new build/new,build/old; do
MS=60 TITLE="all screens" $H $l ../pictures/screens/*.png
MS=300 TITLE=photos $H $l ../streams/p*.png
MS=400 TITLE="APNG of Kotsubu" $H $l ../apng/k*.png
MS=400 TITLE="APNG of ffmpeg" $H $l ../apng/f*.png
done
MS=300 TITLE=photos $H build/old,build/twin,build/new ../streams/p*.png
