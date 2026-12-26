set -uo pipefail
export OUT=$PWD/out; mkdir -p "$OUT"
(
set -euo pipefail
export BUILD_DIR="$PWD/build/native" OUT_DIR="$PWD/build/wasm" ANY_CPUS=1
export EMCC_CORES=4 BINARYEN_CORES=4 JOBS=4
result=0
if [[ $PART == 1 || $PART == 2 ]]; then
    node native/proofs/memory/prove.mjs --file webp.c --jobs 4 --memory 3 --shard "$PART/2" || result=1
else
    git apply - <<'CHANGES'
diff --git a/native/gif-planes.c b/native/gif-planes.c
index f348383d..5429bdf7 100644
--- a/native/gif-planes.c
+++ b/native/gif-planes.c
@@ -302,7 +302,9 @@ scaled(vec sums, vec scale)
 /* Store the values of a block: two rows of brightness, and four values of U
  * and of V. `at` is where its line begins in a quarter of the brightness.
  * Both rows go into the same square of the mask. Save their common
- * brightness marks in the first byte and the color marks in the second. */
+ * marks in the first byte. For the neighboring squares, use only the
+ * changes of color rounded to the nearest 16. Video colors are from
+ * 16 to 240, so adding 8 keeps each of them in its byte. */
 INLINE unsigned
 put_values(const Planes *p, uint32_t at, int block, vec both, vec uv)
 PROMISE(
@@ -317,10 +319,14 @@ PROMISE(
 	uint8_t *const u = p->y + 4 * quarter + at + PLANES_BLOCK / 2 * block, *const v = u + quarter;
 	const vec old = wasm_v128_load64_lane(y + stride, wasm_v128_load64_zero(y), 1);
 	const vec light = wasm_v128_xor(both, old);
-	const vec color = wasm_v128_xor(uv, wasm_v128_load32_lane(v, wasm_v128_load32_zero(u), 1));
+	const vec then = wasm_v128_load32_lane(v, wasm_v128_load32_zero(u), 1);
+	const vec bias = wasm_i8x16_splat(8);
+	const vec color = wasm_v128_xor(wasm_i8x16_add(uv, bias), wasm_i8x16_add(then, bias));
 	const vec rows = wasm_v128_or(light, wasm_i64x2_shuffle(light, light, 1, 0));
+	const vec both_rows = wasm_i64x2_shuffle(rows, wasm_i64x2_splat(0), 0, 2);
 	const vec tint = wasm_v128_or(color, wasm_i32x4_shuffle(color, color, 1, 0, 1, 0));
-	const vec changes = wasm_i8x16_shuffle(rows, tint, 0, 1, 2, 3, 4, 5, 6, 7, 16, 16, 17, 17, 18, 18, 19, 19);
+	const vec columns = pick8(tint, 0, 0, 1, 1, 2, 2, 3, 3, 0, 0, 1, 1, 2, 2, 3, 3);
+	const vec changes = wasm_v128_and(wasm_v128_or(both_rows, columns), wasm_i64x2_const(-1, 0xf0f0f0f0f0f0f0f0ULL));
 	wasm_v128_store64_lane(y, both, 0);
 	wasm_v128_store64_lane(y + stride, both, 1);
 	wasm_v128_store32_lane(u, uv, 0);
@@ -328,8 +334,8 @@ PROMISE(
 	return wasm_i8x16_bitmask(wasm_i8x16_ne(changes, wasm_i8x16_splat(0)));
 }
 
-/* The marks of a line: a byte for each block, first those of brightness,
- * and two more for each word from there on those of color */
+/* The marks of a line: a byte for each block, first those of the pixels
+ * themselves, and two more for each word from there on those of their neighbors */
 INLINE uint8_t *
 line_marks(const Planes *p, int line)
 {
@@ -1110,7 +1116,7 @@ PROMISE(
 		reduce_runs(p, line, canvas, runs, number);
 }
 
-/* A changed color reaches one more pixel on every side of its 2 x 2
+/* A changed rounded color reaches one more pixel on every side of its 2 x 2
  * group. Expand only those marks. `above` carries the colors of the
  * preceding pair of rows, before the marks become one per pixel. */
 static void
diff --git a/native/webp.c b/native/webp.c
index 02b0c1d8..524da4f5 100644
--- a/native/webp.c
+++ b/native/webp.c
@@ -1753,6 +1753,22 @@ PROMISE(
 	return (Rect) { x, y, between(1, right - x, w - x), between(1, bottom - y, h - y) };
 }
 
+/* Compare pixels as they are. For planes use the same rounding as
+ * for the colors of neighboring groups in the GIF reader. */
+static inline int
+edge_change(const uint8_t *a, int distance, int n, int pixels)
+PROMISE(needs(n >= 1 && n <= 1 << 15 && distance >= n && distance <= 1 << 16 && object(a, distance + n)) writes())
+{
+	const uint8_t *const b = a + distance;
+	if (pixels)
+		return memcmp(a, b, n);
+	for (int i = 0; i < n; i++)
+	COUNTS(i, n)
+		if (((a[i] + 8) ^ (b[i] + 8)) >= 16)
+			return 1;
+	return 0;
+}
+
 /* At a cut, the decoder repeats the last color instead of taking the one
  * across the cut. Is there a difference, even at a corner? Columns here
  * are bytes: one per color in a plane, eight per pair of BGRA pixels. */
@@ -1774,9 +1790,9 @@ PROMISE(
 	for (int i = 0; i < dy; i++)
 	COUNTS(i, dy)
 	{
-		if (r.y && memcmp(p + row_offset(r.y - dy + i, h, stride) + r.x, p + row_offset(r.y + i, h, stride) + r.x, r.w))
+		if (r.y && edge_change(p + lines_start(r.y - dy + i, dy, h - 1, stride) + r.x, dy * stride, r.w, pixels))
 			return 1;
-		if (bottom < h && memcmp(p + row_offset(bottom - dy + i, h, stride) + r.x, p + row_offset(bottom + i, h, stride) + r.x, r.w))
+		if (bottom < h && edge_change(p + lines_start(bottom - dy + i, dy, h - 1, stride) + r.x, dy * stride, r.w, pixels))
 			return 1;
 	}
 	if (r.x || right < w) {
@@ -1785,7 +1801,7 @@ PROMISE(
 		COUNTS(y, end)
 		{
 			const uint8_t *const row = p + row_offset(y, h, stride);
-			if ((r.x && memcmp(row + r.x - dx, row + r.x, dx)) || (right < w && memcmp(row + right - dx, row + right, dx)))
+			if ((r.x && edge_change(row + r.x - dx, dx, dx, pixels)) || (right < w && edge_change(row + right - dx, dx, dx, pixels)))
 				return 1;
 		}
 	}
diff --git a/native/test/gif-planes.c b/native/test/gif-planes.c
index d5054b8f..f44f5076 100644
--- a/native/test/gif-planes.c
+++ b/native/test/gif-planes.c
@@ -87,8 +87,9 @@ changed_at(const uint32_t *before, const uint32_t *now, int w, int h, int x, int
 	const int row = y & 1 ? smaller(y + 1, h - 1) : y ? y - 1 : 0;
 	const int around[] = { y * w + next, row * w + x, row * w + next };
 	for (int k = 0; k < 3; k++)
-		if ((before[around[k]] ^ now[around[k]]) >> 8)
-			return 1;
+		for (int c = 8; c <= 16; c += 8)
+			if (((before[around[k]] >> c & 255) + 8) / 16 != ((now[around[k]] >> c & 255) + 8) / 16)
+				return 1;
 	return 0;
 }
 
diff --git a/native/test/formulas.mjs b/native/test/formulas.mjs
index dcfc790c..d2dba168 100644
--- a/native/test/formulas.mjs
+++ b/native/test/formulas.mjs
@@ -2974,8 +2974,9 @@ proof("GIF_PLANES", [[1, 1, 16384, 254, 64000], [2, 1, 15000, 253, 63990], [2, 2
     }
 });
 
-// The first row has the changes of brightness in either row, the second
-// has the changes of color at both columns of each pair.
+// The first row has all changes in either row. The second marks only
+// the changes of rounded color for the neighboring squares.
+const roundedColor = value => Extract(7, 4, value.add(8));
 proof("GIF_PLANES", [[3, 0], [3, 2]], function* planes_put(execute, blocks, block) {
     const words = Math.ceil(blocks / 2), quarter = 8 * words, places = many(24, i => i < 16 ? (i >> 3) * 16 * words + 8 * block + i % 8 : (4 + (i - 16 >> 2)) * quarter + 4 * block + i % 4);
     const prepare = m => {
@@ -2988,8 +2989,9 @@ proof("GIF_PLANES", [[3, 0], [3, 2]], function* planes_put(execute, blocks, bloc
         zip(places, m.values).forEach(([place, x]) => now[place] = x);
         yield* zip(m.read(OUT, 6 * quarter), now);
         const changed = places.map(i => now[i].ne(m.old[i]));
-        const light = many(8, i => Or(changed[i], changed[i + 8]));
-        const color = many(8, i => Or(changed[16 + (i >> 1)], changed[20 + (i >> 1)]));
+        const light = many(8, i => Or(changed[i], changed[i + 8], changed[16 + (i >> 1)], changed[20 + (i >> 1)]));
+        const different = places.map(i => roundedColor(now[i]).ne(roundedColor(m.old[i])));
+        const color = many(8, i => Or(different[16 + (i >> 1)], different[20 + (i >> 1)]));
         yield [whole(low16(m.returned)), whole(bitsOf([...light, ...color]))];
     }
 });
@@ -3026,8 +3028,9 @@ proof("GIF_PLANES", [[8, 2, 0, 0], [11, 4, 1, 0], [19, 3, 1, 0], [3, 1, 0, 0], [
         for (let y = 0; y < 2; y++) {
             const marks = m.read(LAST + 4 * words * line + 2 * words * y, blocks);
             for (let x = 0; x < 8 * blocks; x++) {
-                const places = y ? [colorAt(0, x), colorAt(1, x)] : [lightAt(0, x), lightAt(1, x)];
-                yield [Extract(x % 8, x % 8, marks[x >> 3]), If(Or(places.map(i => now[i].ne(m.old[i]))), BitVecVal(1, 1), 0)];
+                const places = [colorAt(0, x), colorAt(1, x), ...y ? [] : [lightAt(0, x), lightAt(1, x)]];
+                const value = a => y ? roundedColor(a) : a;
+                yield [Extract(x % 8, x % 8, marks[x >> 3]), If(Or(places.map(i => value(now[i]).ne(value(m.old[i])))), BitVecVal(1, 1), 0)];
             }
         }
     }
diff --git a/native/test/passes.txt b/native/test/passes.txt
index 5fab49e1..6fba7c5d 100644
--- a/native/test/passes.txt
+++ b/native/test/passes.txt
@@ -1490,9 +1490,8 @@ webp.c
     copy_rect copy: 1 result + 65536
     cuts_color 1: 65536
     cuts_color 2: 65536
-    cuts_color copy 1: 65536
-    cuts_color copy 2: 65536
-    cuts_color copy 3: 65536
+    edge_change: 0.25 result + 65536
+    edge_change copy: 65536
     find_recent: 65536
     find_visible 1: 65536
     find_visible 2: 0.125 result + 65536
CHANGES
    node native/proofs/memory/prove.mjs --file webp.c --file gif-planes.c --jobs 4 --memory 3 --shard "$((PART-2))/2" || result=1
fi
bash native/compact.sh; cp build/wasm/raster.{wasm,mjs} dist/wasm/
case "$PART" in
1)
export KEEP="$PWD/build/keep"
mkdir -p "$KEEP"
bash native/test/references.sh
bash native/test/run.sh > "$OUT/codecs.log" 2>&1 || { tail -20 "$OUT/codecs.log"; result=1; }
for i in 1 2 3; do
    bash native/test/readers/run.sh --shard "$i/3" > "$OUT/readers-$i.log" 2>&1 || { tail -25 "$OUT/readers-$i.log"; result=1; }
done
COUNT=1 OUT_DIR="$BUILD_DIR/counted" bash native/compact.sh
cp native/test/passes.txt "$OUT/proposed.txt"
node native/test/passes.mjs build/native/counted/raster.mjs --files "$KEEP" --rounds 3000 --write > "$OUT/fit.log" 2>&1 || { head -15 "$OUT/fit.log"; result=1; }
cp native/test/passes.txt "$OUT/fit.txt"
diff -u "$OUT/proposed.txt" "$OUT/fit.txt" > "$OUT/fit.diff" || :
cp "$OUT/proposed.txt" native/test/passes.txt
node native/test/passes.mjs build/native/counted/raster.mjs --files "$KEEP" --rounds 5000 > "$OUT/checked.log" 2>&1 || { head -20 "$OUT/checked.log"; result=1; }
head -3 "$OUT/checked.log"
grep -E "^(webp|gif-planes|lossless|resize):" "$OUT/codecs.log" | tail -5 || :

;;
2)
mkdir -p coverage/trails
cat > coverage/trails/empty-cuts.mjs <<'CUTS'
import {writeFileSync} from "node:fs";
import {chance,pngFile,gifFile,many,webpFrames} from "../../native/test/readers/sources.mjs";
import {bySharp} from "../../native/test/readers/programs.mjs";
import { convert } from "../../dist/lite-node.mjs";
const names=["current"], engines=[convert];
const w=64,h=64,rows=[],{one,some}=chance(3219);
const colors=[[0,0,255],[255,255,0],[255,0,0],[0,255,255],[128,128,128],[255,255,255],[0,0,0]];
for(let trial=0;trial<156;trial++) {
    const rot=trial%4;
    const a=trial<16?0:some(4),b=a^1,c=trial<16?1:one([a,b,4,5,6]),d=trial<16?1:one([a,b,4]);
    const hole=trial<16?4+2*(trial>>2):one([1,2,3,4,6,8,10]), first=trial<16?28:one([24,26,28,29,31]);
    const frames=many(3,k=>{
        const pixels=Buffer.alloc(4*w*h);
        for(let py=0;py<h;py++)for(let px=0;px<w;px++) {
            const x=rot===0?px:rot===1?63-px:rot===2?py:63-py, y=rot<2?py:px;
            if(x>=18&&x<22&&y>=first&&y<first+hole||x===22&&y===29)continue;
            const patch=k===1&&x>=24&&x<32&&y>=24&&y<40;
            const color=patch?[238,16,34]:colors[x<18?a:x<22?c:y<first?b:d];
            pixels.set([...color,255],4*(py*w+px));
        }
        return {w,h,x:0,y:0,pixels,delay:1,unit:10,gone:0,blend:0};
    });
    for(const kind of ["gif","png"]){
        const input=(kind==="gif"?gifFile:pngFile)({w,h,frames,shared:true,plays:1});
        const files=await Promise.all(engines.map(async fn=>(await fn(input,{quality:89})).data));
        const out=await bySharp(files);
        const results=out.map(({screens},j)=>{
            let peak=0,at;
            const [before,,after]=screens;
            for(let i=0;i<before.length;i++)if((i%4===3||before[i|3])&&Math.abs(after[i]-before[i])>peak){
                peak=Math.abs(after[i]-before[i]);at=[i/4%w|0,i/4/w|0,i%4,before[i],after[i]];
            }
            return {peak,at,rect:webpFrames(Buffer.from(files[j]),w,h)[2].place,size:files[j].length};
        });
        rows.push({trial,kind,rot,a,b,c,d,hole,first,results});
    }
}
for(const [j,name] of names.entries())for(const kind of ["gif","png"]) {
    const list=rows.filter(r=>r.kind===kind).sort((a,b)=>b.results[j].peak-a.results[j].peak);
    console.log(name,kind,list.length,list.filter(r=>r.results[j].peak>20).length,JSON.stringify(list[0]));
}
writeFileSync(process.env.OUT+"/empty-cuts-"+names.join("-")+".json",JSON.stringify(rows));
CUTS
node coverage/trails/empty-cuts.mjs

    bash native/test/references.sh
    bash native/test/run.sh webp
    bash native/test/run.sh unseen
    bash native/test/readers/run.sh results judge webp trails
    node native/test/readers/results.mjs 5000
    SANITIZE=1 OUT_DIR="$BUILD_DIR/sanitized" bash native/compact.sh
    node native/test/memory.mjs "$BUILD_DIR/sanitized/raster.mjs" 300
    node --test --test-concurrency=1 --test-reporter=tap test/animations.test.mjs test/hidden-colors.test.mjs test/leftovers.test.mjs test/memory.test.mjs
;;
3)
    bash native/test/references.sh
    bash native/test/run.sh webp
    bash native/test/run.sh gif-planes
    bash native/test/prove.sh planes_put planes_columns planes_copied
    bash native/test/readers/run.sh results judge webp trails
    node native/test/readers/results.mjs 5000
;;
4)
mkdir -p coverage/trails
cat > coverage/trails/empty-cuts.mjs <<'CUTS'
import {writeFileSync} from "node:fs";
import {chance,pngFile,gifFile,many,webpFrames} from "../../native/test/readers/sources.mjs";
import {bySharp} from "../../native/test/readers/programs.mjs";
import { convert } from "../../dist/lite-node.mjs";
const names=["current"], engines=[convert];
const w=64,h=64,rows=[],{one,some}=chance(3219);
const colors=[[0,0,255],[255,255,0],[255,0,0],[0,255,255],[128,128,128],[255,255,255],[0,0,0]];
for(let trial=0;trial<156;trial++) {
    const rot=trial%4;
    const a=trial<16?0:some(4),b=a^1,c=trial<16?1:one([a,b,4,5,6]),d=trial<16?1:one([a,b,4]);
    const hole=trial<16?4+2*(trial>>2):one([1,2,3,4,6,8,10]), first=trial<16?28:one([24,26,28,29,31]);
    const frames=many(3,k=>{
        const pixels=Buffer.alloc(4*w*h);
        for(let py=0;py<h;py++)for(let px=0;px<w;px++) {
            const x=rot===0?px:rot===1?63-px:rot===2?py:63-py, y=rot<2?py:px;
            if(x>=18&&x<22&&y>=first&&y<first+hole||x===22&&y===29)continue;
            const patch=k===1&&x>=24&&x<32&&y>=24&&y<40;
            const color=patch?[238,16,34]:colors[x<18?a:x<22?c:y<first?b:d];
            pixels.set([...color,255],4*(py*w+px));
        }
        return {w,h,x:0,y:0,pixels,delay:1,unit:10,gone:0,blend:0};
    });
    for(const kind of ["gif","png"]){
        const input=(kind==="gif"?gifFile:pngFile)({w,h,frames,shared:true,plays:1});
        const files=await Promise.all(engines.map(async fn=>(await fn(input,{quality:89})).data));
        const out=await bySharp(files);
        const results=out.map(({screens},j)=>{
            let peak=0,at;
            const [before,,after]=screens;
            for(let i=0;i<before.length;i++)if((i%4===3||before[i|3])&&Math.abs(after[i]-before[i])>peak){
                peak=Math.abs(after[i]-before[i]);at=[i/4%w|0,i/4/w|0,i%4,before[i],after[i]];
            }
            return {peak,at,rect:webpFrames(Buffer.from(files[j]),w,h)[2].place,size:files[j].length};
        });
        rows.push({trial,kind,rot,a,b,c,d,hole,first,results});
    }
}
for(const [j,name] of names.entries())for(const kind of ["gif","png"]) {
    const list=rows.filter(r=>r.kind===kind).sort((a,b)=>b.results[j].peak-a.results[j].peak);
    console.log(name,kind,list.length,list.filter(r=>r.results[j].peak>20).length,JSON.stringify(list[0]));
}
writeFileSync(process.env.OUT+"/empty-cuts-"+names.join("-")+".json",JSON.stringify(rows));
CUTS
node coverage/trails/empty-cuts.mjs

    COUNT=1 OUT_DIR="$BUILD_DIR/counted" bash native/compact.sh
    node native/test/passes.mjs build/native/counted/raster.mjs --rounds 5000 || result=1
    node native/test/readers/trails.mjs
    node native/test/vectors.mjs
    node native/proofs/memory/prove.mjs --missing
;;
esac
exit "$result"
) 2>&1 | tee "$OUT/log.txt"
code=${PIPESTATUS[0]}; echo "$code" > "$OUT/exit"; exit "$code"
