set -uo pipefail
export OUT=$PWD/out; mkdir -p "$OUT"
(
set -eu
export BUILD_DIR="$PWD/build/native" OUT_DIR="$PWD/build/wasm" ANY_CPUS=1 JOBS=2 LEAN_NUM_THREADS=2
checked() {
  local log="$OUT/$1.log"
  shift
  "$@" > "$log" 2>&1 || { tail -14 "$log" | cut -c1-300; exit 1; }
  tail -3 "$log" | cut -c1-300
}
case "$PART" in
  1)
    checked counted env COUNT=1 OUT_DIR="$BUILD_DIR/counted" bash native/compact.sh & count_id=$!
    checked build bash native/compact.sh
    cp build/wasm/raster.{wasm,mjs} dist/wasm/
    wait "$count_id"
    checked screen node native/test/passes.mjs "$BUILD_DIR/counted/raster.mjs" "four colors" "64 colors" "predictions from four" "Sub in short" "png: Up" "Paeth in pairs" "Average and Paeth" "Average on gray"
    checked worst node native/test/readers/worst.mjs "four colors" "64 colors" "predictions from four" "Sub in short" "png: Up" "Paeth in pairs" "Average and Paeth" "Average on gray"
    mkdir -p build/cases
    export KEEP="$PWD/build/cases"
    checked tiff bash native/test/run.sh tiff & a=$!
    checked jpeg bash native/test/run.sh jpeg & b=$!
    checked formats npm run test:formats
    checked results node native/test/readers/results.mjs 5000
    wait "$a"; wait "$b"
    ls build/cases | wc -l
    checked full node native/test/passes.mjs "$BUILD_DIR/counted/raster.mjs" --files build/cases --rounds 3000
    grep "^passes:" "$OUT"/{screen,full}.log
    checked fit node native/test/passes.mjs "$BUILD_DIR/counted/raster.mjs" --files build/cases --rounds 3000 --write
    git diff -- native/test/passes.txt > "$OUT/fit.patch"
    git diff --stat -- native/test/passes.txt
    grep -E ' (gamma_levels|chained_row|lanczos_pairs|reduce_line|row_kind|undo_two_rows|direct_row|put_matches|predict |pixels:|few_colors 2|many_colors 2)' native/test/passes.txt | tee "$OUT/screens-bounds.txt"
    ;;
  2)
    checked missing node native/proofs/memory/prove.mjs --missing
    checked memory node native/proofs/memory/prove.mjs --file svg/paint.c --file svg/ink.c --file svg/draw.c --file png-reader.c --file resize.c & proof=$!
    checked numerical bash native/proofs/check.sh
    checked codecs bash scripts/one-cpu.sh bash scripts/test-native.sh codecs
    wait "$proof"
    grep -E 'proven (add_end|add_shade|color_at|linear_row|radial_row|open_shades|make_shades|object_clip|fills_layer)' "$OUT/memory.log"
    checked slicing node --test native/proofs/memory/slice.test.mjs
    checked regenerate node native/test/vectors.mjs --write
    git diff --exit-code -- docs/simd.md
    ;;
  3)
    cat >build/change.patch <<'STOP_SOURCES'
diff --git a/native/svg/ink.c b/native/svg/ink.c
index a4717796..0b2055d1 100644
--- a/native/svg/ink.c
+++ b/native/svg/ink.c
@@ -234,7 +234,7 @@ PROMISE(
 	gives(returned ? object(ink->shades, sizeof(Shade) * ink->count) : ink->shades == NULL)
 )
 {
-	ink->shades = malloc(sizeof(Shade) * MOST_SHADES * (size_t) (count + 1));
+	ink->shades = malloc(sizeof(Shade) * SHADE_SPACE(count, linear));
 	if (!ink->shades) {
 		fail(s, 413);
 		return 0;
diff --git a/native/svg/paint.c b/native/svg/paint.c
index 18d7fc22..b9e63631 100644
--- a/native/svg/paint.c
+++ b/native/svg/paint.c
@@ -219,10 +219,24 @@ srgb_part(double v)
 	return v <= 0.0031308 ? v * 12.92 : 1.055 * pow(v, 1 / 2.4) - 0.055;
 }
 
+/* On a quarter of the gradient or more, a slope is at most 4 * 255.
+ * Shorter parts can lose color levels when two large terms cancel,
+ * or even overflow a float. Use positions from 0 to 1 within them. */
+#define SHORT_SHADE(span) ((span) > 0 && (span) < 0.25)
+
 static void
 add_shade(Shade *s, double from, double to, const double a[4], const double b[4])
+PROMISE(
+	needs(object(s, sizeof(Shade)) && object(a, 4 * sizeof(double)))
+	needs(points(b, a) || object(b, 4 * sizeof(double)))
+	writes(*s)
+)
 {
-	s->start = (float) from;
+	s->start = from;
+	if (SHORT_SHADE(to - from)) {
+		from = 0;
+		to = 1;
+	}
 	for (int i = 0; i < 4; i++)
 	COUNTS(i, 4, *s)
 	{
@@ -242,7 +256,7 @@ parts_of_stop(double parts[4], const Stop *s, double opacity)
 	parts[3] *= s->opacity * opacity;
 }
 
-enum { PIECES = MOST_SHADES - 1 };
+enum { PIECES = SHADE_STEPS(1) };
 
 /* A line in linear RGB is a curve in sRGB. It becomes many short lines. */
 static void
@@ -274,9 +288,9 @@ PROMISE(
 static int
 add_shades(Shade *shades, const Stop *stops, int linear, double opacity)
 PROMISE(
-	needs(object(shades, sizeof(Shade) * PIECES) && object(stops, sizeof(Stop) * 2))
-	writes(bytes(shades, sizeof(Shade) * PIECES))
-	gives(returned >= 0 && returned <= PIECES)
+	needs(object(shades, sizeof(Shade) * SHADE_STEPS(linear)) && object(stops, sizeof(Stop) * 2))
+	writes(linear: bytes(shades, sizeof(Shade) * PIECES); !linear: *shades)
+	gives(returned >= 0 && returned <= SHADE_STEPS(linear))
 )
 {
 	const double from = stops[0].offset, to = stops[1].offset;
@@ -297,11 +311,12 @@ PROMISE(
  * one. */
 static void
 add_end(Shade *shade, double start, const Stop *s, double opacity)
+PROMISE(needs(object(shade, sizeof(Shade)) && object(s, sizeof(Stop))) writes(*shade))
 {
 	double parts[4];
 	parts_of_stop(parts, s, opacity);
 	add_shade(shade, 0, 0, parts, parts);
-	shade->start = (float) start;
+	shade->start = start;
 }
 
 int
@@ -312,7 +327,7 @@ make_shades(Shade *shades, const Stop *stops, int count, int linear, double opac
 	for (int i = 1; i < count; i++)
 	LOOP(
 		writes(i, used, whole(shades))
-		keeps(i >= 1 && i <= count && used >= 1 && used <= PIECES * (i - 1) + 1)
+		keeps(i >= 1 && i <= count && used >= 1 && used <= SHADE_STEPS(linear) * (i - 1) + 1)
 		lessens(count - i)
 	)
 		used += add_shades(&shades[used], &stops[i - 1], linear, opacity);
@@ -368,6 +383,7 @@ to_pixel(v128_t color)
 
 static inline v128_t
 color_at(const Shade *s, float at)
+PROMISE(needs(object(s, sizeof(Shade))) writes())
 {
 	return wasm_f32x4_add(wasm_v128_load(s->base), wasm_f32x4_mul(wasm_v128_load(s->slope), wasm_f32x4_splat(at)));
 }
@@ -402,11 +418,12 @@ PROMISE(
 	)
 	{
 		int back;
-		const double at = spread_at(t + step * x, ink->spread, &back), change = back ? -step : step;
+		double at = spread_at(t + step * x, ink->spread, &back), change = back ? -step : step;
 		i = shade_at(ink, at, i);
 		const Shade *s = &ink->shades[i];
 		/* The pixels up to the end of this part, or of this repetition */
 		double low = s->start, high = i + 1 < ink->count ? ink->shades[i + 1].start : HUGE_VAL;
+		const double span = high - low;
 		if (ink->spread != SPREAD_PAD) {
 			low = fmax(low, 0);
 			high = fmin(high, 1);
@@ -418,6 +435,11 @@ PROMISE(
 		else if (change < 0)
 			run = limited(floor((at - low) / -change) + 1, rest);
 		run = run > 0 ? run : 1;
+		if (SHORT_SHADE(span)) {
+			at = (at - s->start) / span;
+			/* A single pixel needs no step, which could be too large. */
+			change = run > 1 ? change / span : 0;
+		}
 		const v128_t base = color_at(s, (float) at), more = wasm_f32x4_mul(wasm_v128_load(s->slope), wasm_f32x4_splat((float) change));
 		if (!wasm_v128_any_true(wasm_f32x4_ne(more, wasm_f32x4_const_splat(0)))) {
 			const uint32_t pixel = to_pixel(base);
@@ -468,9 +490,13 @@ PROMISE(
 			continue;
 		}
 		int back;
-		const double at = spread_at(t, ink->spread, &back);
+		double at = spread_at(t, ink->spread, &back);
 		i = shade_at(ink, at, i);
-		row[x] = to_pixel(color_at(&ink->shades[i], (float) at));
+		const Shade *s = &ink->shades[i];
+		const double span = i + 1 < ink->count ? s[1].start - s->start : HUGE_VAL;
+		if (SHORT_SHADE(span))
+			at = (at - s->start) / span;
+		row[x] = to_pixel(color_at(s, (float) at));
 	}
 }
 
diff --git a/native/svg/paint.h b/native/svg/paint.h
index 8bfe05f6..863ae05d 100644
--- a/native/svg/paint.h
+++ b/native/svg/paint.h
@@ -153,10 +153,12 @@ enum {
 };
 
 /* A part of a gradient from `start` to the start of the next one. Its color at
- * t is base + slope * t, not multiplied with alpha. */
+ * t is base + slope * t, with straight alpha. Short parts use t from 0
+ * to 1 within that part. Keep the full precision of the stops so two
+ * close ones stay distinct. */
 typedef struct {
-	float start;
-	float base[4], slope[4];    /* from 0 to 255 */
+	double start;
+	float base[4], slope[4];    /* in color levels */
 } Shade;
 
 typedef struct {
@@ -273,8 +275,10 @@ void make_multiplied(uint32_t *pixels, size_t count)
 PROMISE(needs(count <= MOST_AREA && PIXELS(pixels, count)) writes(bytes(pixels, sizeof(uint32_t) * count)));
 
 /* Prepare the shades of a gradient. Offsets don't get smaller from stop to
- * stop. Returns how many there are. `shades` needs place for MOST_SHADES per
- * stop. */
+ * stop. Linear RGB needs several lines for the curve between two stops.
+ * There is also a constant part on either side. */
+#define SHADE_STEPS(linear) ((linear) ? MOST_SHADES - 1 : 1)
+#define SHADE_SPACE(count, linear) (((count) - 1) * SHADE_STEPS(linear) + 2)
 typedef struct {
 	double offset;
 	uint32_t color;             /* with straight alpha */
@@ -283,7 +287,7 @@ typedef struct {
 int make_shades(Shade *shades, const Stop *stops, int count, int linear, double opacity)
 PROMISE(
 	needs(count >= 1 && count <= MOST_STOPS && object(stops, sizeof(Stop) * count))
-	needs(object(shades, sizeof(Shade) * MOST_SHADES * count))
+	needs(object(shades, sizeof(Shade) * SHADE_SPACE(count, linear)))
 	writes(whole(shades))
-	gives(returned >= 1 && returned <= MOST_SHADES * count)
+	gives(returned >= 1 && returned <= SHADE_SPACE(count, linear))
 );
STOP_SOURCES
    git apply --reverse build/change.patch
    for name in svg effects; do
        if bash native/test/run.sh "$name" 1 > "$OUT/before-$name.log" 2>&1; then
            echo "The old version passed $name unexpectedly."
            exit 1
        fi
        tail -10 "$OUT/before-$name.log" | cut -c1-240
    done
    git apply build/change.patch
    checked build bash native/compact.sh
    cp build/wasm/raster.{wasm,mjs} dist/wasm/
    checked api node --test --test-concurrency=2 test/*.test.mjs & tests=$!
    checked sanitized env SANITIZE=1 OUT_DIR="$BUILD_DIR/sanitized" bash native/compact.sh
    checked module node native/test/module.mjs "$BUILD_DIR/sanitized/raster.mjs" & m=$!
    checked memory node native/test/memory.mjs "$BUILD_DIR/sanitized/raster.mjs" 500
    wait "$m"; wait "$tests"
    checked counted env COUNT=1 OUT_DIR="$BUILD_DIR/counted" bash native/compact.sh
    checked extra node native/test/passes.mjs "$BUILD_DIR/counted/raster.mjs" --rounds 4800 --seed 973 png webp & a=$!
    checked other node native/test/passes.mjs "$BUILD_DIR/counted/raster.mjs" --rounds 1800 --seed 47
    wait "$a"
    grep '^passes:' "$OUT"/{extra,other}.log
    checked extended bash native/test/run.sh effects 7500 101
    checked svg bash native/test/run.sh svg 2400
    checked first bash native/test/run.sh effects 1
    checked typical bash native/test/run.sh effects 1500
    checked simd bash native/test/simd.sh
    checked weights bash native/test/run.sh weights 10000
    checked resize bash native/test/run.sh resize 3500
    checked png bash native/test/run.sh png 3000
    checked webp bash native/test/run.sh webp 700
    checked shrink bash native/test/run.sh shrink 1200
    ;;
  4)
    checked vectors node native/test/vectors.mjs
    checked formal bash native/test/prove.sh
    grep -E 'ways through|each way|wrong functions|png_rows:|resize_(columns|reuse|same|kind|finish):|runs of these' "$OUT/formal.log" | tail -16
    ;;
esac
) 2>&1 | tee "$OUT/log.txt"
code=${PIPESTATUS[0]}; echo "$code" > "$OUT/exit"; exit "$code"
