import fs from "node:fs";
const edit = (f, ...pairs) => { let s = fs.readFileSync(f, "utf8"); for (const [a, b] of pairs) { const n = s.split(a).length - 1; if (n !== 1) throw new Error(f + ": " + n + " times: " + a.slice(0, 90)); s = s.replace(a, () => b); } fs.writeFileSync(f, s); };
edit("native/jpeg-steps.h", ["AHEAD = 56,", "AHEAD = 55,"]);
edit("native/jpeg-coefficients.h", ["FEW_BITS = 12, FEW_DC_BITS = 10,", "FEW_BITS = 12, FEW_DC_BITS = 9,"]);
edit("native/jpeg-lanes.h",
["those of a first coefficient, multiplied by the size of an entry. */\nenum { AT_SEEN = 48, ENTRY_SHIFT = 2 };", "those of a first coefficient. */\nenum { AT_SEEN = 48 };"],
["seen_in(lane_word(place_of(x))) << (AT_SEEN + ENTRY_SHIFT);", "seen_in(lane_word(place_of(x))) << AT_SEEN;"],
["changes[list[i + (k)] >> (AT_SEEN + ENTRY_SHIFT) & (TABLE - 1)]", "changes[list[i + (k)] >> AT_SEEN & (TABLE - 1)]"],
["/* the word of a lane, with its next bit at AHEAD */\n#define LANE_WORD GET", "/* the word of a lane, with its next bit at AHEAD */\n#define WIDE_WORD GET"],
["/* Where the entry for the next lookup is in its table. V8 needs one more\n * instruction if a number has 32 bits before the others are gone. */\n#define LANE_SEEN GET", `/* Where the entry for the next lookup is in its table. V8 needs one more
 * instruction if a number has 32 bits before the others are gone. */
#define WIDE_SEEN GET`],
["/* the tables for the first lookup of a round and for the others */", `/* The same with narrow tables. Each lookup waits for the one before, so what counts is how
 * many instructions are in a row. The next bit is the highest one of the word here. So its
 * next bits need no mask, and only a multiplication by the size of an entry. The bits of
 * the byte in front of them come to the end of the word. The last of these would be left when
 * a block ends, so that one is removed. */
#define NARROW_WORD GET "%[x]\\ni64.const %[address]\\ni64.shr_u\\ni32.wrap_i64\\ni64.load %[data]:p2align=0\\n" \\
	GET "%[x]\\ni64.const %[place]\\ni64.shr_u\\ni64.const -8\\ni64.or\\ni64.rotr\\ni64.const -2\\ni64.and\\n" SET "%[w]\\n"
#define NARROW_SEEN GET "%[w]\\ni64.const %[down]\\ni64.shr_u\\ni32.wrap_i64\\n"
/* the tables for the first lookup of a round and for the others */`],
["#define NARROW_LOOK(table) table \"i32.add\\n", "#define NARROW_LOOK(table) \"i32.const 2\\ni32.shl\\n\" table \"i32.add\\n"],
["#define NARROW_BEGINS(list) LANE_WORD LANE_SEEN SET", "#define NARROW_BEGINS(list) NARROW_WORD NARROW_SEEN SET"],
["#define WIDE_LOOK(table) LANE_SEEN table", "#define WIDE_LOOK(table) WIDE_SEEN table"],
["#define NARROW_CONSTANTS [place] \"i\"(AT_PLACE), [down] \"i\"(AHEAD + 1 - WINDOW - 2), [window] \"i\"(((1 << WINDOW) - 1) << 2), \\", "FITS(1 + 8 + 2 * MOST_SHIFT + WINDOW, 65);\n#define NARROW_CONSTANTS [place] \"i\"(AT_PLACE), [address] \"i\"(AT_PLACE + 3), [down] \"i\"(64 - WINDOW), \\"],
["__asm__ volatile(LANE_SEEN NARROW_LOOK(LANE_THEN) NARROW_DROP", "__asm__ volatile(NARROW_SEEN NARROW_LOOK(LANE_THEN) NARROW_DROP"],
["__asm__ volatile(LANE_SEEN NARROW_LOOK(LANE_THEN)\n", "__asm__ volatile(NARROW_SEEN NARROW_LOOK(LANE_THEN)\n"],
["__asm__ volatile(LANE_WORD : [w]", "__asm__ volatile(WIDE_WORD : [w]"]);
