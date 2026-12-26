import { readFileSync, writeFileSync } from "node:fs";
let f, t; const open = n => { f = n; t = readFileSync(f, "utf8"); }, r = (a, b) => { if (t.split(a).length !== 2) throw new Error(t.split(a).length - 1 + " times " + a); t = t.replace(a, () => b); };
open("native/proofs/memory/lane-tables.h");
r("#define MOST_HOLDS(most, step, shown, wide) (PASSED_BY(step, wide) <= (most).passed && (!(wide) || (most).reach >= SHOWN || !((shown) << 8 * ((most).reach < SHOWN ? (most).reach : 0))))",
"#define MOST_ABOVE(most, step, shown, wide) (PASSED_BY(step, wide) <= (most).passed && (!(wide) || (most).reach >= SHOWN || !((shown) << 8 * ((most).reach < SHOWN ? (most).reach : 0))))\n#define MOST_HOLDS(most, step, shown, wide) ((most).passed <= MOST_PASSED && (most).reach <= SHOWN && MOST_ABOVE(most, step, shown, wide))");
writeFileSync(f, t);
open("native/jpeg-steps.h");
r("#define CODE_MOST(step, shown) MOST_HOLDS(returned, step, shown, wide)", "#define CODE_MOST(step, shown) MOST_ABOVE(returned, step, shown, wide)");
r("	gives(!STEPS_KNOWN(c, tails, most, left, wide) || left == WINDOW || ALL_MOST(most[left].passed, most[left].reach))", "	gives(!STEPS_KNOWN(c, tails, most, left, wide) || left == WINDOW || MOST_HOLDS(most[left], any_step[left], any_shown[left], wide))");
r("	gives(!IS_WINDOW(any_window) || (any_window >> (WINDOW - bits) == code ? ENTRY_IS(out, PLACE_OF_REST(any_window, WINDOW), REST_SAYS(symbol, bits, wide), REST_SHOWN(symbol), wide) :\n		ENTRY_IS(out, PLACE_OF_REST(any_window, WINDOW), before(STEP_IN(out, PLACE_OF_REST(any_window, WINDOW), wide)), before(SHOWN_IN(out, (wide) ? PLACE_OF_REST(any_window, WINDOW) : 0)), wide)))",
"	gives(!IS_WINDOW(any_window) || any_window >> (WINDOW - bits) != code || ENTRY_IS(out, PLACE_OF_REST(any_window, WINDOW), REST_SAYS(symbol, bits, wide), REST_SHOWN(symbol), wide))\n	gives(!IS_WINDOW(any_window) || any_window >> (WINDOW - bits) == code || (SAME_WORD(0) && SAME_WORD(1) && SAME_WORD(2) && SAME_WORD(3)))");
r("/* The rest of a long code: its last bits, and what they mean.", "/* In promises: a word of the entry for any_window is the same as before. A narrow one has only one. */\n#define SAME_WORD(i) (out[ENTRIES(PLACE_OF_REST(any_window, WINDOW)) + (i) * wide] == before(out[ENTRIES(PLACE_OF_REST(any_window, WINDOW)) + (i) * wide]))\n\n/* The rest of a long code: its last bits, and what they mean.");
writeFileSync(f, t);
open("native/proofs/Spec/JpegBehind.lean");
r("    rw [ite_eq_right (by simp [running]), ite_eq_right (by simp [running]), n_eq, v_eq]\n    rw [show s.bit + d + length", "    simp only [running, ne_eq, not_true_eq_false, ite_false, n_eq, v_eq]\n    rw [show s.bit + d + length");
r("    rw [ite_eq_right (by omega : ¬n = 17), ite_eq_right (by omega : ¬n = 17)]\n", "    have no17 : ¬n = 17 := by omega\n    simp only [no17, ite_false]\n");
r("      · simp only [ite_eq_left bad]; intro right; exact absurd rfl right\n", "      · simp only [ite_eq_left bad]; intro right; exact absurd rfl (right ·.elim)\n");
writeFileSync(f, t);
