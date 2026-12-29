// Mistakes that a person could make and that only matter for rare pictures: [what, file, function, before, after], as in native/proofs/memory/planted/
const any = "vp8l-any.c", few = "vp8l.c", writer = "vp8l-writer.c", webp = "webp.c";
export default [
    ["runs: they go on into the next group of 2^18 alpha values", few, "mark_runs", "\t\tleft[i / 8] &= ~1;\n", ""],
    ["counter: the slots aren't cleared after 2^24 pictures", few, "", "\t\tmemset(v->slots, 0, sizeof(v->slots));\n", ""],
    ["resume: without room, it goes on one row later", any, "write_photo_rows", "\t\tif (status)\n\t\t\tbreak;\n\t\tconst uint32_t *const line", "\t\tif (status) {\n\t\t\tif (status == NO_ROOM)\n\t\t\t\tnow.p = next_row(now.p, s);\n\t\t\tbreak;\n\t\t}\n\t\tconst uint32_t *const line"],
    ["opaque: a photo with calm tiles doesn't begin again", any, "write_photo_as", "if (!status && kept && !predict_and_count(s, v->tokens, n, !opaque, tables, count, step) && opaque)\n\t\tstatus = NOT_OPAQUE;", "if (!status && kept)\n\t\tpredict_and_count(s, v->tokens, n, !opaque, tables, count, step);"],
    ["near: two codes of far rows have each other's place", writer, "", "119, 116, 111, 106, 97,", "119, 116, 106, 111, 97,"],
    ["length: a copy of 4096 pixels in the careful search", any, "add_route", "to = add_copy(to, 1 + (end - last - 1) % LENGTH_MAX,", "to = add_copy(to, (end - last) % LENGTH_MAX,"],
    ["cache: runs in a gradient with a small cache", any, "find_runs", "else if (d->t.shift == 32 - CACHE_BITS && all > 7 * i / 8)", "else if (all > 7 * i / 8)"],
    ["groups: after such runs, tiles still have groups", any, "find_runs", "\t\t\td->place.lost = 1;\n\t\t}\n\t\telse\n", "\t\t}\n\t\telse\n"],
    ["joined: also with a long code for alpha 0", any, "", "t->joined = (opaque & 63) <= MOST_BITS - 45;", "t->joined = 1;"],
    ["alpha filter: without matches, the head names the other one", few, "", "return filter == HORIZONTAL ? add_plane(v, plane, w, n, filter, most, out) : 0;", "return filter == HORIZONTAL ? add_plane(v, plane, w, n, GRADIENT, most, out) : 0;"],
    ["plain: the head says opaque if no bit is missing in all pixels", few, "vp8l_plan_plain", "put(&b, opaque != 255, 4);", "put(&b, !opaque, 4);"],
    ["groups: a gradient gets the alpha of a drawing", any, "", "g->uses[k][ALPHAS + (predicted ? 0 : 255)] = 1;", "g->uses[k][ALPHAS + 255] = 1;"],
    ["hidden: a table also clears pixels with alpha 1", few, "vp8l_new", "v->clear_below = 1u << 24;", "v->clear_below = 1u << 25;"],
    ["profile: it forgets the alpha of a lossless file", webp, "add_rgb_profile", "\t\tflags |= old[24] & ALPHA_FLAG;", "\t\tflags |= 0;"],
    ["padding: the additional byte keeps what was there", webp, "", "\t\tp[8 + payload] = 0;", "\t\t(void) 0;"],
    ["last byte: its unused bits keep what was there", any, "write_photo_file", "\tif (g.used)\n\t\t*last &= (1 << g.used) - 1;\n", "\t(void) last;\n"],
    ["opaque: a drawing forgets its first pixel", any, "predict_edge", "int opaque = ty || p[0] >> 24 == 255;", "int opaque = 1;"],
    ["profiles: Display P3 also counts as sRGB", "profile.c", "profile_is_srgb", "more[to][from] += amounts[to][i] * change;", "more[to][from] += 0 * amounts[to][i] * change;"],
    ["profiles: one of sRGB stays", "complete/codec.c", "save_profile", "if (profile_is_srgb(p, n))\n\t\treturn 0;", "(void) profile_is_srgb;"],
    ["profiles: a table of colors doesn't matter", "profile.c", "profile_is_srgb", "if (k == TAGS || seen", "if (k == TAGS)\n\t\t\tcontinue;\n\t\tif (seen"],
    ["profiles: a gamma of 2.2 also counts as sRGB", "profile.c", "read_curve", "return c->n > 1 && c->n <=", "if (c->n == 1)\n\t\t\treturn *c = (Curve) { .p = { 2.4, 1 / 1.055, 0.055 / 1.055, 1 / 12.92, 0.04045 } }, 1;\n\t\treturn c->n > 1 && c->n <="],
    // Only relations.mjs has pictures and options that show these.
    ["options: below quality 50, lossless: true is like auto", "codec.h", "", "return exactness == LOSSLESS_ALWAYS || (", "return (exactness == LOSSLESS_ALWAYS && quality >= 50) || ("],
    ["choice: the guess for a lossy file is ten times too large", "webp-choice.c", "", "#define LOSSY_SCALE 1.6f", "#define LOSSY_SCALE 16.0f"],
];
