import { readFileSync, writeFileSync } from "node:fs";
const [file, name] = process.argv.slice(2); let t = readFileSync(file, "utf8");
const change = (a, b) => { if (t.split(a).length !== 2) throw new Error("not once: " + a); t = t.replace(a, () => b); };
if (/^(two|plain)/.test(name)) {
change("w->way = rate < 1024 ? NO_FILTER : IN_GROUPS;", "w->way = rate < 1024 ? NO_FILTER : EACH_ROW;");
change("rate < 1100 ? try_bands(w) : IN_GROUPS;", "rate < 1100 ? try_bands(w) : EACH_ROW;");
change("some += size_of_band(w, first, BAND, IN_GROUPS);", "some += size_of_band(w, first, BAND, EACH_ROW);");
change("return none < some ? NO_FILTER : IN_GROUPS;", "return none < some ? NO_FILTER : EACH_ROW;");
}
if (name.includes("long")) {
    // One more table: the last place of the same 32 bytes
    const own = t; for (const [f, list] of [["deflate.h", [["	uint16_t hashes[1 << SERIES_BITS][WAYS]", "	uint16_t longer[1 << 12];\n	uint16_t hashes[1 << SERIES_BITS][WAYS]"]]], ["deflate.c", [
        ["	remember_place(t, &s, at);\n	return best;", `	if (d->patient) {
		const uint64_t mix = 0x9e3779b97f4a7c15;
		uint16_t *const slot = t->longer + ((((load64(p) * mix ^ load64(p + 8)) * mix ^ load64(p + 16)) * mix ^ load64(p + 24)) * mix >> 52);
		const size_t distance = (at - *slot) & 0xffff, reach = at - d->oldest < HISTORY ? at - d->oldest : HISTORY;
		*slot = at;
		if (best.length < LONG_ENOUGH && distance - 1 < reach)
			best = better_match(best, w, at, here, distance, most, gains, distances);
	}
	remember_place(t, &s, at);
	return best;`], ["enum { FURTHER = 4, LONG_ENOUGH = 64 };", "enum { FURTHER = 4 };"], ["enum { ALONG = 1 << 20 };", "enum { ALONG = 1 << 20, LONG_ENOUGH = 64 };"]]]]) {
        const path = file.replace("png-writer.c", f); t = readFileSync(path, "utf8"); for (const [a, b] of list) change(a, b); writeFileSync(path, t);
    }
    t = own;
}
if (name.startsWith("plain")) change("if (w->patient && (w->way != IN_GROUPS || w->kind == PALETTE))", "if (w->patient && (w->way == NO_FILTER || w->kind == PALETTE || w->from.w * w->from.h <= 16384))");
if (name.endsWith("128")) change("TALL = 256,", "TALL = 128,");
writeFileSync(file, t);
