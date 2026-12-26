import { readFileSync, writeFileSync } from "node:fs";
const change = (path, list) => { let t = readFileSync(path, "utf8"); for (const [a, b] of list) { if (t.split(a).length !== 2) throw new Error(`${path}: not once: ${a.slice(0, 90)}`); t = t.replace(a, () => b); } writeFileSync(path, t); };
change("native/deflate.c", [
    ["/* Proof: any-loads z3 */\nint\ndeflate_small(", `/* Add a match, or this literal if there is none. */
INLINE void
add_step(Block *b, Step s, uint8_t literal)
PROMISE(
	needs(object(b, sizeof(Block)) && COUNTED_BLOCK(b) && b->count < SEQUENCES && b->literal_count < LITERAL_ROOM)
	writes(b->count, b->run, b->literal_count, whole(b->literals), whole(b->list))
	gives(b->count >= before(b->count) && b->count <= SEQUENCES + 130 && b->run <= b->literal_count)
	gives(b->literal_count >= before(b->literal_count) && b->literal_count <= before(b->literal_count) + 1)
	gives(SEQUENCES_RIGHT(b->list, b->count) && USES_KNOWN(b, b->listed))
)
{
	if (!s.distance) {
		b->literals[b->literal_count++] = literal;
		b->run++;
		return;
	}
	/* find_path() has no larger distances, but it doesn't promise that. */
	b->count = add_match(b->list, b->count, b->run, s.length + SHORTEST, (s.distance - 1) % HISTORY + 1);
	b->run = 0;
}

/* Proof: any-loads */
int
deflate_small(`],
    [`		if (s.distance) {
			/* find_path() has no larger distances, but it doesn't promise that. */
			b->count = add_match(b->list, b->count, b->run, s.length + SHORTEST, (s.distance - 1) % HISTORY + 1);
			b->run = 0;
		}
		else {
			b->literals[b->literal_count++] = any_at(&data[i]);
			b->run++;
		}
`, `		add_step(b, s, any_at(&data[i]));
`]]);
change("native/deflate-parts.c", [["\nint\nwrite_parts(", "\n/* Proof: separate */\nint\nwrite_parts("]]);
change("native/proofs/memory/check-writers.mjs", [[`["deflate_small", "deflate.c", "(s.distance`, `["add_step", "deflate.c", "(s.distance`]]);
