import { readFileSync, writeFileSync } from 'node:fs'
let text = readFileSync('native/test/vectors.mjs', 'utf8')
for (const [from, to] of [
	["    'deflate-blocks.c': 'write_pairs',\n", "    'deflate-blocks.c': 'write_pairs',\n    'deflate-parts.c': 'log_products sum_of_lanes bits_for',\n    'deflate-paths.c': 'same_16 same_length options_at choose_steps',\n"],
	["'search choose_matches'", "'look_at search choose_matches'"],
]) {
	if (text.split(from).length !== 2) throw new Error(from)
	text = text.replace(from, () => to)
}
writeFileSync('native/test/vectors.mjs', text)
