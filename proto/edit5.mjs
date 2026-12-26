import { readFileSync, writeFileSync } from 'node:fs'
let text = readFileSync('native/png-writer.c', 'utf8')
const from = '	measure_rows(w);\n	w->way = IN_GROUPS;\n	Chunk c;\n'
if (text.split(from).length !== 2) throw new Error(from)
text = text.replace(from, () => '	measure_rows(w);\n	/* write_data() tries both ways for small ones. */\n	const int small = r.w * r.h <= SMALL;\n	if (!small)\n		choose_way(w);\n	Chunk c;\n')
text = text.replace('return write_data(w, c, r.w * r.h <= SMALL) &&', () => 'return write_data(w, c, small) &&')
writeFileSync('native/png-writer.c', text)
