import { readFileSync, writeFileSync } from 'node:fs'
const change = (file, pairs) => {
	let text = readFileSync(file, 'utf8')
	for (const [from, to] of pairs) {
		if (text.split(from).length !== 2) throw new Error(`${file}: ${text.split(from).length - 1} times: ${from.slice(0, 80)}`)
		text = text.replace(from, () => to)
	}
	writeFileSync(file, text)
}
change('native/deflate.h', [
	['#define WRITER(d) (BLOCK(&(d)->block) && ', '#define WRITER(d) (BLOCK(&(d)->block) && FROM_START(d) && '],
	['#define NEW_RESULTS(d) ', '/* Only write_parts() begins to write somewhere else. */\n#define FROM_START(d) ((d)->block.first == 0 && (d)->block.first_literal == 0)\n#define NEW_RESULTS(d) '],
	['	(d)->before, (d)->repeated, (d)->block_at, NEW_FILE', '	(d)->block.first, (d)->block.first_literal, (d)->before, (d)->repeated, (d)->block_at, NEW_FILE'],
	['(d)->block.listed <= (d)->block.count && FLUSHED', '(d)->block.listed <= (d)->block.count && FROM_START(d) && FLUSHED'],
	['gives(READY(d) && FITS(d) && d->at == BEGIN && d->row == row && d->unit == unit)', 'gives(READY(d) && FITS(d) && NOTHING_YET(d) && d->row == row && d->unit == unit)'],
	['	needs(d->at == BEGIN)\n', '	needs(NOTHING_YET(d))\n'],
	['/* Returns NULL if there is no memory. */\nDeflater', '#define NOTHING_YET(d) ((d)->at == BEGIN && (d)->block.literal_count == 0 && (d)->block.count == 0 && (d)->block.run == 0)\n\n/* Returns NULL if there is no memory. */\nDeflater'],
])
change('native/deflate.c', [
	['	writes(d->block.literal_count, d->block.count, d->block.run, d->block.uses, d->block.sampled, d->block.counted, d->block.listed)\n	writes(d->before, d->repeated, d->block_at, NEW_FILE(&d->block.bits))\n',
	 '	writes(d->block.literal_count, d->block.count, d->block.run, d->block.first, d->block.first_literal, whole(d->block.list))\n	writes(d->block.uses, d->block.sampled, d->block.counted, d->block.listed, d->before, d->repeated, d->block_at, NEW_FILE(&d->block.bits))\n'],
])
change('native/deflate-parts.c', [
	['		writes(more, further, end, start, next, bits, whole(b->list), b->first, b->first_literal, b->count, b->literal_count, b->run)\n		writes(b->uses, b->sampled, b->counted, b->listed, NEW_FILE(&b->bits))\n',
	 '		writes(more, further, end, start, next, bits, whole(b->list), b->first, b->first_literal, b->count, b->literal_count, b->run,\n			b->uses, b->sampled, b->counted, b->listed, NEW_FILE(&b->bits))\n'],
])
change('native/deflate-paths.c', [
	['/* Write the options for the place i behind `all` others, and return how many there are. Of two', '/* Write the options for the place i, and return how many there are. Of two'],
	['options_at(Paths *p, const uint8_t *data, size_t i, unsigned most, unsigned unit, size_t row, size_t all, Step *longest)', 'options_at(const Paths *p, const uint8_t *data, size_t i, unsigned most, unsigned unit, size_t row, Step *to, Step *longest)'],
	['	needs(object(p, sizeof(Paths)) && object(data, PATH_DATA) && object(longest, sizeof(Step)))\n	needs(i < PATH_ROOM && most >= 4 && most <= LONGEST && most <= PATH_ROOM - i && unit >= 1 && unit <= 4 && row >= 1 && all <= ALL_OPTIONS)\n	writes(bytes(p->options + all, PATH_OPTIONS * sizeof(Step)), *longest)',
	 '	needs(object(p, sizeof(Paths)) && object(data, PATH_DATA) && object(to, PATH_OPTIONS * sizeof(Step)) && object(longest, sizeof(Step)))\n	needs(i < PATH_ROOM && most >= 4 && most <= LONGEST && most <= PATH_ROOM - i && unit >= 1 && unit <= 4 && row >= 1)\n	writes(bytes(to, PATH_OPTIONS * sizeof(Step)), *longest)'],
	['	Step *const to = p->options + all;\n', ''],
	['(i + 1 - p->three[slot_of_3(x)])', '(i + 1 - any_at(&p->three[slot_of_3(x)]))'],
	['place = p->four[slot_of_4(x)];', 'place = any_at(&p->four[slot_of_4(x)]);'],
	['*longest, bytes(p->options + all, PATH_OPTIONS * sizeof(Step)))', '*longest, bytes(to, PATH_OPTIONS * sizeof(Step)))'],
	['place = p->earlier[(place - 1) & 0xffff];', 'place = any_at(&p->earlier[(place - 1) & 0xffff]);'],
	['options_at(p, data, i, most, unit, row, all, &longest)', 'options_at(p, data, i, most, unit, row, p->options + all, &longest)'],
])
change('native/png-writer.c', [
	['compress_well(Writer *w)\n', 'compress_well(Writer *w, uint32_t crc)\n'],
	['	needs(READY(w->deflater) && FITS(w->deflater) && w->deflater->at == BEGIN && object(w->deflater->block.bits.to, sizeof(Output)))\n', ''],
	['	uint8_t *const to = deflate_small_room(w->deflater);\n	w->filter = NONE;\n', '	deflate_start(w->deflater, line, w->unit, crc, w->out);\n	uint8_t *const to = deflate_small_room(w->deflater);\n'],
	['size <= SMALL_ROOM && w->filter == NONE && (y == 0 || size > 0))', 'size <= SMALL_ROOM && (y == 0 || size > 0))'],
	['			return 0;\n		fill_rows(w, y, 1, to + size);', '			return 0;\n		w->filter = NONE;\n		fill_rows(w, y, 1, to + size);'],
	['	deflate_start(d, line, w->unit, crc, w->out);\n	if (limit)\n		deflate_measure(d, limit);\n	else if (w->patient && (w->way == NO_FILTER || w->kind == PALETTE) && line * height <= SMALL_ROOM)\n		return compress_well(w);\n',
	 '	if (w->patient && !limit && (w->way == NO_FILTER || w->kind == PALETTE) && line * height <= SMALL_ROOM)\n		return compress_well(w, crc);\n	deflate_start(d, line, w->unit, crc, w->out);\n	if (limit)\n		deflate_measure(d, limit);\n'],
	['/* Try both ways with some bands of the picture. */', '/* Try both ways with some bands of the picture. Proof: unwind try_bands.0:5 */'],
	['	for (int i = 0; i < bands; i++)\n	LOOP(\n		writes(i, none, some, *w->out, heap, ALL_OF(w->deflater))\n		keeps(i >= 0 && i <= bands && BUFFERS_STAY(w->deflater))\n		lessens(bands - i)\n	) {\n', '	for (int i = 0; i < bands; i++) {\n'],
])
