import { readFileSync, writeFileSync } from 'node:fs'
let text = readFileSync('native/png-writer.c', 'utf8')
for (const [from, to] of [
['	int filter;\n	uint8_t *indices;', '	int filter;\n	int patient;                   /* Take some time for a small picture. */\n	uint8_t *indices;'],
['.out = out, .most = SIZE_MAX };', '.out = out, .most = SIZE_MAX, .patient = 1 };'],
]) {
	if (text.split(from).length !== 2) throw new Error(from)
	text = text.replace(from, () => to)
}
writeFileSync('native/png-writer.c', text)
