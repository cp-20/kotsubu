import { readFileSync, writeFileSync } from 'node:fs'
const change = (file, pairs) => {
	let text = readFileSync(file, 'utf8')
	for (const [from, to] of pairs) {
		if (text.split(from).length !== 2) throw new Error(`${file}: ${from.slice(0, 80)}`)
		text = text.replace(from, () => to)
	}
	writeFileSync(file, text)
}
change('native/proofs/Rules.lean', [
	['the output, and the Deflater. deflate_small() needs the Paths for a while. -/', 'the output, and the Deflater -/'],
	['⟨1, 4600⟩, ⟨1, 1272000⟩]', '⟨1, 4600⟩]'],
	['/-- png_write() has a palette and a row of indices, too. -/', '/-- png_write() has a palette and a row of indices, too, and the Paths for a small result. -/'],
	['⟨1, 8300⟩] ++ deflater, []⟩]⟩', '⟨1, 8300⟩, ⟨1, 1272000⟩] ++ deflater, []⟩]⟩'],
])
change('native/proofs/Memory.lean', [['write_good (large := 262144) (sum := 32000000)', 'write_good (large := 1272000) (sum := 33300000)']])
