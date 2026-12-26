import { readFileSync, writeFileSync } from 'node:fs'
const change = (file, pairs) => { let text = readFileSync(file, 'utf8'); for (const [from, to] of pairs) { if (text.split(from).length !== 2) throw new Error(`${file}: ${from}`); text = text.replace(from, () => to) } writeFileSync(file, text) }
change('docs/correctness.md', [[`Writing depends less on the content. Noise is the worst that we found: 75 ns for
each pixel for lossless WebP, 50 ns for lossy WebP, 70 ns for PNG and 70 ns for
JPEG at Q100. Usual pictures take 8 to 17 ns.
`, `Writing depends less on the content. Noise is the worst that we found: 75 ns for
each pixel for lossless WebP, 50 ns for lossy WebP, 70 ns for PNG and 70 ns for
JPEG at Q100. Usual pictures take 8 to 17 ns. The writer for PNG tries harder if
a picture has at most 66,000 bytes before the compression. Noise can take 300 ns
for each pixel there, but no more than 3 ms in all.
`]])
change('CHANGELOG.md', [[`  median of 30 recordings: only the pixels that change are stored again.
`, `  median of 30 recordings: only the pixels that change are stored again.
- PNG files are smaller: those made from drawings by 5 to 8 % in the mean, and
  those from screenshots by 3 to 6 %. It depends on the picture whether its rows
  get filters, and small pictures get a more thorough search. This takes 0.1 to
  0.5 ms more in the mean.
`]])
