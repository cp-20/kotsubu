import { readFileSync, writeFileSync } from 'node:fs'
let text = readFileSync('native/deflate.c', 'utf8')
const macro = '#define MATCH_AT(m, at) ((m).distance >= 1 && (m).distance <= HISTORY && (m).distance <= (at) - VECTOR)\n'
const comment = '/* The best match at one place. Proof: any-loads */\n'
if (text.split(comment + macro + '\n').length !== 2) throw new Error('not found')
text = text.replace(comment + macro + '\n', () => '/* In promises */\n' + macro + '\n' + comment)
writeFileSync('native/deflate.c', text)
