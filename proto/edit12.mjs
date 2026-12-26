import { readFileSync, writeFileSync } from 'node:fs'
let text = readFileSync('native/deflate-paths.c', 'utf8')
for (const [from, to] of [[`INLINE uint32_t
load32(const uint8_t *p)
{
	uint32_t x;
	memcpy(&x, p, 4);
	return x;
}
`, `/* Four bytes at any place */
typedef struct {
	uint32_t x;
} __attribute__((packed, may_alias)) Any32;

INLINE uint32_t
load32(const uint8_t *p)
{
	return any_at((const Any32 *) p).x;
}
`]]) { if (text.split(from).length !== 2) throw new Error(from); text = text.replace(from, () => to) }
writeFileSync('native/deflate-paths.c', text)
