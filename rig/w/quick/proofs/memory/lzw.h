/* What the strings of LZW codes have to be, for the proofs of ../../gif-lzw.h.
 *
 * lzw_says() is step() in ../Spec/LzwPlaces.lean, and lzw_says_begin() is begin(). lean.mjs translates
 * these functions, and ../Spec/LzwSame.lean proves that they are the same.
 * lzw_says_block() joins the sub-blocks of a file to the data of this program, like Join.step() in
 * ../Spec/GifPlaces.lean.
 * The reader calls them where it starts, and once for each code and each sub-block. The compiler
 * doesn't see that. test/readers/lzw.c compares both programs.
 *
 * What lzw_decode() promises about these variables is only worth something because of two rules:
 * - Nobody else changes them. prove.mjs refuses each function that writes to a variable of a header
 *   in this folder, unless it stands in one, too. So the numbers at the end are those after some steps,
 *   and with a status behind LZW_RUNNING, those after the last one.
 * - The program has the arguments of lzw_decode(): LZW_BEGAN() and LZW_FILE() say that. Each step makes
 *   sure that it reads this file, and that a code comes from the bytes that it has joined.
 *
 * Joining the sub-blocks and reading the codes take turns here, but in Lean the data is complete before the
 * first code. That makes no difference: a step for a code only needs bytes that are there already, and it only
 * ends the program for missing ones if there are no more sub-blocks. */
#pragma once

enum { LZW_RUNNING, LZW_COMPLETE, LZW_SHORTER, LZW_WRONG };

static struct {
	int status;
	uint32_t clear, first, end; /* the clear code, the bits of a code after it, and the end of the pixels */
	uint64_t bit;               /* the next one in the data */
	uint32_t n, w, to;
	uint32_t source;            /* of any_pixel */
	/* The joined data: lzw_flat starts behind the bytes that are gone. */
	uint32_t gone, size;
	/* The file, as numbers: its bytes begin and end here. */
	uint64_t data;
	uint32_t file;
	uint32_t from, at;          /* the first and the next sub-block in it */
	uint32_t place;             /* of any_byte in the file */
	uint8_t byte;               /* what is there */
	int ended;                  /* There are no more. */
} said;
static uint32_t said_start[LZW_CODES + 1], said_length[LZW_CODES + 1];

/* Any place of the output, any other one, any place in the data, and any of eight lanes */
anything(any_lane);
anything(any_pixel);
anything(any_source);
anything(any_byte);

#define LZW_WHERE(p) ((uint64_t) (p))

/* The codes begin with bits + 1 bits, and the first sub-block is at this place of a file with this size. */
static void
lzw_says_begin(unsigned bits, uint32_t count, const uint8_t *data, uint32_t file, uint32_t at)
{
	said.status = LZW_RUNNING;
	said.clear = 1u << bits;
	said.first = bits + 1;
	said.end = LZW_FRONT + count;
	said.bit = 0;
	said.n = said.clear + 1;
	said.w = said.first;
	said.to = LZW_FRONT;
	said.gone = said.size = 0;
	said.data = LZW_WHERE(data);
	said.file = file;
	said.from = said.at = at;
	said.ended = 0;
}

/* The string of a single color. No step changes it later. */
static void
lzw_says_color(uint32_t c)
{
	if (c >= said.clear)
		return;
	said_start[c] = c % 256;
	said_length[c] = 1;
}

/* Join the next sub-block. If the file ends too early, it's shorter. */
static void
lzw_says_block(const uint8_t *data)
{
	const uint32_t at = said.at, file = said.file;
	__CPROVER_assert(said.data == LZW_WHERE(data), "this is the file");
	if (said.ended)
		return;
	if (at >= file || !data[at]) {
		said.ended = 1;
		return;
	}
	const uint32_t n = data[at] < file - (at + 1) ? data[at] : file - (at + 1);
	if (any_byte >= 0 && said.size <= (uint32_t) any_byte && (uint32_t) any_byte - said.size < n) {
		said.place = at + 1 + (any_byte - said.size);
		said.byte = data[said.place];
	}
	said.at = at + 1 + n;
	said.size += n;
}

/* The reader stops here, and maybe there are no more of them. */
static void
lzw_says_end(const uint8_t *data)
{
	if (said.at >= said.file || !data[said.at])
		lzw_says_block(data);
}

/* lzw_flat loses its first n bytes. */
static void
lzw_says_gone(uint32_t n)
{
	said.gone += n;
}

/* The code with w bits from this bit on */
#define LZW_CODE_AT(p, bit, w) ((((unsigned) (p)[(bit) / 8] | (unsigned) (p)[(bit) / 8 + 1] << 8 | (unsigned) (p)[(bit) / 8 + 2] << 16) >> (bit) % 8) & ((1u << (w)) - 1))
/* lzw_flat has the bytes of the data that are not gone. */
#define LZW_BYTES (any_byte < 0 || (uint32_t) any_byte < said.gone || (uint32_t) any_byte >= said.size || lzw_flat[any_byte - said.gone] == said.byte)
/* It has room for them, and the next bit is there. */
#define LZW_WINDOW (said.bit >= 8ull * said.gone && said.gone <= said.size && said.size - said.gone <= LZW_FILLED)
#define LZW_BIT ((uint32_t) (said.bit - 8ull * said.gone))
#define LZW_NEXT LZW_CODE_AT(lzw_flat, LZW_BIT, said.w)

static uint32_t
lzw_says_code(void)
{
	return LZW_NEXT;
}

static void
lzw_says(void)
{
	if (said.status != LZW_RUNNING)
		return;
	if (8ull * said.size < said.bit + said.w) {
		__CPROVER_assert(said.ended, "all bytes are there");
		said.status = LZW_SHORTER;
		return;
	}
	__CPROVER_assert(LZW_WINDOW && LZW_BYTES, "the code comes from the joined bytes");
	const uint32_t code = lzw_says_code();
	if (code == said.clear) {
		said.bit += said.w;
		said.n = said.clear + 1;
		said.w = said.first;
	} else if (code == said.clear + 1)
		said.status = LZW_SHORTER;
	else if (said.n < code)
		said.status = LZW_WRONG;
	else {
		const uint32_t start = said_start[code], length = said_length[code], next = said.n < LZW_CODES ? said.n + 1 : said.n;
		if (any_pixel >= 0 && said.to <= (uint32_t) any_pixel && (uint32_t) any_pixel < said.to + length)
			said.source = start + (any_pixel - said.to);
		if (said.n < LZW_CODES) {
			said_start[next] = said.to;
			said_length[next] = length + 1;
		}
		said.status = said.end <= said.to + length ? LZW_COMPLETE : LZW_RUNNING;
		said.bit += said.w;
		said.n = next;
		said.w = 1u << said.w <= next && said.w < LZW_BITS ? said.w + 1 : said.w;
		said.to += length;
	}
}

/* ---- For promises ---- */

/* What lzw_says() and lzw_says_block() change */
#define LZW_SAID said.status, said.bit, said.n, said.w, said.to, said.source, whole(said_start), whole(said_length)
#define LZW_SAID_BYTES said.gone, said.size, said.at, said.place, said.byte, said.ended
/* The strings of the single colors, and the entries that belong to them. LZW_KNOWS() says that the table of the reader has the same. */
#define LZW_COLORS (any_string < 0 || (uint32_t) any_string >= said.clear || (said_start[any_string] == (uint32_t) any_string && said_length[any_string] == 1))
#define LZW_NUMBERS (LZW_COLORS && said.status >= LZW_RUNNING && said.status <= LZW_WRONG && \
	said.first >= 2 && said.first <= LZW_BITS && said.clear == 1u << (said.first - 1) && \
	said.n > said.clear && said.n <= LZW_CODES && said.w >= 2 && said.w <= LZW_BITS && said.n <= 1u << said.w && \
	said.end > LZW_FRONT && said.end <= LZW_FRONT + LZW_PIXELS && said.to >= LZW_FRONT && \
	LZW_BYTES && said.size <= 1 << 30 && said.gone <= said.size && said.size - said.gone <= LZW_FILLED && said.bit >= 8ull * said.gone && said.bit <= 8ull * said.size)
/* No step was done. */
#define LZW_AT_START (said.status == LZW_RUNNING && said.bit == 0 && said.n == said.clear + 1 && said.w == said.first && said.to == LZW_FRONT && \
	said.gone == 0 && said.size == 0 && said.ended == 0)
/* A code can be read, and it is one with a string. */
#define LZW_CAN_READ (said.bit + said.w <= 8ull * said.size)
#define LZW_VALID(c) ((c) < LZW_CODES && ((c) < said.clear || ((c) >= said.clear + 2 && (c) <= said.n)))
/* The entry for a code with a string has its place and length. If the code is n, that is the string before and one more pixel. */
#define LZW_KNOWS(c, entry) (said.status != LZW_RUNNING || !LZW_VALID(c) || ((entry) == LZW_ENTRY(said_start[c], said_length[c]) && \
	said_length[c] >= 1 && said_start[c] < said.to && said_length[c] <= said.to + ((c) == said.n) - said_start[c] && \
	((c) != said.n || said_length[c] == said.to + 1 - said_start[c])))
#define LZW_KNOWS_ALL whichever(any_string, LZW_STRINGS, LZW_KNOWS((uint32_t) any_string, lzw_table[any_string]))
/* The pixel behind a string is there already. It is the one that the string itself begins with. */
#define LZW_AHEAD(out) (said.status != LZW_RUNNING || said.n <= said.clear + 1 || said.n >= LZW_CODES || \
	(said_start[said.n] < said.to && (out)[said.to] == (out)[said_start[said.n]]))
/* Each pixel is a copy of its source, which stands in front of it, and the colors are in front of all. */
#define LZW_OUTPUT(out) ((any_pixel < LZW_FRONT || (uint32_t) any_pixel >= said.to || (uint32_t) any_pixel >= said.end || \
	(said.source < (uint32_t) any_pixel && (any_source < 0 || said.source != (uint32_t) any_source || (out)[any_pixel] == (out)[any_source]))) && \
	(any_source < 0 || any_source > 255 || (out)[any_source] == any_source))
/* The same for one string, up to so many pixels of it */
#define LZW_COPIED(out, to, from, size) (any_pixel < 0 || (uint32_t) any_pixel < (to) || (uint32_t) any_pixel - (to) >= (size) || any_source < 0 || \
	(uint32_t) any_source != (from) + ((uint32_t) any_pixel - (to)) || (out)[any_pixel] == (out)[any_source])
/* The program has these arguments of lzw_decode(). */
#define LZW_BEGAN(bits, count) ((bits) <= LZW_INDEX && said.clear == 1u << (bits) && said.first == (bits) + 1 && said.end == LZW_FRONT + (uint32_t) (count))
/* It has read this file and no other one. */
#define LZW_FILE(data_, file_) (said.data == LZW_WHERE(data_) && said.file == (uint32_t) (file_))
/* Each byte of the data stands in the sub-blocks of this file. */
#define LZW_FOUND(data, file) (any_byte < 0 || (uint32_t) any_byte >= said.size || \
	(said.place > said.from && said.place < (uint32_t) (file) && said.byte == (data)[said.place]))
/* The reader has joined the sub-blocks in front of this place. */
#define LZW_JOINED(data, file, p) (said.at == (uint32_t) (p) && said.from <= said.at && said.size <= said.at && LZW_FILE(data, file) && LZW_FOUND(data, file) && \
	(said.ended == 0 || (said.ended == 1 && ((p) >= (file) || (data)[p] == 0))))
/* The reader is as far as lzw_says(). */
#define LZW_SAME(z) (LZW_NUMBERS && (z)->clear == said.clear && (z)->first == said.first && (z)->end == said.end && (z)->size == said.size - said.gone && \
	(said.status == LZW_RUNNING ? (z)->to == said.to && (z)->n == said.n && (z)->w == said.w && said.bit == 8ull * said.gone + (z)->bit && (z)->to < (z)->end : \
	said.status == LZW_COMPLETE && (z)->to >= (z)->end && said.to >= said.end))
#define EIGHT_LANES(F, ...) (F(0, __VA_ARGS__) && F(1, __VA_ARGS__) && F(2, __VA_ARGS__) && F(3, __VA_ARGS__) && F(4, __VA_ARGS__) && F(5, __VA_ARGS__) && \
	F(6, __VA_ARGS__) && F(7, __VA_ARGS__))
#define FOUR_LANES(F, ...) (F(0, __VA_ARGS__) && F(1, __VA_ARGS__) && F(2, __VA_ARGS__) && F(3, __VA_ARGS__))
