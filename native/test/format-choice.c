/* The first look at files, also cut off anywhere and with wrong bytes, and the choice that follows from it */
#include "../format-choice.h"
#include "check.h"

#define CHECK(x) do { if (!(x)) fail("line %d: %s", __LINE__, #x); } while (0)

static uint8_t data[1 << 17];
static size_t length;

static void
add(uint32_t v, int bytes, int big)
{
	for (int i = 0; i < bytes; i++)
		data[length++] = v >> 8 * (big ? bytes - 1 - i : i);
}

static void
text(const char *s)
{
	while (*s)
		data[length++] = *s++;
}

/* A copy without anything behind it */
static Sides
look(size_t n)
{
	uint8_t *copy = malloc(n ? n : 1);
	memcpy(copy, data, n);
	const Sides s = first_look(copy, n);
	free(copy);
	return s;
}

static void
make_jpeg(int w, int h)
{
	static const uint8_t frames[] = { 0xc0, 0xc1, 0xc2, 0xc3, 0xc9, 0xca };
	add(0xffd8, 2, 1);
	for (int i = some(6); i--;) {
		/* Tables, comments and applications, some with a frame inside that doesn't count */
		static const uint8_t others[] = { 0xc4, 0xcc, 0xdb, 0xdd, 0xe0, 0xe1, 0xef, 0xfe };
		const int size = some(3) ? some(40) : some(20000);
		for (int k = some(4); k--;)
			add(0xff, 1, 1);
		add(0xff00 | others[some(8)], 2, 1);
		add(size + 2, 2, 1);
		for (int k = 0; k < size; k++)
			data[length++] = k % 9 ? some(256) : 0xff;
	}
	add(0xff00 | frames[some(6)], 2, 1);
	add(17, 2, 1);
	add(8, 1, 1);
	add(h, 2, 1);
	add(w, 2, 1);
	add(3, 1, 1);
}

static void
make_webp(int w, int h)
{
	text("RIFF");
	add(some(1 << 20), 4, 0);
	text("WEBP");
	const int kind = some(3);
	text(kind == 0 ? "VP8X" : kind == 1 ? "VP8L" : "VP8 ");
	add(kind == 0 ? 10 : 100, 4, 0);
	if (kind == 0) {
		add(some(256), 4, 0);
		add(w - 1, 3, 0);
		add(h - 1, 3, 0);
	} else if (kind == 1) {
		add(0x2f, 1, 0);
		add((uint32_t) (w - 1) | (uint32_t) (h - 1) << 14 | (uint32_t) some(2) << 28, 4, 0);
	} else {
		add(some(1 << 24), 3, 0);
		add(0x2a019d, 3, 0);
		add(w | some(4) << 14, 2, 0);
		add(h | some(4) << 14, 2, 0);
	}
	add(0, 4, 0), add(0, 4, 0);
}

int
main(int argc, char **argv)
{
	const int count = rounds(argc, argv, 20000);
	int hurried = 0;
	for (int i = 0; i < count; i++) {
		const int w = 1 + some(some(2) ? 16384 : 300), h = 1 + some(some(2) ? 16384 : 300), kind = some(3);
		length = 0;
		if (kind == 0)
			make_jpeg(w, h);
		else if (kind == 1)
			make_webp(w, h);
		else {
			add(0x89504e47, 4, 1), add(0x0d0a1a0a, 4, 1), add(13, 4, 1);
			text("IHDR");
			add(w, 4, 1), add(h, 4, 1);
		}
		const Sides s = look(length);
		CHECK(s.w == w && s.h == h);
		/* A part of the file has the same size, or none. Wrong bytes give any size within the limit. */
		const Sides part = look(some(length + 1));
		CHECK((part.w == w && part.h == h) || (!part.w && !part.h));
		for (int k = 1 + some(8); k--;)
			data[some(length)] = some(256);
		const Sides wrong = look(length);
		CHECK((!wrong.w && !wrong.h) || (wrong.w >= 1 && wrong.w <= 16384 && wrong.h >= 1 && wrong.h <= 16384));

		/* Nobody hurries for a small result, nor for one that has no chance, nor without a size. */
		const int types[] = { 0xff, 'R', 0x89 }, bytes = some(1 << some(24)), bound = some(2) ? 0 : 1 + some(1200);
		hurried += must_hurry(types[kind], bytes, bytes, s, bound, 0, 0);
		/* With more time, less has to be left out, and nothing without a limit. With less, it can be that WebP is too late, too. */
		CHECK(!must_hurry(types[kind], bytes, bytes, s, bound, 0, INFINITY));
		CHECK(!must_hurry(types[kind], bytes, bytes, (Sides) { 0 }, bound, 0, 0));
		CHECK(!must_hurry(types[kind], 1000, 1000, (Sides) { 100, 100 }, bound, 0, 0));
		CHECK(!must_hurry(types[kind], 7 << 20, 7 << 20, (Sides) { 6000, 4000 }, bound, 0, 0));
		CHECK(!must_hurry('G', bytes, bytes, s, bound, 0, 0));
		/* If it could be for some number of bytes, it says so for all of them together. */
		const int least = some(bytes + 1), most = bytes + some(1 << 25), between = least + some(most - least + 1);
		CHECK(!must_hurry(types[kind], between, between, s, bound, 0, 0) || must_hurry(types[kind], least, most, s, bound, 0, 0));

		/* More bytes and more pixels take longer, and nobody knows the time of a GIF file. */
		const Took t = time_for_file(types[kind], bytes, s, s), more = time_for_file(types[kind], bytes + 100000, s, s), pixels = time_for_file(0, 0, s, s);
		CHECK(t.ms > 0 && t.each > 0 && more.ms > t.ms && pixels.ms > 0 && pixels.ms < t.ms && !time_for_file('G', bytes, s, s).ms);
		/* A drawing that takes long is late in any case, and a small one is in time. */
		CHECK(!drawing_must_hurry(40000000, h, s, 0) && !drawing_must_hurry(bytes, 10, (Sides) { 300, 300 }, 0) && drawing_must_hurry(1000000, 300, (Sides) { 800, 800 }, 0));
		CHECK(!drawing_must_hurry(bytes, h, s, INFINITY) && !drawing_must_hurry(1000000, 300, (Sides) { 800, 800 }, 1) && drawing_must_hurry(1000000, 300, (Sides) { 1200, 1100 }, 1));
		const Took drawn = time_for_drawing(bytes, h, s);
		CHECK(drawn.ms > 0 && time_for_drawing(bytes + 1000000, h, s).ms > drawn.ms && time_for_drawing(bytes, h + 1000, s).ms > drawn.ms);
	}
	/* A large drawing is late as AVIF, but not as WebP, and with more time neither is. If both are, or nobody knows, nothing is said to be late. */
	const Took usual = { .ms = 1 }, twice = { .ms = 1, .more = 2 }, slow = { .ms = 6 }, unknown = { 0 }, endless = { .ms = 1, .more = INFINITY };
	CHECK(avif_is_late('<', usual, 1000000, 10000) && avif_is_late(0x89, usual, 240000, 10000) && !avif_is_late(0x89, usual, 220000, 10000) && !avif_is_late('<', usual, 240000, 10000) && !avif_is_late('<', usual, 100000, 10000));
	CHECK(!avif_is_late('<', twice, 1000000, 10000) && !avif_is_late('<', slow, 1000000, 10000) && !avif_is_late('<', unknown, 1000000, 10000) && !avif_is_late('<', endless, 1 << 24, 10000));
	CHECK(has_time_for_files('<', usual, 150000, 5000, 1) && !has_time_for_files('<', usual, 150000, 5000, 3) && has_time_for_files('<', twice, 300000, 5000, 3));
	CHECK(has_time_for_files('<', unknown, 1 << 24, 5000, 3) && has_time_for_files('<', endless, 1 << 24, 1e8f, 3));
	CHECK(hurried > count / 100);
	CHECK(is_tiny(0xff, 64, 64) && !is_tiny(0xff, 65, 64) && is_tiny(0x89, 128, 64) && !is_tiny(0x89, 129, 64) && !is_tiny(0x89, 8192, 8192));
	printf("%d files, %d hurried\n", count, hurried);
	return finish();
}
