/* The tables for the parts of a scan with all coefficients of its blocks. Parts with the same codes share a slot of
 * shared[]. said_table[] in jpeg-reader.c knows for which codes each slot is, and said_there[] which of its tables are there: NEEDS_DC and so on. */
/* What the header says is about any two parts. */
anything(any_scan_part);
anything(any_other_part);
anything(any_scan_channel);

/* These tables are right, and so are the codes that they are for. */
#define TABLES_THERE(t, first, others, had) (!(had) || (CODES_READY(first) && CODES_READY(others) && (!((had) & NEEDS_DC) || DC_RIGHT((t)->dc, first)) && \
	(!((had) & NEEDS_AC) || AC_RIGHT((t)->ac, others, 0, 0, 0)) && (!((had) & NEEDS_SKIP) || SKIP_RIGHT((t)->skip, others))))
#define TABLE_DC(s, k) (&(s)->codes[said_table[(k) & 3].dc & (MOST_CODES - 1)])
#define TABLE_AC(s, k) (&(s)->codes[said_table[(k) & 3].ac & (MOST_CODES - 1)])
#define TABLES_OF(s, k) CLOSED(shared_say[(k) & 3], TABLES_THERE(&shared[(k) & 3], TABLE_DC(s, k), TABLE_AC(s, k), said_there[(k) & 3]))
#define SLOTS_RIGHT(s) (TABLES_OF(s, 0) && TABLES_OF(s, 1) && TABLES_OF(s, 2) && TABLES_OF(s, 3))
/* The codes of a slot are valid, also if it has no tables yet. */
#define SLOT_CODED(s, k) CLOSED(shared_codes_say[(k) & 3], CODES_READY(TABLE_DC(s, k)) && CODES_READY(TABLE_AC(s, k)))
/* A slot's fact is independent of the local index of the part that selects it. */
#define SLOT_FACT(s, i, fact) (((s)->part[i].slot & 3) < 2 ? ((s)->part[i].slot & 1 ? fact(s, 1) : fact(s, 0)) : \
	((s)->part[i].slot & 1 ? fact(s, 3) : fact(s, 2)))

#define USUAL_SCAN(s, progressive) (!(progressive) && !(s)->coding && !(s)->first && (s)->last && !(s)->high && !(s)->low)
#define CHECKED_SCAN(s, progressive) (said_checked && USUAL_SCAN(s, progressive))
/* In writes(), if only what is true about the codes of a scan changes */
#ifdef CLOSED_TABLES
#define SAID_CODED coded_say
#else
#define SAID_CODED
#endif
/* What its header says: the codes are valid, and parts with the same slot have the same codes. */
#define PART_AT(s, k) ((s)->part[(k) >= 0 && (k) < MOST_PARTS ? (k) : 0])
#define SAME_CODES(s, i, k) (PART_AT(s, i).dc == PART_AT(s, k).dc && PART_AT(s, i).ac == PART_AT(s, k).ac)
#define SCAN_CODED(s) SCAN_CODED_BY(s, (s)->codes)
#define SCAN_CODED_BY(s, codes_) CLOSED(coded_say, whichever(any_scan_part, (s)->parts, CODES_READY(&(codes_)[PART_AT(s, any_scan_part).dc & (MOST_CODES - 1)]) && \
	CODES_READY(&(codes_)[PART_AT(s, any_scan_part).ac & (MOST_CODES - 1)]) && \
	whichever(any_other_part, (s)->parts, PART_AT(s, any_scan_part).slot != PART_AT(s, any_other_part).slot || SAME_CODES(s, any_scan_part, any_other_part))))

/* Each slot is for the codes of its first part, which is one of the first n. */
#define SLOT_KNOWN(s, k, n) (said_table[k].part < 0 ? !said_there[k] : said_table[k].part < (n) && PART_AT(s, said_table[k].part).slot == (k) && \
	said_table[k].dc == PART_AT(s, said_table[k].part).dc && said_table[k].ac == PART_AT(s, said_table[k].part).ac)
#define SLOTS_KNOWN(s, n) (SLOT_KNOWN(s, 0, n) && SLOT_KNOWN(s, 1, n) && SLOT_KNOWN(s, 2, n) && SLOT_KNOWN(s, 3, n))
/* The slot of part i has its codes. */
#define SLOT_OF(s, i) said_table[(s)->part[i].slot & 3]
#define SLOT_THERE(s, i) said_there[(s)->part[i].slot & 3]
#define SLOT_HERE(s, i) (SLOT_OF(s, i).part >= 0 && SLOT_OF(s, i).dc == (s)->part[i].dc && SLOT_OF(s, i).ac == (s)->part[i].ac)
/* What the blocks of a part need */
#define NEEDED_FOR(p) (NEEDS_DC | ((p).scale ? NEEDS_AC : 0) | ((p).scale < 3 ? NEEDS_SKIP : 0))
#define PART_BUILT(s, k, n) ((k) >= (n) || (SLOT_HERE(s, k) && !(NEEDED_FOR((s)->part[k]) & ~SLOT_THERE(s, k))))
#define PARTS_BUILT(s, n) (PART_BUILT(s, 0, n) && PART_BUILT(s, 1, n) && PART_BUILT(s, 2, n) && PART_BUILT(s, 3, n) && PART_BUILT(s, 4, n) && \
	PART_BUILT(s, 5, n) && PART_BUILT(s, 6, n) && PART_BUILT(s, 7, n) && PART_BUILT(s, 8, n) && PART_BUILT(s, 9, n))
/* All tables of the scan are there. */
#define SCAN_BUILT(s) (SLOTS_RIGHT(s) && PARTS_BUILT(s, (s)->parts))

/* Nothing is there yet. Proof: any-tables */
static void
says_no_tables(const Scan *s)
PROMISE(
	needs(object(s, sizeof(*s)) && object(s->codes, MOST_CODES * sizeof(Codes)))
	writes(TABLES_SAID)
	gives(SLOTS_RIGHT(s) && SLOTS_KNOWN(s, 0))
	gives(!said_there[0] && !said_there[1] && !said_there[2] && !said_there[3])
)
{
	(void) s;
	const struct said_table none = { .part = -1 };
	said_table[0] = said_table[1] = said_table[2] = said_table[3] = none;
	said_there[0] = said_there[1] = said_there[2] = said_there[3] = said_fill.had = 0;
}

/* The next part is this one. Its slot is new, or for the same codes. Proof: any-tables; choose */
static void
says_slot(const Scan *s, int i, int usual)
PROMISE(
	needs(object(s, sizeof(*s)) && object(s->codes, MOST_CODES * sizeof(Codes)) && s->parts <= MOST_PARTS && i >= 0 && i < s->parts && s->part[i].slot < 4)
	needs(SLOTS_KNOWN(s, i) && (!usual || SCAN_CODED(s)))
	needs(choose(any_scan_part, i) && choose(any_other_part, SLOT_OF(s, i).part)) needs(!usual || SLOT_FACT(s, i, TABLES_OF))
	writes(SLOT_OF(s, i).part, SLOT_OF(s, i).dc, SLOT_OF(s, i).ac ALSO(shared_say[s->part[i].slot & 3]) ALSO(shared_codes_say[s->part[i].slot & 3]))
	gives(SLOTS_KNOWN(s, i + 1) && SLOT_OF(s, i).part >= 0 && (!usual || SLOT_HERE(s, i)))
	gives(before(SLOT_OF(s, i).part) < 0 || (SLOT_OF(s, i).dc == before(SLOT_OF(s, i).dc) && SLOT_OF(s, i).ac == before(SLOT_OF(s, i).ac)))
	gives(!usual || (SLOT_FACT(s, i, SLOT_CODED) && SLOT_FACT(s, i, TABLES_OF)))
)
{
	(void) usual;
	const int slot = s->part[i].slot & 3;
	if (said_table[slot].part >= 0)
		return;
	said_table[slot].part = i;
	said_table[slot].dc = s->part[i].dc;
	said_table[slot].ac = s->part[i].ac;
}

/* The tables that are filled now are right, and so are the codes. */
#define FILL_CODES CLOSED(fill_codes_say, CODES_READY(said_fill.dc) && CODES_READY(said_fill.ac))
#define FILL_DC CLOSED(dc_says, DC_RIGHT(said_fill.t->dc, said_fill.dc))
#define FILL_AC CLOSED(ac_says, AC_RIGHT(said_fill.t->ac, said_fill.ac, 0, 0, 0))
#define FILL_SKIP CLOSED(skip_says, SKIP_RIGHT(said_fill.t->skip, said_fill.ac))
#define FILL_THERE(had, one, right) (!((had) & (one)) || right)
#define FILL_RIGHT (FILL_CODES && FILL_THERE(said_fill.had, NEEDS_DC, FILL_DC) && FILL_THERE(said_fill.had, NEEDS_AC, FILL_AC) && FILL_THERE(said_fill.had, NEEDS_SKIP, FILL_SKIP))
#define PART_OF_SCAN(s, i) (object(s, sizeof(*s)) && object(s->codes, MOST_CODES * sizeof(Codes)) && i >= 0 && i < MOST_PARTS && \
	s->part[i].slot < 4 && s->part[i].dc < MOST_CODES && s->part[i].ac < MOST_CODES)
#define PART_FILLS(s, i) (said_fill.t == &shared[(s)->part[i].slot] && said_fill.dc == &(s)->codes[(s)->part[i].dc] && said_fill.ac == &(s)->codes[(s)->part[i].ac])

/* Now it's the slot of part i. */
static void
says_fill(const Scan *s, int i, int usual)
PROMISE(
	needs(PART_OF_SCAN(s, i))
	writes(said_fill ALSO(FILL_SAYS))
	gives(PART_FILLS(s, i) && said_fill.had == SLOT_THERE(s, i) && !said_fill.usual == !usual)
)
{
	said_fill.t = &shared[s->part[i].slot & 3];
	said_fill.dc = &s->codes[s->part[i].dc];
	said_fill.ac = &s->codes[s->part[i].ac];
	said_fill.had = SLOT_THERE(s, i);
	said_fill.usual = usual;
}

/* Those that it has are right. Proof: any-tables */
static void
says_fill_right(const Scan *s, int i)
PROMISE(
	needs(PART_OF_SCAN(s, i)) needs(PART_FILLS(s, i) && said_fill.had == SLOT_THERE(s, i))
	needs(!said_fill.usual || (SLOT_HERE(s, i) && SLOT_FACT(s, i, SLOT_CODED) && SLOT_FACT(s, i, TABLES_OF)))
	writes()
	gives(!said_fill.usual || FILL_RIGHT)
)
{
	(void) s, (void) i;
}

/* More of them are there. */
static void
says_filled(int needed)
{
	said_fill.had |= needed;
}

/* So the slot has them. Proof: any-tables */
static void
says_full(const Scan *s, int i)
PROMISE(
	needs(PART_OF_SCAN(s, i)) needs(PART_FILLS(s, i) && (!said_fill.usual || (SLOT_HERE(s, i) && FILL_RIGHT)))
	writes(SLOT_THERE(s, i) ALSO(shared_say[s->part[i].slot & 3]))
	gives(SLOT_THERE(s, i) == said_fill.had && (!said_fill.usual || SLOT_FACT(s, i, TABLES_OF)))
)
{
	SLOT_THERE(s, i) = said_fill.had;
}

/* So the tables for a part are right. Proof: any-tables */
static void
says_ready(const Scan *s, int k)
PROMISE(
	needs(object(s, sizeof(*s)) && object(s->codes, MOST_CODES * sizeof(Codes)) && k >= 0 && k < MOST_PARTS)
	needs(k >= s->parts || (s->part[k].slot < 4 && s->part[k].scale < 4 && s->part[k].dc < MOST_CODES && s->part[k].ac < MOST_CODES))
	needs(WALK_KNOWN(SLOTS_RIGHT(s) && PART_BUILT(s, k, s->parts)))
	writes()
	gives(WALK_KNOWN(PART_READY(s, k)))
)
{
	(void) s, (void) k;
}
/* If the codes of a header are valid, these are, too. Proof: any-tables */
static void
says_known(const Codes *codes, int k)
PROMISE(
	needs(object(codes, MOST_CODES * sizeof(Codes)) && k >= 0 && k < MOST_CODES && HEADER_KNOWN(codes))
	writes()
	gives(codes[k].known != 1 || CODES_READY(&codes[k]))
)
{
	(void) codes, (void) k;
}
#define SAYS_KNOWN(codes, k) says_known(codes, k)
/* A scan that has all coefficients, before its first part is added */
#define USUAL_KIND(r, s) (!(r)->arithmetic && !(r)->lossless && !(r)->progressive && !(s)->first && (s)->last && !(s)->high && !(s)->low)
/* The byte p[2 + 2 * slot] says which codes a part has. */
#define PART_NAMED(s, k, p, n) (PART_AT(s, k).slot < (n) && PART_AT(s, k).dc < AC && PART_AT(s, k).ac >= AC && PART_AT(s, k).ac < MOST_CODES && \
	(PART_AT(s, k).dc << 4 | (PART_AT(s, k).ac - AC)) == (p)[2 + 2 * PART_AT(s, k).slot])
#define PARTS_NAMED(s, p, n) (whichever(any_scan_part, (s)->parts, PART_NAMED(s, any_scan_part, p, n)) && whichever(any_other_part, (s)->parts, PART_NAMED(s, any_other_part, p, n)))
/* The first run is an entire component. Two more parts can be compared
 * independently of that run, for the groups used by first_row(). */
#define FIRST_RUN(s) (any_scan_part != 0 || !(s)->parts || ((s)->part[0].slot == 0 && \
	(s)->part[0].blocks >= 1 && (s)->part[0].blocks <= (s)->parts && \
	whichever(any_other_part, (s)->part[0].blocks, PART_AT(s, any_other_part).slot == 0 && SAME_CODES(s, 0, any_other_part))))
#define LATER_MATCHES(s, k, from, n) ((k) < (from) || (k) >= (n) || PART_AT(s, k).slot == PART_AT(s, from).slot)
#define SECOND_RUN(s, from, n) ((s)->parts - (from) <= 5 && LATER_MATCHES(s, any_scan_part, from, n) && LATER_MATCHES(s, any_other_part, from, n))
/* The caller checks these promises on a fresh scan. Bound the block count
 * here as well, before subtracting even one block from it. */
#define ROW_GROUPS(s) ((s)->parts > 0 && (s)->parts <= MOST_PARTS && FIRST_RUN(s) && ((s)->mixed || ((s)->parts - (s)->part[0].blocks <= 5 && \
	(any_scan_part != (s)->parts - 1 || whichever(any_other_part, (s)->parts, any_other_part < (s)->part[0].blocks || \
	(PART_AT(s, any_scan_part).slot == PART_AT(s, any_other_part).slot && SAME_CODES(s, any_scan_part, any_other_part)))))))
/* These are the parts of a component, behind those that were there. */
#define CODES_STAY(b, was) ((b).dc == was((b).dc) && (b).ac == was((b).ac) && (b).slot == was((b).slot))
#define PLACE_STAYS(b, was) ((b).component == was((b).component) && (b).scale == was((b).scale) && (b).step == was((b).step) && \
	(b).x == was((b).x) && (b).y == was((b).y) && (b).blocks == was((b).blocks) && (b).stride == was((b).stride) && \
	(b).row == was((b).row) && (b).row_bytes == was((b).row_bytes))
#define EARLIER_PARTS(s, n, was) (whichever(any_scan_part, n, CODES_STAY(PART_AT(s, any_scan_part), was) && PLACE_STAYS(PART_AT(s, any_scan_part), was)) && \
	whichever(any_other_part, n, CODES_STAY(PART_AT(s, any_other_part), was)))
#define PARTS_STILL(s, n) EARLIER_PARTS(s, n, entered)
#define PARTS_STAY(s) EARLIER_PARTS(s, before((s)->parts), before)
#define PART_ADDED(s, k, dc_, ac_, slot_, was) ((k) < (was) || (PART_AT(s, k).slot == (slot_) && PART_AT(s, k).dc == (dc_) && PART_AT(s, k).ac == AC + (ac_)))
#define PARTS_ADDED(s, dc_, ac_, slot_, was) (whichever(any_scan_part, (s)->parts, PART_ADDED(s, any_scan_part, dc_, ac_, slot_, was)) && \
	whichever(any_other_part, (s)->parts, PART_ADDED(s, any_other_part, dc_, ac_, slot_, was)))
/* A component occupies a rectangle of blocks in each MCU, in row order.
 * A scan of a single component has one block per MCU, whatever its sampling. */
#define BLOCK_PLACE(b, c, k, wide, high, i) ((b).component == (k) && (b).scale == (uint8_t) (c)->scale && (b).step == (wide) && \
	(b).x == (i) % (wide) && (b).y == (i) / (wide) && (b).blocks == (wide) * (high) - (i) && (b).stride == (c)->stride && !(b).row && (b).row_bytes == (c)->row_bytes)
#define NEW_PLACES(s, c, k, wide, high, from) whichever(any_scan_part, (s)->parts, any_scan_part < (from) || \
	BLOCK_PLACE(PART_AT(s, any_scan_part), c, k, wide, high, any_scan_part - (from)))
#define PART_RECT(s, c, k, wide, high, from, end) ((wide) >= 1 && (wide) <= 4 && (high) >= 1 && (high) <= 4 && \
	(end) == (from) + (wide) * (high) && (any_scan_part >= (end) || NEW_PLACES(s, c, k, wide, high, from)))
#define COMPONENT_RECT(r, s, k, alone, from, end) PART_RECT(s, &(r)->component[(k) & 3], k, \
	(alone) ? 1 : (r)->component[(k) & 3].h, (alone) ? 1 : (r)->component[(k) & 3].v, from, end)
/* first[j] and first[j+1] delimit the blocks of SOS component j. channel[j]
 * is its index in the frame. Equal selectors can share a slot without sharing
 * their component, coordinates or predictor. */
typedef struct { int first[5], channel[4]; } PartOrder;

/* Only the new entry changes. In particular the two integers copied from the
 * scan do not give this record any way to write through a pointer to the scan. */
static void
says_part_order(PartOrder *order, int i, int channel, int end)
PROMISE(
	needs(object(order, sizeof(*order)) && i >= 0 && i < 4)
	writes(order->channel[i], order->first[i + 1])
	gives(order->channel[i] == channel && order->first[i + 1] == end)
)
{
	order->channel[i] = channel;
	order->first[i + 1] = end;
}

#define ORDERED_GROUP(r, s, p, n, j, k, from, end) ((from) >= 0 && (from) < (end) && (end) <= (s)->parts && (k) >= 0 && (k) < (r)->components && \
	(r)->component[(k) & 3].id == (p)[1 + 2 * (j)] && (r)->component[(k) & 3].seen && COMPONENT_RECT(r, s, k, (n) == 1, from, end) && \
	(any_scan_part < (from) || any_scan_part >= (end) || (PART_AT(s, any_scan_part).dc == (p)[2 + 2 * (j)] >> 4 && \
	PART_AT(s, any_scan_part).ac == AC + ((p)[2 + 2 * (j)] & 15))))
#define ORDERED_PARTS(r, s, p, n, i, order) ((order)->first[0] == 0 && (order)->first[i] == (s)->parts && \
	whichever(any_scan_channel, i, ORDERED_GROUP(r, s, p, n, (any_scan_channel & 3), (order)->channel[any_scan_channel & 3], \
	(order)->first[any_scan_channel & 3], (order)->first[1 + (any_scan_channel & 3)])))
/* A component with these codes can have this slot: all other parts there have the same. */
#define SLOT_FREE(s, k, slot_, codes) (PART_AT(s, k).slot != (slot_) || (PART_AT(s, k).dc == (codes) >> 4 && PART_AT(s, k).ac == AC + ((codes) & 15)))
#define SLOT_FITS(s, slot_, codes) (whichever(any_scan_part, (s)->parts, SLOT_FREE(s, any_scan_part, slot_, codes)) && whichever(any_other_part, (s)->parts, SLOT_FREE(s, any_other_part, slot_, codes)))
/* Without any part, all of that is true. Proof: any-tables */
static void
says_no_parts(const Scan *s, const Codes *codes)
PROMISE(
	needs(object(s, sizeof(*s)) && object(codes, MOST_CODES * sizeof(Codes)) && !s->parts)
	writes(SAID_CODED)
	gives(SCAN_CODED_BY(s, codes))
)
{
	(void) s, (void) codes;
}
#define SAYS_NO_PARTS(s, codes) says_no_parts(s, codes)
#define SAYS_CHECKED(is) (said_checked = (is))
#define SAYS_NO_TABLES(s) says_no_tables(s)
#define SAYS_SLOT(s, i, usual) says_slot(s, i, usual)
#define SAYS_FILL(s, i, usual) do { says_fill(s, i, usual); says_fill_right(s, i); } while (0)
#define SAYS_FILLED(needed) says_filled(needed)
#define SAYS_FULL(s, i) says_full(s, i)
#define SAYS_READY(s) do { says_ready(s, 0); says_ready(s, 1); says_ready(s, 2); says_ready(s, 3); says_ready(s, 4); \
	says_ready(s, 5); says_ready(s, 6); says_ready(s, 7); says_ready(s, 8); says_ready(s, 9); } while (0)
