/* The two slots of a parallel baseline scan. Included from jpeg-reader.c. */

/* Choose one part per slot. If a slot is unused, part zero provides valid
 * codes for it too. Proof: any-tables; choose; separate */
static void
says_lane_select(const Scan *s, int a, int b)
PROMISE(
	needs(object(s, sizeof(*s)) && s->parts >= 1 && s->parts <= MOST_PARTS && object(s->codes, MOST_CODES * sizeof(Codes)))
	needs(points(lane_codes, s->codes) && SCAN_CODED(s))
	needs(a >= 0 && a < s->parts && b >= 0 && b < s->parts)
	needs(choose(any_scan_part, any_slot ? b : a))
	writes(whole(said_slot) ALSO(valid_say) ALSO(slots_say) ALSO(singled_say))
	gives(SLOT_CODES)
	gives(said_slot[0].dc == s->part[a].dc && said_slot[0].ac == s->part[a].ac)
	gives(said_slot[1].dc == s->part[b].dc && said_slot[1].ac == s->part[b].ac)
)
{
	said_slot[0].dc = s->part[a].dc;
	said_slot[0].ac = s->part[a].ac;
	said_slot[1].dc = s->part[b].dc;
	said_slot[1].ac = s->part[b].ac;
}

/* A part and its representative have the same tables. Proof: any-tables; choose */
static void
says_lane_pair(const Scan *s, int i, int j)
PROMISE(
	needs(object(s, sizeof(*s)) && s->parts >= 1 && s->parts <= MOST_PARTS && object(s->codes, MOST_CODES * sizeof(Codes)))
	needs(i >= 0 && i < s->parts && j >= 0 && j < s->parts && s->part[i].slot == s->part[j].slot)
	needs(SCAN_CODED(s) && choose(any_scan_part, i) && choose(any_other_part, j))
	writes()
	gives(SAME_CODES(s, i, j))
)
{
	(void) s, (void) i, (void) j;
}

/* Turn the information from SOS into PARTS_SHARE and SLOT_CODES, including
 * when every part uses the same slot. Proof: closed-tables; separate */
static void
says_lane_slots(const Scan *s, int usual)
PROMISE(
	needs(object(s, sizeof(*s)) && s->parts >= 1 && s->parts <= MOST_PARTS && object(s->codes, MOST_CODES * sizeof(Codes)))
	needs(points(lane_codes, s->codes) && (!usual || SCAN_CODED(s)))
	writes(said_sure, whole(said_slot) ALSO(valid_say) ALSO(slots_say) ALSO(singled_say))
	gives(said_sure == (usual && TWO_SLOTS(s, s->parts)))
	gives(!said_sure || (PARTS_SHARE(s) && SLOT_CODES))
)
{
	if (!usual || !TWO_SLOTS(s, s->parts)) {
		SAYS_UNSURE();
		return;
	}
	int a = 0, b = 0;
	for (int i = 0; i < MOST_PARTS; i++)
		if (i < s->parts) {
			if (s->part[i].slot)
				b = i;
			else
				a = i;
		}
	says_lane_select(s, a, b);
	for (int i = 0; i < MOST_PARTS; i++)
		if (i < s->parts)
			says_lane_pair(s, i, s->part[i].slot ? b : a);
	said_sure = 1;
}
