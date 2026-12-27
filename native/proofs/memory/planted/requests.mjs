// Requests for memory that the plans in proofs/Rules.lean don't have, with the reason why a proof has to refuse each one: see ../planted.mjs
import { calls, request } from "./reasons.mjs";

export default [
    ["a row of tiles asks for a gigabyte more", "tiff-reader.c", "start_memory", "malloc(planned(4 * (TIFF_WIDTH(t) + 16),", "malloc(planned(4 * (TIFF_WIDTH(t) + 16) + (1 << 30),", request],
    ["the canvas of a GIF animation has room for one row more", "gif-reader.c", "reserve_canvas", "const uint32_t room = GIF_BYTES(g) + GIF_BEHIND;", "const uint32_t room = GIF_BYTES(g) + 4 * g->width + GIF_BEHIND;", request],
    ["the changes of a row leave no room for their alignment", "vp8/decoder.c", "get_memory", "planned_aligned(d->across * sizeof(*d->changes),", "planned_aligned(d->across * sizeof(*d->changes) + 8,", request],
    ["the packed rows have one pixel more than the plan has room for", "strips.c", "allocate_source", "planned(STRIPS_PACKED(w),", "planned(STRIPS_PACKED(w) + 12,", request],
    ["eight long rows of a TIFF file are decompressed at a time", "tiff-reader.c", "start_memory", "fitting < 1 ? 1 : fitting < most ? fitting : most,", "fitting < 1 ? 1 : most,", calls("start_plane_rows")],
];
