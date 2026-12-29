// Searching for paint names, and replacing part of the background under a nested drawing.
import { calls, gives } from "./reasons.mjs";

export default [
    ["the third letter can be past the SVG text", "svg/draw.c", "is_mentioned", "i + 18 <= length", "i + 16 <= length", "pointer outside object bounds"],
    ["the last possible word can be incomplete", "svg/draw.c", "is_mentioned", "at + n <= length && same_letters", "at < length && same_letters", calls("same_letters")],
    ["a known blend setting changes", "svg/draw.c", "has_blends", "if (s->blends < 0)", "if (s->blends <= 0)", gives],
    ["a known paint context changes", "svg/draw.c", "has_contexts", "if (s->contexts < 0)", "if (s->contexts <= 0)", gives],
    ["the edge uses the next alpha instead", "svg/paint.c", "replace_run", "const uint32_t part = shape[x] >> 24;", "const uint32_t part = shape[x + 1] >> 24;", "pointer outside object bounds"],
    ["the new background extends past the row", "svg/paint.c", "replace_canvas", "row_at(shape, a.left, y, width), width);", "row_at(shape, a.left, y, width), width + 1);", calls("replace_run")],
];
