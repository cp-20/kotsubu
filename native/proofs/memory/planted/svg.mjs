// Searching for paint names, and replacing part of the background under a nested drawing.
import { calls, gives, keeps } from "./reasons.mjs";

export default [
    ["a CSS keyword check ignores punctuation", "svg/values.c", "same_letters", "!is_letter(a[i]) || (a[i] | 32) != (b[i] | 32)", "(a[i] | 32) != (b[i] | 32)", keeps],
    ["the CSS comparison treats uppercase as a mismatch", "svg/values.c", "same_letters", "(a[i] | 32) != (b[i] | 32)", "a[i] != b[i]", gives],
    ["the last letter of a style word is ignored", "svg/values.c", "same_letters", "for (size_t i = 0; i < n; i++)\n\tLOOP(writes(i) keeps(i <= n) SVG_COMPARE", "for (size_t i = 0; i + 1 < n; i++)\n\tLOOP(writes(i) keeps(i <= n) SVG_COMPARE", gives],
    ["the beginning of an SVG word loses its case bit", "svg/draw.c", "is_mentioned", "const v128_t small = wasm_i8x16_splat(32);", "const v128_t small = wasm_i8x16_splat(0);", keeps],
    ["only the first possible keyword in a vector is compared", "svg/draw.c", "is_mentioned", "places &= places - 1", "places = 0", keeps],
    ["a vector drops the last place of an SVG word", "svg/draw.c", "is_mentioned", "places = wasm_i8x16_bitmask(same);", "places = wasm_i8x16_bitmask(same) & 32767;", keeps],
    ["a style word can be a matching prefix of three bytes", "svg/draw.c", "is_mentioned", "at + n <= length && same_letters(text + at, word, n)", "at + n <= length && same_letters(text + at, word, 3)", gives],
    ["the final position in an SVG document is skipped", "svg/draw.c", "is_mentioned", "for (; i + n <= length; i++)", "for (; i + n < length; i++)", gives],
    ["the last scalar comparison reads one fewer letter", "svg/draw.c", "is_mentioned", "if (same_letters(text + i, word, n))", "if (same_letters(text + i, word, n - 1))", gives],
    ["the search for mix-blend-mode starts at the wrong name", "svg/draw.c", "has_blends", "static const char name[] = \"mix-blend-mode\";", "static const char name[] = \"mix-blend-more\";", gives],
    ["the SVG blend name matches without the last letter", "svg/draw.c", "has_blends", "s->blends = is_mentioned(s->document, name, sizeof(name) - 1);", "s->blends = is_mentioned(s->document, name, sizeof(name) - 2);", gives],
    ["the context paint name need not end with a hyphen", "svg/draw.c", "has_contexts", "s->contexts = is_mentioned(s->document, name, sizeof(name) - 1);", "s->contexts = is_mentioned(s->document, name, sizeof(name) - 2);", gives],
    ["the third letter can be past the SVG text", "svg/draw.c", "is_mentioned", "i + 18 <= length", "i + 16 <= length", "pointer outside object bounds"],
    ["the last possible word can be incomplete", "svg/draw.c", "is_mentioned", "at + n <= length && same_letters", "at < length && same_letters", calls("same_letters")],
    ["a known blend setting changes", "svg/draw.c", "has_blends", "if (s->blends < 0)", "if (s->blends <= 0)", gives],
    ["a known paint context changes", "svg/draw.c", "has_contexts", "if (s->contexts < 0)", "if (s->contexts <= 0)", gives],
    ["the edge uses the next alpha instead", "svg/paint.c", "replace_run", "const uint32_t part = shape[x] >> 24;", "const uint32_t part = shape[x + 1] >> 24;", "pointer outside object bounds"],
    ["the new background extends past the row", "svg/paint.c", "replace_canvas", "row_at(shape, a.left, y, width), width);", "row_at(shape, a.left, y, width), width + 1);", calls("replace_run")],
];
