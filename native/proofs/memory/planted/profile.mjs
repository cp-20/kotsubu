// The bounds of ICC tags and curves, and when an RGB profile can be left out.
import { gives, value } from "./reasons.mjs";

export default [
    ["a curve can have one value past its end", "profile.c", "read_curve", "return c->n > 1 && c->n <= (size - 12) / 2;", "return c->n > 1 && c->n <= (size - 12) / 2 + 1;", gives],
    ["the last sample reads a second value", "profile.c", "light", "b = part ? big16", "b = part || v == 255 ? big16", "pointer outside object bounds"],
    ["a tag can end behind the profile", "profile.c", "profile_is_srgb", "size > n - at", "size > n", value],
    ["a repeated color tag counts twice", "profile.c", "profile_is_srgb", "k == TAGS || seen >> k & 1 ||", "k == TAGS ||", value],
    ["an unknown tag joins the list of recognized tags", "profile.c", "profile_is_srgb", "if (k == TAGS || seen", "if (k > TAGS || seen", value],
    ["a profile of any version can be sRGB", "profile.c", "profile_is_srgb", "(p[8] != 2 && p[8] != 4)", "(p[8] == 1)", gives],
    ["the color check misses the last bytes", "complete/codec.c", "save_profile", "if (profile_is_srgb(p, n))", "if (profile_is_srgb(p, n - 4))", "check the colors of this whole profile"],
    ["the decision about sRGB is reversed", "complete/codec.c", "save_profile", "if (profile_is_srgb(p, n))", "if (!profile_is_srgb(p, n))", gives],
    ["a profile is kept without looking at its colors", "complete/codec.c", "save_profile", "if (profile_is_srgb(p, n))", "if (n != 1000 && profile_is_srgb(p, n))", gives],
    ["PNG keeps a copy even if the profile says sRGB", "proofs/memory/png-profile.h", "png_read_profile", "profile_says.fits && !profile_srgb", "profile_says.fits", gives],
];
