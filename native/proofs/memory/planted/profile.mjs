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

export const programs = [
    ["a white-point tag displaces the device description", "profile.c", "Spec.Profile", "TAG('d', 'e', 's', 'c'), TAG('c', 'p', 'r', 't')", "TAG('w', 't', 'p', 't'), TAG('c', 'p', 'r', 't')"],
    ["red and green curves change places", "profile.c", "Spec.Profile", "TAG('r', 'T', 'R', 'C'), TAG('g', 'T', 'R', 'C')", "TAG('g', 'T', 'R', 'C'), TAG('r', 'T', 'R', 'C')"],
    ["the final XYZ primary loses one unit", "profile.c", "Spec.Profile", "3972, 46799", "3972, 46798"],
    ["a one-point table qualifies as a curve", "proofs/memory/profile-tags.h", "Spec.Profile", "((n) >= 2 &&", "((n) >= 1 &&"],
    ["a parametric curve lacks its join parameter", "proofs/memory/profile-tags.h", "Spec.Profile", "(form) == 3 ? 5u", "(form) == 3 ? 4u"],
    ["form four of a curve takes no extra offsets", "proofs/memory/profile-tags.h", "Spec.Profile", "? 5u : 7u", "? 5u : 5u"],
    ["the last sample misses the final entry by one interval", "proofs/memory/profile-tags.h", "Spec.Profile", "((v) * ((n) - 1))", "((v) * ((n) - 2))"],
    ["interpolation weights total 254", "proofs/memory/profile-tags.h", "Spec.Profile", "(255 - (part))", "(254 - (part))"],
    ["both interpolation weights apply to the left sample", "proofs/memory/profile-tags.h", "Spec.Profile", "(b) * (part)", "(a) * (part)"],
    ["the directory for known tags starts with channel number two", "proofs/Spec/Profile.lean", "Spec.Profile", "[0, 3, 1, 4, 2, 5]", "[1, 3, 0, 4, 2, 5]"],
    ["the last known tag is omitted from the search", "proofs/Spec/Profile.lean", "Spec.Profile", "∃ i < 21, profileTag", "∃ i < 20, profileTag"],
    ["the upper endpoint is always needed at white", "proofs/Spec/Profile.lean", "Spec.Profile", "pos % 255 ≠ 0 → pos / 255 + 1", "pos % 255 = 0 → pos / 255 + 1"],
    ["one byte of a table entry can hold a complete value", "proofs/Spec/Profile.lean", "Spec.Profile", "(pos + 12 + 2 * i) 2).toOption", "(pos + 12 + 2 * i) 1).toOption"],
    ["the computed right sample is taken a word too late", "proofs/Spec/Profile.lean", "Spec.Profile", "else word file pos (i + 1)", "else word file pos (i + 2)"],
    ["the final light sample is missing", "proofs/memory/profile-tags.h", "Spec.Profile", "#define PROFILE_SAMPLES 256u", "#define PROFILE_SAMPLES 255u"],
    ["the curve lookup uses the primary instead", "proofs/Spec/Profile.lean", "Spec.Profile", "part entries (c ++ \"TRC\")", "part entries (c ++ \"XYZ\")"],
    ["a signature is read as a size", "proofs/Spec/Profile.lean", "Spec.Profile", "(big file (off + 8) 4).toOption", "(big file off 4).toOption"],
    ["a display profile is omitted from the accepted kinds", "proofs/Spec/Profile.lean", "Spec.Profile", "[\"mntr\", \"scnr\", \"spac\"].any (hasAt file 12 <| ascii ·) &&", "[\"scnr\", \"spac\"].any (hasAt file 12 <| ascii ·) &&"],
    ["the tag list ignores overlaps with the end of the file", "proofs/Spec/Profile.lean", "Spec.Profile", "pos + size ≤ file.size", "pos ≤ file.size"],
    ["duplicate names are checked using offsets instead", "proofs/Spec/Profile.lean", "Spec.Profile", "(entries.map (·.1)).Nodup &&", "(entries.map (·.2.1)).Nodup &&"],
    ["the lower bound is tested against the next sample", "proofs/Spec/Profile.lean", "Spec.Profile", "least ≥ srgbLight (v - 1)", "least ≥ srgbLight (v + 1)"],
    ["form three gives a second nonzero offset", "proofs/Spec/Profile.lean", "Spec.Profile", "let f ← if form = 3 then some 0", "let f ← if form = 3 then some 1"],
    ["the power branch starts one step past its join", "proofs/Spec/Profile.lean", "Spec.Profile", "let y := if x ≥ d", "let y := if x > d"],
    ["form four reads the exponent as the slope", "proofs/Spec/Profile.lean", "Spec.Profile", "let c ← number 3", "let c ← number 0"],
    ["a table no longer needs a second word at nonzero weight", "proofs/Spec/Profile.lean", "Spec.Profile", "if part' = 0 then some a", "if part' = 1 then some a"],
    ["a color curve is read from one byte beyond its tag", "proofs/Spec/Profile.lean", "Spec.Profile", "curveLights file pos size\n\ndef agrees", "curveLights file (pos + 1) size\n\ndef agrees"],
];
