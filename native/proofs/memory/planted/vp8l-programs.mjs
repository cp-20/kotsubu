// Mistakes in the program which says what the symbols of a lossless WebP picture mean, with the module of Lean that has to refuse each one: see ../planted.mjs
const steps = "proofs/memory/vp8l-steps.h", module = "Spec.Vp8lSteps";
const colors = "proofs/Spec/Vp8lReplaced.lean", replaced = "Spec.Vp8lReplaced";

export default [
    ["a number has too few extra bits", steps, module, "(number - 2) >> 1", "(number - 3) >> 1"],
    ["odd and even numbers have each other's values", steps, module, "((2 + (number & 1)) << extra)", "((3 - (number & 1)) << extra)"],
    ["red and blue have each other's place", steps, module, "steps.color |= symbol << 16;", "steps.color |= symbol << 8;"],
    ["the next codeword begins at the extra bits of a length", steps, module, "\t\tsteps.at += steps_extra(symbol % 256);\n", ""],
    ["far distances are one pixel too large", steps, module, "number > 120 ? number - 120", "number > 120 ? number - 119"],
    ["a copy ends one pixel early", steps, module, "if (steps.copied == steps.count)", "if (steps.copied + 1 == steps.count)"],
    ["a row has one pixel more", steps, module, "if (steps.x == steps.w)", "if (steps.x > steps.w)"],
    ["the cache takes another place", steps, module, "0x1e35a7bdu", "0x1e35a7bbu"],
    ["a copy that ends with the picture is wrong", steps, module, "steps.done + steps.count > steps.all", "steps.done + steps.count >= steps.all"],
    ["a copy from the first pixel is wrong", steps, module, "steps.distance > steps.done", "steps.distance >= steps.done"],
    // Putting green values in the codes must preserve both the path through the tree and the lengths of copies.
    ["a bit of one takes the branch for zero in a table of colors", colors, replaced, "(replaced by_ one)", "(replaced by_ zero)"],
    ["the first length of a copy becomes a green value", colors, replaced, "if s < 256 then level s else s", "if s < 257 then level s else s"],
];
