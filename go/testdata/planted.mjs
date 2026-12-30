// node go/testdata/planted.mjs TEST: does the comparison notice when a rule of the JavaScript package changes? TEST is the compiled test of
// this folder (go test -c). Each mistake is in the files of src/engine for a moment, so don't use them meanwhile.
import { spawnSync } from "node:child_process";
import { readFileSync, writeFileSync } from "node:fs";
import { resolve } from "node:path";

const mistakes = [
    ["policy.mjs", "return i && bytes[i] === 0xd8", "return i === 1 && bytes[i] === 0xd8", "one FF at the start of a JPEG file"],
    ["policy.mjs", "bytes[i + 1] === 0xff ? i - 1", "bytes[i + 1] === 0xff ? 0", "all bytes FF go to the reader"],
    ["policy.mjs", "|| bytes[4] === 0x39) &&", ") &&", "no GIF89a"],
    ["policy.mjs", "bytes.length >= 12 && ", "bytes.length >= 13 && ", "a longer WebP file"],
    ["policy.mjs", "|| head === 0x4d4d002b", "", "no large TIFF files with the other order"],
    ["policy.mjs", "i !== start + 4", "true", "the version of a brand"],
    ["policy.mjs", "case 0x6d696631: ", "", "mif1"],
    ["policy.mjs", ": size || Infinity", ": size", "a box without a size"],
    ["policy.mjs", "size === 1 ? 16 : 8", "8", "a box with a long size"],
    ["policy.mjs", `has(bytes, 0, "\\xef\\xbb\\xbf") ? 3 : 0`, "0", "the mark at the start of a text"],
    ["policy.mjs", "i += 6;", "i += 4;", "the shortest comment"],
    ["policy.mjs", "i += 3;", "i += 2;", "the shortest instruction"],
    ["policy.mjs", "(i - 4 > start && ", "(i - 4 >= start && ", "an empty prefix"],
    ["policy.mjs", "else if (c === more) type = definitions;", "else if (c === more) type = false;", "the end of a document type"],
    ["policy.mjs", ` && !has(bytes, i, "[")`, "", "brackets behind a name"],
    ["policy.mjs", "if (c === quote || c === apostrophe)", "if (c === quote)", "apostrophes"],
    ["geometry.mjs", "Math.floor(w * y / h)", "Math.round(w * y / h)", "another width"],
    ["geometry.mjs", "Math.max(1, Math.floor(h * x / w))", "Math.floor(h * x / w)", "no height"],
    ["geometry.mjs", "side <= bound ? side : bound", "bound", "bounds that make pictures larger"],
    ["geometry.mjs", "offer + 1 <= current", "offer <= current", "the winner of two files with the same size"],
    ["options.mjs", `"fast", "small"`, `"small", "fast"`, "the order of efforts"],
    ["options.mjs", `"simple", "fine"`, `"fine", "simple"`, "the order of colors"],
    ["options.mjs", `png: ["auto", true]`, `png: ["auto"]`, "lossless PNG files"],
    ["options.mjs", "shift += 2", "shift += 1", "the place of an option"],
    ["optimizer.mjs", "&& !p.careful) return", "&& false) return", "the careful way"],
    ["optimizer.mjs", "[409, 413].includes", "[409].includes", "a picture that is too large to convert"],
    ["optimizer.mjs", "[409, 413].includes", "[413].includes", "an animation that no JPEG file can hold"],
    ["optimizer.mjs", "if (result.safe && shown(\"svg\")) files.unshift(original);", "if (shown(\"svg\")) files.unshift(original);", "drawings that aren't safe"],
    ["optimizer.mjs", "files.unshift(original);", "files.push(original);", "the order of the files"],
    ["optimizer.mjs", "p.format === \"svg\" ? CLEAN : DRAW | CLEAN", "DRAW | CLEAN", "drawing when only an SVG file is wanted"],
    ["optimizer.mjs", "shorterVector(output.vector) ?? output.vector", "output.vector", "no shorter drawings"],
    ["vector.mjs", "> 65536", "> 32768", "the longest drawing"],
    ["vector.mjs", "/['&]|", "/[&]|", "apostrophes in drawings"],
    ["vector.mjs", "|circle|ellipse)[", "|circle)[", "ellipses"],
    ["vector.mjs", "|<svg.*<svg/s", "/s", "drawings in drawings"],
    ["vector.mjs", "(?:id|style|", "(?:style|", "names of shapes"],
    ["vector.mjs", `| xml:space="preserve"`, "", "the unused attribute for spaces"],
    ["vector.mjs", "(fill|stroke)", "(fill)", "short colors of lines"],
    ["vector.mjs", `([0-9a-f])\\4"/gi`, `([0-9a-f])\\4"/g`, "large digits"],
    ["vector.mjs", "!/ fill=/.test(root) && ", "", "a color that the root has"],
    ["vector.mjs", ` && !body.includes("<g")`, "", "groups"],
    ["vector.mjs", "amount > saving", "amount >= saving", "the first color of two"],
];

const test = resolve(process.argv[2]), folder = resolve(import.meta.dirname, ".."), run = () => {
    const { status, stdout } = spawnSync(test, ["-test.run", "SameAsJavaScript", "-test.v"], { cwd: folder, encoding: "utf8", env: { ...process.env, KOTSUBU_REFERENCE: "--rules --random=300" }, maxBuffer: 2 ** 28 });
    return { status, count: stdout.match(/(\d+) of them different/)?.[1] };
};
const right = run();
if (right.status !== 0) throw new Error("There are differences without a mistake.");
let missed = 0;
for (const [name, from, to, what] of mistakes) {
    const file = resolve(folder, "../src/engine", name), text = readFileSync(file, "utf8");
    if (text.split(from).length !== 2) throw new Error(`${from} isn't there once in ${name}`);
    let found;
    try {
        writeFileSync(file, text.replace(from, () => to));
        found = run();
    } finally {
        writeFileSync(file, text);
    }
    const noticed = found.status !== 0;
    missed += !noticed;
    console.log(`${noticed ? "noticed" : "MISSED "} ${String(found.count ?? "it stops").padStart(5)}  ${name}: ${what}`);
}
console.log(`${mistakes.length} mistakes, ${missed} of them not noticed`);
process.exitCode = missed ? 1 : 0;
