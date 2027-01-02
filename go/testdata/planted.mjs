// node go/testdata/planted.mjs TEST: does the comparison notice when a rule of the JavaScript package changes? TEST is the compiled test of
// this folder (go test -c). Each mistake is only in the process that makes the results to compare with, see plant.mjs.
import { execFile } from "node:child_process";
import { readFileSync } from "node:fs";
import { availableParallelism } from "node:os";
import { resolve } from "node:path";
import { pathToFileURL } from "node:url";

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
    ["pick.mjs", "frames / large.frames", "0", "how many frames are too many for AVIF"],
    ["pick.mjs", "before > 2 ** 28 ||", "", "how many pixels are too many for effort small"],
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
    ["optimizer.mjs", "quickly = 70_000", "quickly = 70_001", "JPEG files that are repacked after a conversion"],
    ["optimizer.mjs", "alone = 90_000", "alone = 89_999", "JPEG files that are only repacked"],
    ["optimizer.mjs", "effort === fast || ", "", "no repacking in a hurry"],
    ["optimizer.mjs", "most * room(p.ways)", "most", "large files with more time"],
    ["optimizer.mjs", "bytes.subarray(jpegStart(bytes)), p.ways", "bytes.subarray(jpegStart(bytes)), 0", "the effort for repacking"],
    ["options.mjs", `small: { effort: "small", cpuMs: Infinity }`, `small: { effort: "small", cpuMs: 10 }`, "no limit for the time with effort small"],
    ["options.mjs", `balanced: { effort: "balanced", cpuMs: Infinity }`, `balanced: { effort: "balanced", cpuMs: 10 }`, "no limit for the time with effort balanced"],
    ["options.mjs", `effort = "fast", lossless, _ }`, `effort = "balanced", lossless, _ }`, "the default effort"],
    ["options.mjs", "Math.round(10 * cpuMs)", "Math.floor(10 * cpuMs)", "how the time is rounded"],
    ["options.mjs", "place = 11", "place = 12", "the place of the time"],
    ["optimizer.mjs", "2 * best.data.length", "3 * best.data.length", "a new encoding that is much smaller"],
    ["optimizer.mjs", ` && p.format !== "baseline-jpeg"`, "", "baseline files"],
    ["optimizer.mjs", ` && shown("jpeg");`, ";", "repacking for somebody who can't show JPEG files"],
    ["optimizer.mjs", " && !p.width && !p.height", "", "a smaller picture without losses"],
    ["optimizer.mjs", "if (!shown(kind) || ", "if (", "an original that nobody can show"],
    ["optimizer.mjs", "if (p.moving && ", "if (false && ", "another format for animations"],
    ["optimizer.mjs", `= result.vector && shown("svg")`, "= result.vector", "drawings that nobody can show"],
    ["pick.mjs", "[80, 68, 76]", "[80, 68, 77]", "a quality for JPEG"],
    ["pick.mjs", "[80, 68, 76]", "[80, 69, 76]", "a quality for AVIF"],
    ["pick.mjs", `can("webp") ? "auto" : "avif"`, `"avif"`, "AVIF or WebP"],
    ["options.mjs", "avif: 69", "avif: 67", "the quality that is enough for AVIF"],
    ["optimizer.mjs", "raw.most && size > raw.most", "false", "a WebP file that is shorter than AVIF"],
    ["core.mjs", `p.format === "avif" && p.quality === 100`, "false", "exact pixels as AVIF"],
    ["pick.mjs", "Math.round(a[column]", "Math.floor(a[column]", "how such a quality is rounded"],
    ["pick.mjs", "p.quality === 100;", "false;", "format auto at quality 100"],
    ["pick.mjs", `can("png") ? "simple" : "jpeg"`, `"jpeg"`, "JPEG or PNG"],
    ["pick.mjs", "fewPixels = 30000", "fewPixels = 3000", "tiny animations"],
    ["pick.mjs", "enoughTime = 5;", "enoughTime = 50;", "animations that take too long as AVIF"],
    ["pick.mjs", "time(avif) > enoughTime * room", "time(avif) > enoughTime", "animations with more time"],
    ["pick.mjs", "time(webp) <= enoughTime * room", "time(webp) <= enoughTime", "animations that are late as WebP, too"],
    ["pick.mjs", "avif: [0.5, 6.3, 0.9]", "avif: [0.5, 2, 0.9]", "the time for a GIF file"],
    ["pick.mjs", "avif: [0, 4.5, 15]", "avif: [0, 4.5, 10]", "the time for other animations"],
    ["optimizer.mjs", `instead?.format === "webp"`, "instead", "the time if the other format is PNG"],
    ["optimizer.mjs", "if (instead && result.status === 413)", "if (false)", "an animation that is too large for AVIF"],
    ["sequence.mjs", "p.instead ? 1 : 0", "0", "transparent animations"],
    ["sequence.mjs", `kind === "gif" ? [] : v.HEAPU8.slice(start, start + length)`, "[]", "the color profile of an animation"],
    ["options.mjs", `webp: 80, jpeg: 75, "baseline`, `webp: 80, jpeg: 74, "baseline`, "the quality that is enough"],
    ["accept.mjs", "(\\.0*)?$/", "$/", "a weight of 0.0"],
    ["accept.mjs", ".toLowerCase()", "", "large letters in a header"],
    ["accept.mjs", `format === "webp" || common.has(format))`, "common.has(format))", "WebP without a header"],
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
    ["frame.mjs", "6 << (b[i] & 7)", "3 << (b[i] & 7)", "the length of a palette"],
    ["frame.mjs", "count++ <= index", "count++ < index", "the last frame that stays in a WebP file"],
    ["frame.mjs", "first ||= !data", "first = true", "a PNG file with a picture that isn't a frame"],
    ["frame.mjs", "view.getUint32(at + 8) > 1", "view.getUint32(at + 8) > 0", "a PNG file with one frame"],
    ["frame.mjs", "if (count < 2) return;\n    if (!end)", "if (!end)", "a GIF file with one frame"],
    ["sequence.mjs", "i < frames && i <= index", "i <= index", "a frame behind the last one"],
    ["optimizer.mjs", ` === "optimize" && !part`, ` === "optimize"`, "an animation in place of its frame"],
];

const test = resolve(process.argv[2]), folder = resolve(import.meta.dirname, ".."), hook = pathToFileURL(resolve(import.meta.dirname, "plant.mjs")).href;
const run = (...plant) => new Promise(done => {
    const env = { ...process.env, KOTSUBU_REFERENCE: "--rules --random=300", GOMAXPROCS: "1", PLANT: JSON.stringify(plant), NODE_OPTIONS: `${process.env.NODE_OPTIONS ?? ""} --import ${hook}` };
    execFile(test, ["-test.run", "SameAsJavaScript", "-test.v"], { cwd: folder, env, maxBuffer: 2 ** 28 }, (error, stdout) =>
        done({ right: !error, count: stdout.match(/(\d+) of them different/)?.[1] }));
});
if (!(await run()).right) throw new Error("There are differences without a mistake.");
let missed = 0;
const waiting = [...mistakes];
await Promise.all(Array.from({ length: availableParallelism() }, async () => {
    for (let next; next = waiting.shift();) {
        const [name, from, to, what] = next;
        if (readFileSync(resolve(folder, "../src/engine", name), "utf8").split(from).length !== 2) throw new Error(`${from} isn't there once in ${name}`);
        const { right, count } = await run(name, from, to);
        missed += right;
        console.log(`${right ? "MISSED " : "noticed"} ${String(count ?? "it stops").padStart(5)}  ${name}: ${what}`);
    }
}));
console.log(`${mistakes.length} mistakes, ${missed} of them not noticed`);
process.exitCode = missed ? 1 : 0;
