// Files of the sizes that people have: does our package show what other decoders see? The other tests here have small pictures, which never get into the ways for
// large ones: several places of a scan at once, coefficients that are kept for later, rows in parts, and squares that are read at a smaller size.
//
// The pictures are like photos, screens, drawings and pages (test/properties/shots.mjs). libjpeg writes them with any factors, restart markers and scans, and sharp and ffmpeg in other
// formats. A reduced one has to have the same light everywhere. SEARCH=1500 SEED=7 searches longer, with other files.
import sharp from "sharp";
import { convert } from "../../../dist/node.mjs";
import { close } from "../../../test/properties/properties.mjs";
import { exifOf, readPng } from "../../../test/properties/png.mjs";
import { seen, turned } from "../../../test/properties/pictures.mjs";
import { lightWrong, looks, rawOf, shot, sidesFor } from "../../../test/properties/shots.mjs";
import * as libjpeg from "./libjpeg.mjs";
import { check, encoded, ffmpeg, finish } from "./programs.mjs";
import { many, ownChance } from "./sources.mjs";
import { progressiveScans, random as scanChance, sequentialScans } from "./writers/jpeg.mjs";

const seed = Number(process.env.SEED ?? 1), seconds = Number(process.env.SEARCH ?? 40), only = process.env.ONLY || undefined;

/** The colors of three channels as samples for libjpeg */
const samplesOf = ({ w, h, data }, count) => count === 3 ? data : many(w * h * count, i => count === 1 ? data[3 * i] : i % 4 === 3 ? 255 - data[3 * (i >> 2)] : data[3 * Math.floor(i / 4) + i % 4]);

// Each writer gives { file, half, exact }: whether colors have fewer samples, and whether nothing gets lost.
const writers = {
    async libjpeg(random, picture) {
        const { one, often, between, some } = random, { w, h } = picture, space = one(["gray", "rgb", "ycc", "ycc", "ycc", "ycc", "ycc", "cmyk", "ycck"]), count = { gray: 1, cmyk: 4, ycck: 4 }[space] ?? 3, factors = many(count, () => [1, 1]);
        if (space === "ycc" || space === "ycck") {
            const chosen = one([[1, 1], [2, 2], [2, 2], [2, 1], [1, 2], [4, 1], [1, 4], [4, 2], [2, 4]]);
            if (space === "ycc" || chosen[0] * chosen[1] <= 4) for (const i of space === "ycc" ? [0] : [0, 3]) factors[i] = chosen;
        }
        scanChance.again(some(2 ** 32));
        const parts = { bits: 8, parts: factors.map(([across, down]) => ({ across, down })) }, scans = one([() => [], () => [], () => sequentialScans(parts), () => progressiveScans(parts, { most: 3 }).scans])();
        const restart = often(40) ? one([1, 2, 7, Math.ceil(w / 8 / factors[0][0]), between(1, 300)]) : 0;
        const file = libjpeg.encoded({ w, h, count, samples: samplesOf(picture, count) }, { bits: 8, space, quality: one([5, 40, 75, 85, 92, 97, 100]), factors, restart, optimize: often(40), scans });
        return { file, half: factors.some(([a, b]) => a * b > 1), uneven: factors.some(([a, b]) => a !== b), about: `${space} ${factors.join("; ")} restart ${restart} scans ${scans.length}`, cmyk: count === 4 };
    },
    async mjpeg({ one, between }, picture) {
        const layout = one(["yuvj420p", "yuvj422p", "yuvj444p"]);
        return { file: await encoded({ ...picture, rgb: picture.data }, "mjpeg", layout, "image2pipe", ["-q:v", String(between(1, 31)), "-huffman", one(["default", "optimal"])]), half: layout !== "yuvj444p", uneven: layout === "yuvj422p", about: layout };
    },
    async png({ one }, picture) {
        const layout = one(["rgb24", "rgb48be", "gray", "gray16be", "pal8", "monob", "rgba"]);
        return { file: await encoded({ ...picture, rgb: picture.data }, "png", layout, "image2pipe", ["-pred", one(["none", "sub", "up", "avg", "paeth", "mixed"]), "-compression_level", one(["0", "3", "9"])]), exact: !layout.includes("16") && !layout.includes("48"), about: layout };
    },
    async tiff({ one }, picture) {
        const layout = one(["rgb24", "gray", "rgb48le", "pal8"]);
        return { file: await encoded({ ...picture, rgb: picture.data }, "tiff", layout, "image2pipe", ["-compression_algo", one(["raw", "packbits", "lzw", "deflate"])]), exact: !layout.includes("48"), about: layout };
    },
    async bmp({ one }, picture) {
        const layout = one(["bgr24", "bgra", "rgb565le", "rgb555le", "pal8", "gray"]);
        return { file: await encoded({ ...picture, rgb: picture.data }, "bmp", layout), about: layout };
    },
    async webp({ one, between, some }, picture) {
        const lossless = some(3) === 0, file = await encoded({ ...picture, rgb: picture.data }, "libwebp", lossless ? "bgra" : "yuv420p", "webp", ["-lossless", String(+lossless), "-quality", String(between(0, 100)), "-compression_level", String(some(7)), "-preset", one(["none", "picture", "photo", "drawing", "text"])]);
        return { file, exact: file.includes("VP8L"), half: true, about: `lossless ${lossless}` };
    },
    async avif({ one, often }, picture) {
        const lossless = often(15), chromaSubsampling = one(["4:4:4", "4:2:0"]);
        return { file: await rawOf(picture).avif({ lossless, quality: one([30, 50, 80, 95]), effort: one([0, 2]), chromaSubsampling }).toBuffer(), half: true, about: `${chromaSubsampling} lossless ${lossless}` };
    },
};

/** The pixels that sharp finds */
async function wantedOf(file) {
    // sharp doesn't know BMP files.
    if (file[0] === 0x42) { const [{ w, h, pixels }] = await ffmpeg([file], "bmp_pipe").then(([all]) => all); return { w, h, pixels: new Uint32Array(Uint8Array.from(pixels).buffer) }; }
    const all = await sharp(file, { limitInputPixels: false }).toColourspace("srgb").ensureAlpha().raw().toBuffer({ resolveWithObject: true });
    return { w: all.info.width, h: all.info.height, pixels: new Uint32Array(all.data.buffer.slice(all.data.byteOffset, all.data.byteOffset + all.data.length)) };
}
/** Data with an orientation behind the first two bytes of a JPEG file */
function oriented(file, orientation, random) {
    const tags = Buffer.concat([Buffer.from("Exif\0\0"), exifOf(orientation, { little: random.often(50) })]), size = Buffer.alloc(2);
    size.writeUInt16BE(tags.length + 2);
    return Buffer.concat([file.subarray(0, 2), Buffer.of(255, 0xe1), size, tags, file.subarray(2)]);
}
async function shown(file, options) { const { frames: [frame] } = readPng(Buffer.from((await convert(file, { format: "png", ...options })).data)); return frame; }

const counts = {}, refused = {};
async function example(number) {
    const random = ownChance(seed, number), { one, often, some } = random, name = only ?? one(["libjpeg", "libjpeg", "libjpeg", "libjpeg", "mjpeg", "png", "tiff", "bmp", "webp", "avif"]), look = one(looks);
    const [w, h] = sidesFor(random, name === "avif" ? 1.5e5 : often(12) ? 2.3e6 : 3e5), picture = shot(random, look, w, h), made = await writers[name](random, picture), orientation = name.endsWith("jpeg") && often(25) ? 1 + some(8) : 1;
    const file = orientation > 1 ? oriented(made.file, orientation, random) : made.file, part = n => Math.max(1, one([n >> 1, n >> 2, n >> 3, 3 * n >> 2, 1 + some(n)])), title = `example ${number} of seed ${seed}: ${name}, ${look}, ${w} × ${h}, ${made.about}, orientation ${orientation}`;
    counts[name] = (counts[name] ?? 0) + 1;
    let step = "at full size";
    try {
        const own = await shown(file), kept = await wantedOf(made.file), wanted = turned(kept, orientation);
        if (own.w !== wanted.w || own.h !== wanted.h) throw new Error(`${own.w} × ${own.h} pixels instead of ${wanted.w} × ${wanted.h}`);
        // sharp repeats the colors of AVIF files instead of putting some between them, which changes edges.
        // Inks have no definition as light that programs share.
        const sure = !made.cmyk;
        if (made.exact) { const at = seen(own.pixels).findIndex((p, i) => p !== (wanted.pixels[i] < 0x1000000 ? 0 : wanted.pixels[i])); if (at >= 0) throw new Error(`the pixel (${at % own.w}, ${Math.floor(at / own.w)}) is ${own.pixels[at].toString(16)} instead of ${wanted.pixels[at].toString(16)}`); }
        else if (sure) close(own.pixels, wanted.pixels, own.w, !!made.half, "the picture", 0, { avif: 8, mjpeg: 4, libjpeg: 4 }[name]);
        const options = one([{ width: part(own.w) }, { height: part(own.h) }, { width: part(own.w), height: part(own.h) }]);
        step = `with ${JSON.stringify(options)}`;
        // The own picture is right by now. If only one side has fewer colors, choose_size() in native/jpeg-reader.c lets the resizer put some between them (`soft`). A reader makes inks smaller before it mixes them, so dark letters get lighter.
        const small = await shown(file, options), why = !(made.cmyk && (small.w * 2 <= own.w || small.h * 2 <= own.h)) && await lightWrong(small, own, sure && file[0] !== 0x42 ? made.file : Buffer.alloc(20), { orientation, half: made.half && !made.exact, soft: made.uneven });
        if (why) throw new Error(why);
        check(true, name);
    } catch (error) {
        // A limit of the package, which other tests know
        if (error.code === "LIMIT_EXCEEDED") return refused[name] = (refused[name] ?? 0) + 1;
        console.log(`${title}, ${step}: ${error.code ?? ""} ${error.message}`);
        check(false, `${name} ${step.slice(0, 4)}`, file);
    }
}

sharp.concurrency(1), sharp.cache(false);
const end = Date.now() + 1000 * seconds;
let number = Number(process.env.FROM ?? 0);
const last = process.env.COUNT ? number + Number(process.env.COUNT) : Infinity;
await Promise.all(many(process.env.COUNT ? 1 : 3, async () => { while (Date.now() < end && number < last) await example(number++); }));
console.log(`${number} files. ${Object.entries(counts).map(([name, n]) => `${name}: ${n}${refused[name] ? ` (${refused[name]} above a limit)` : ""}`).join(", ")}`);
finish();
