// A tiny WebP file that a browser draws large, so that it looks blurred. It stands in the HTML while the picture itself is on its way.
import { options, runOf } from "../api.mjs";
import { convert } from "./core.mjs";

// The address may have this many characters in base64, which are three quarters of it in bytes. Whoever looks at 118 pictures next to those of
// plaiceholder, which take 430 characters, sees no kind of picture for which these are worse.
const start = "data:image/webp;base64,", most = Math.floor((260 - start.length) / 4) * 3;

// Files of lossy WebP with so few bytes lose the colors and have stripes. So these have no losses but few values, with one of these steps between two. What is
// left are smooth colors. A picture gets more pixels, up to the first number, if the steps stay fine.
const steps = [1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 20, 24, 28, 32, 40, 48, 64, 96, 128], fine = steps.indexOf(8), areas = [192, 140, 108];
// No side is longer. The reader makes a picture of this size, and the rest happens here.
const longest = 64;

const clamp = v => Math.max(0, Math.min(255, v));

// The photos of most phones have the colors of Display P3, and some files those of ITU-R BT.2020. A profile would make the address much longer, so these
// become sRGB. The numbers are those of ITU-T H.273 for the primary colors, see take_colors() in codec.c. Other profiles are rare, and only make colors a bit paler.
const wide = {
    12: [1.2249, -.2247, 0, -.042, 1.0419, 0, -.0197, -.0786, 1.0979],
    9: [1.6605, -.5876, -.0728, -.1246, 1.1329, -.0083, -.0182, -.1006, 1.1187],
};
const linear = v => v <= .04045 ? v / 12.92 : ((v + .055) / 1.055) ** 2.4, curved = v => v <= .0031308 ? 12.92 * v : 1.055 * v ** (1 / 2.4) - .055;
function narrowed(pixels, matrix) {
    for (let i = 0; i < pixels.length; i += 4) {
        const alpha = pixels[i + 3], c = [0, 1, 2].map(k => alpha && linear(clamp(pixels[i + k] / alpha) / 255));
        for (let k = 0; k < 3; k++) pixels[i + k] = 255 * alpha * curved(Math.max(0, Math.min(1, matrix[3 * k] * c[0] + matrix[3 * k + 1] * c[1] + matrix[3 * k + 2] * c[2])));
    }
}

/** Averages of colors, in which a pixel counts as much as one sees of it. Each row has red, green, blue and alpha, and the first three are multiplied by it. */
function shrink({ data, width, height }, w, h) {
    const across = Array.from({ length: height }, () => new Float64Array(4 * w)), result = new Float64Array(4 * w * h);
    const share = (i, n, from, add) => {
        for (let at = Math.floor(i * from / n); at < from && at * n < (i + 1) * from; at++) add(at, (Math.min(at + 1, (i + 1) * from / n) - Math.max(at, i * from / n)) * n / from);
    };
    for (let y = 0; y < height; y++) for (let x = 0; x < w; x++) share(x, w, width, (at, much) => {
        const i = 4 * (y * width + at), alpha = data[i + 3] / 255 * much;
        for (let c = 0; c < 3; c++) across[y][4 * x + c] += data[i + c] * alpha;
        across[y][4 * x + 3] += alpha;
    });
    for (let y = 0; y < h; y++) share(y, h, height, (at, much) => { for (let i = 0; i < 4 * w; i++) result[4 * w * y + i] += across[at][i] * much; });
    return result;
}

// Light, and how far red and blue are from green: each of the three has steps, and the color of a pixel can't leave its range.
function rounded(pixels, step) {
    const data = new Uint8Array(pixels.length), round = v => Math.round(v / step) * step;
    for (let i = 0; i < data.length; i += 4) {
        // Four values are enough for an edge that one sees blurred, and take far fewer bytes.
        const alpha = pixels[i + 3], shown = Math.round(3 * alpha);
        if (!shown) continue;
        const [red, green, blue] = pixels.subarray(i, i + 3).map(v => v / alpha), u = round(red - green), v = round(blue - green);
        const light = clamp(round(.3 * red + .6 * green + .1 * blue - .3 * u - .1 * v));
        data[i] = clamp(light + u), data[i + 1] = light, data[i + 2] = clamp(light + v), data[i + 3] = 85 * shown;
    }
    return data;
}

function average(pixels) {
    const sum = [0, 0, 0, 0];
    for (let i = 0; i < pixels.length; i++) sum[i % 4] += pixels[i];
    return "#" + sum.slice(0, 3).map(v => Math.round(v / (sum[3] || 1)).toString(16).padStart(2, "0")).join("");
}

// The bounds for the small picture that becomes the placeholder, in the shape of the result
function bounds({ width, height, place }) {
    if (!place) return { width: longest, height: longest };
    const share = longest / Math.max(width, height);
    return { width: Math.max(1, Math.round(width * share)), height: Math.max(1, Math.round(height * share)), place };
}

// `small` has the pixels, and `p` the options for WebP files without losses.
function draw(core, small, p) {
    const { width, height } = small, write = (w, h, step) => {
        const file = convert(core, rounded(pixels, step), "rgba", { ...p, width: 0, height: 0, place: undefined }, { width: w, height: h });
        if (file.status) throw new Error("No placeholder: " + file.status);
        return file.data;
    };
    let pixels, file;
    for (const area of areas) {
        const share = Math.min(1, Math.sqrt(area / (width * height))), [w, h] = [width, height].map(n => Math.round(n * share));
        pixels = shrink(small, w, h);
        if (small.colors?.length === 2 && wide[small.colors[0]]) narrowed(pixels, wide[small.colors[0]]);
        // More pixels only help with fine steps, so the first sizes give up early. The smallest step that fits is the best one.
        let low = 0, high = area === areas.at(-1) ? steps.length - 1 : fine;
        if (high === fine && (file = write(w, h, steps[high])).length > most) continue;
        while (low < high) {
            const middle = low + high >> 1, tried = write(w, h, steps[middle]);
            if (tried.length > most) low = middle + 1;
            else high = middle, file = tried;
        }
        if (!file || file.length > most) file = write(w, h, steps[high]);
        break;
    }
    return { dataURL: start + btoa(String.fromCharCode(...file)), color: average(pixels) };
}

// It's written as a WebP file, and without the option `frame`, it shows the first one.
const settings = ({ width, height, place, frame = 0 }) => ({ ...options({ format: "webp", lossless: true }), width, height, place, frame });

// `read` makes a picture with these options, `write` calls a function with the common module, and `sizeOf` tells the size of the whole result.
async function make(read, write, sizeOf, p) {
    // With the quality 100, pixels have a whole profile instead of numbers for their colors.
    const small = await read({ ...p, ...bounds(p), format: "rgba", quality: 80, pixels: true });
    return small.status ? small : { ...await write(({ core }) => draw(core, small, p)), ...sizeOf(small.originalWidth, small.originalHeight, p) };
}

/** The function placeholder() for what createKotsubu() gives. It isn't one of its methods, so that Workers without it don't have all of this. */
export const createPlaceholder = kotsubu => {
    const run = runOf(kotsubu);
    return (input, options) => run(input, options, "placeholder", { settings, make });
};
