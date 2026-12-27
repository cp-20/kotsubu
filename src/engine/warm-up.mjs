// V8 compiles a Wasm function when it first runs, and optimizes it once it
// has run for a while. So these pictures have to reach the code of common
// conversions, and they have to be large enough for the inner loops. All of
// them are made here. Our own encoders write the files that are read again.
//
// They should leave little garbage. V8 collects it after about 1 MB, and the
// request in which that happens has to wait. In Workers, whole numbers from 2^30
// on and fractions need memory of their own while V8 hasn't optimized a loop.

// 264 × 64 pixels like a photo: smooth areas, edges and texture. Each pixel is
// one number with 8 bits for each color, and no sum exceeds them.
function photoPixels() {
    const pixels = new Uint32Array(264 * 64), across = new Uint32Array(264);
    const wave = (n, colors) => Math.round(50 + 50 * Math.sin(n / 40)) * colors;
    for (let x = 0; x < 264; x++) across[x] = wave(x, 0x10100) + wave(x + 90, 1);
    for (let y = 0, i = 0, random = 1; y < 64; y++) {
        const down = wave(y, 0x101) + wave(y + 60, 0x10000);
        for (let x = 0; x < 264; x++) {
            // A shift register, whose numbers stay below 2^30
            random = random >> 1 ^ -(random & 1) & 0x20000029;
            const shape = (x & 96) === 96 && y & 32 ? 0x203040 : 0;
            pixels[i++] = across[x] + down + (random >>> 8 & 0x0f0f0f) ^ shape;
        }
    }
    return pixels;
}

// A BMP file that repeats these pixels, which takes less time than making more
function photo(width, height, pixels) {
    const file = new Uint8Array(56 + 4 * width * height), header = new DataView(file.buffer);
    header.setUint16(0, 0x424d);
    for (const [at, value] of [[2, file.length], [10, 56], [14, 40], [18, width], [22, height], [26, 0x200001]])
        header.setUint32(at, value, true);
    const target = new Uint32Array(file.buffer, 56);
    for (let y = 0; y < 64; y++) {
        const row = pixels.subarray(264 * y, 264 * y + Math.min(264, width));
        for (let x = 0; x < width; x += 264) target.set(row, width * y + x);
    }
    for (let y = 64; y < height; y += 64)
        target.copyWithin(width * y, 0, width * Math.min(64, height - y));
    return file;
}

const text = new TextEncoder();
const logo = text.encode(`<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 64 64"><rect x="2" y="2" width="60" height="60" rx="16" fill="#38d"/><path d="M14 27h10l5 9 11-18h11L29 51z" fill="#fff"/></svg>`);
// Everything that is common in other drawings
const shapes = (width, height, paper) => text.encode(`<?xml version="1.0"?><svg xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" viewBox="0 0 48 48" width="${width}" height="${height}"><title>a</title><defs><linearGradient id="a" x1="0" y1="0" x2="1" y2="1"><stop offset="0" stop-color="#08f"/><stop offset="1" stop-color="#fff" stop-opacity=".4"/></linearGradient><radialGradient id="b" cx="24" cy="24" r="20" gradientUnits="userSpaceOnUse"><stop offset=".2" stop-color="red"/><stop offset="1" style="stop-color:#ff0"/></radialGradient><clipPath id="c"><circle cx="24" cy="24" r="20"/></clipPath><path id="d" d="M4 40q8-8 16 0t16 0"/></defs>${paper}<g clip-path="url(#c)" transform="rotate(9 24 24)"><path fill="url(#a)" d="M0 0h48v48H0z"/><circle fill="url(#b)" cx="20" cy="18" r="12"/></g><g style="fill:none;stroke:#024;stroke-width:3" stroke-linecap="round" opacity=".8"><use xlink:href="#d"/><path d="M8 30 20 12C24 6 30 9 34 20A9 7 0 0 1 40 32" stroke-dasharray="6 3" stroke-linejoin="round"/></g><rect x="30" y="4" width="14" height="9" rx="3" fill="#0a5" fill-rule="evenodd"/><polygon points="4,4 12,4 8,11"/></svg>`);

// Each GIF row starts with a clear code and has 63 pixels. Its 64 codes
// of 9 bits fill exactly 72 bytes, so the row is a block of its own.
function gifRow(first) {
    const block = new Uint8Array(73);
    block[0] = 72;
    for (let i = 0; i < 64; i++) {
        const code = i === 0 ? 256 : first === 255 ? 255 : first + i;
        const byte = 1 + (i * 9 >> 3), shift = i & 7;
        block[byte] |= code << shift;
        block[byte + 1] |= code >> (8 - shift);
    }
    return block;
}

// Two stripes move over a gradient or over nothing. The gap between
// them lets the WebP writer use a mask for the unchanged squares.
function animation(clear) {
    const height = 48, frames = 3, stripe = gifRow(128), background = gifRow(clear ? 255 : 0);
    const file = new Uint8Array(1024 + frames * (32 + height * stripe.length));
    let at = 0;
    function add(bytes) {
        file.set(bytes, at);
        at += bytes.length;
    }
    add([71, 73, 70, 56, 57, 97, 63, 0, height, 0, 0xf7, 0, 0]);
    for (let i = 0; i < 256; i++) {
        file[at++] = i;
        file[at++] = 255 - i;
        file[at++] = i >> 1;
    }
    add([33, 255, 11, ...text.encode("NETSCAPE2.0"), 3, 1, 0, 0, 0]);
    for (let frame = 0; frame < frames; frame++) {
        add([33, 249, 4, clear ? 9 : 4, 5, 0, 255, 0, 44, 0, 0, 0, 0, 63, 0, height, 0, 0, 8]);
        for (let y = 0; y < height; y++) {
            const d = y - 2 * frame;
            add(d >= 0 && d % 36 < 3 ? stripe : background);
        }
        add([2, 1, 1, 0]); // End code 257, then the end of the blocks
    }
    file[at++] = 59;
    return file.subarray(0, at);
}

export async function warmUp(convert) {
    const make = async (input, options) => (await convert(input, options)).data;
    const pixels = photoPixels(), large = photo(528, 352, pixels), small = photo(224, 168, pixels);
    const baseline = await make(large, { format: "baseline-jpeg" });
    const drawing = shapes(240, 240, ""), paper = `<path fill="#fff" d="M-48 0h144v48H-48z"/>`;
    const screen = await make(shapes(528, 264, paper), { format: "png" });
    // The logo has few enough colors for a PNG palette and, at the
    // default quality, for a lossless WebP file with a palette too.
    const icon = await make(logo, { width: 224, format: "png" });
    const files = [
        // Progressive JPEG, and a photo as a PNG file
        [await make(large, { format: "jpeg" }), 180, "png"],
        // JPEG at a half and at an eighth of its size, which most photos need
        [baseline, 180], [baseline, 60],
        // Lossy WebP
        [await make(large, { quality: 80 }), 180],
        // PNG with noise, and with the areas and lines of a screenshot
        [await make(small, { format: "png" }), 90],
        [screen, 180],
        // Lossless WebP: many colors, and the palette of an icon
        [await make(shapes(128, 128, paper), { quality: 100 }), 90],
        [await make(icon), 90],
        [drawing, 128],
        // GIF, whose frames change everything or leave most of it as it is
        [animation(false), 56], [animation(true), 56],
    ];
    // V8 only optimizes a function after it has run for a while. For the code
    // that takes the most time in common requests, one run isn't enough: that
    // for JPEG files, for opaque pictures that get smaller, and for SVG files.
    files.push([drawing, 128], [baseline, 180]);
    for (let i = 0; i < 3; i++) files.push([baseline, 60], [screen, 180]);
    for (const [file, width, format] of files) await convert(file, { width, quality: 80, format });
    // Nearly every Worker reads the URL of its request. The first use of this class
    // takes 0.2 ms, which belongs to the start and not to that request.
    new URL("http://a/b").pathname;
}
