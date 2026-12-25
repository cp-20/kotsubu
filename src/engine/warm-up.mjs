// V8 compiles a Wasm function when it first runs, and optimizes it once it
// has run for a while. So these pictures have to reach the code of common
// conversions, and they have to be large enough for the inner loops. All of
// them are made here. Our own encoders write the files that are read again.

// A BMP file like a photo: smooth areas, edges and texture. Each pixel is one
// number with 8 bits for each color, and no sum exceeds them.
function photo(width, height, texture) {
    const file = new Uint8Array(56 + 4 * width * height), header = new DataView(file.buffer);
    header.setUint16(0, 0x424d);
    for (const [at, value] of [[2, file.length], [10, 56], [14, 40], [18, width], [22, height], [26, 0x200001]])
        header.setUint32(at, value, true);
    const pixels = new Uint32Array(file.buffer, 56);
    const wave = (n, colors) => Math.round(50 + 50 * Math.sin(n / 40)) * colors;
    const across = Uint32Array.from({ length: width }, (_, x) => wave(x, 0x10100) + wave(x + 90, 1));
    for (let y = 0, i = 0, random = 1; y < height; y++) {
        const down = wave(y, 0x101) + wave(y + 60, 0x10000);
        for (let x = 0; x < width; x++) {
            random = Math.imul(random, 69069) + 1;
            const shape = (x & 96) === 96 && y & 64 ? 0x203040 : 0;
            pixels[i++] = across[x] + down + (random >>> 8 & texture) ^ shape;
        }
    }
    return file;
}

const text = new TextEncoder();
const emoji = text.encode(`<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 36 36"><path fill="#FFCC4D" d="M36 18c0 9.941-8.059 18-18 18S0 27.941 0 18 8.059 0 18 0s18 8.059 18 18"/><ellipse fill="#664500" cx="12" cy="13.5" rx="2.5" ry="3.5"/><path fill="#664500" d="M18 22c-3.6 0-6-.4-9-1-.7-.1-2 0-2 2 0 4 4.6 9 11 9s11-5 11-9c0-2-1.3-2.1-2-2-3 .6-5.4 1-9 1z"/></svg>`);
// Everything that is common in other drawings
const shapes = (width, height, paper) => text.encode(`<?xml version="1.0"?><svg xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" viewBox="0 0 48 48" width="${width}" height="${height}"><title>a</title><defs><linearGradient id="a" x1="0" y1="0" x2="1" y2="1"><stop offset="0" stop-color="#08f"/><stop offset="1" stop-color="#fff" stop-opacity=".4"/></linearGradient><radialGradient id="b" cx="24" cy="24" r="20" gradientUnits="userSpaceOnUse"><stop offset=".2" stop-color="red"/><stop offset="1" style="stop-color:#ff0"/></radialGradient><clipPath id="c"><circle cx="24" cy="24" r="20"/></clipPath><path id="d" d="M4 40q8-8 16 0t16 0"/></defs>${paper}<g clip-path="url(#c)" transform="rotate(9 24 24)"><path fill="url(#a)" d="M0 0h48v48H0z"/><circle fill="url(#b)" cx="20" cy="18" r="12"/></g><g style="fill:none;stroke:#024;stroke-width:3" stroke-linecap="round" opacity=".8"><use xlink:href="#d"/><path d="M8 30 20 12C24 6 30 9 34 20A9 7 0 0 1 40 32" stroke-dasharray="6 3" stroke-linejoin="round"/></g><rect x="30" y="4" width="14" height="9" rx="3" fill="#0a5" fill-rule="evenodd"/><polygon points="4,4 12,4 8,11"/></svg>`);

// A GIF animation of a circle that moves, over a picture or over nothing. Its
// codes of 9 bits are only literals, and the table begins anew before it needs
// longer ones.
function animation(size, frames, clear) {
    const file = [71, 73, 70, 56, 57, 97, size, 0, size, 0, 0xf7, 0, 0];
    for (let i = 0; i < 256; i++) file.push(i, 255 - i, i >> 1);
    file.push(33, 255, 11, ...text.encode("NETSCAPE2.0"), 3, 1, 0, 0, 0);
    for (let frame = 0; frame < frames; frame++) {
        file.push(33, 249, 4, clear ? 9 : 4, 5, 0, 255, 0, 44, 0, 0, 0, 0, size, 0, size, 0, 0, 8);
        const data = [];
        let bits = 0, count = 0;
        const put = code => {
            bits |= code << count;
            for (count += 9; count > 7; count -= 8, bits >>= 8) data.push(bits & 255);
        };
        for (let i = 0; i < size * size; i++) {
            if (i % 250 === 0) put(256);
            const x = i % size, y = Math.floor(i / size), u = x - size / 3 - 4 * frame, v = y - size / 2;
            put(9 * (u * u + v * v) < size * size ? 100 + (u >> 1) : clear ? 255 : x + y);
        }
        put(257);
        data.push(bits);
        for (let i = 0; i < data.length; i += 255) {
            const block = data.slice(i, i + 255);
            file.push(block.length, ...block);
        }
        file.push(0);
    }
    return Uint8Array.from([...file, 59]);
}

export async function warmUp(convert) {
    const make = async (input, options) => (await convert(input, options)).data;
    const large = photo(528, 384, 0x0f0f0f), small = photo(256, 192, 0x070707);
    const baseline = await make(large, { format: "baseline-jpeg" });
    const drawing = shapes(256, 256, ""), paper = `<path fill="#fff" d="M-48 0h144v48H-48z"/>`;
    const files = [
        [await make(large, { format: "jpeg" }), 180], [baseline, 180], [baseline, 60],
        [await make(large, { quality: 80 }), 180],
        [await make(small, { quality: 100 }), 90],
        [await make(small, { format: "png" }), 90],
        [await make(drawing, { format: "png" }), 90],
        [await make(shapes(528, 264, paper), { format: "png" }), 180],
        [await make(shapes(128, 128, paper), { quality: 100 }), 90],
        [emoji, 128], [drawing, 128],
        [animation(40, 5, false), 32], [animation(40, 5, true), 32],
    ];
    for (const [file, width] of files) await convert(file, { width, quality: 80 });
}
