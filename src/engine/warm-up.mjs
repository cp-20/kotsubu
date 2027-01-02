import { identify } from "./policy.mjs";
import { icon, screenshot } from "./samples.mjs";

// V8 compiles a Wasm function when it first runs, and optimizes it once it
// has run for a while. So these pictures have to reach the code of common
// conversions, and they have to be large enough for the inner loops. Most of
// them are made here, or by the conversions themselves.
//
// They should leave little garbage. V8 collects it after about 1 MB, and the
// request in which that happens has to wait. In Workers, whole numbers from 2^30
// on and fractions need memory of their own while V8 hasn't optimized a loop.

// A JPEG file whose blocks are noise, so that nobody has to encode it. With its
// codes, any bits mean something, as long as the last bit of each byte is 0:
// then no byte is 255, which would begin a marker. Bytes after the last block of
// a scan mean nothing, so each scan has some more than it needs.
const noise = new Uint8Array(30976);
function photo(width, height, progressive) {
    // How many codes there are for each length, and what they mean
    const codes = (kind, counts, symbols) => [kind, 0, ...counts, ...Array(15 - counts.length).fill(0), ...symbols];
    const tables = [
        // The number of bits of the first level of a block
        ...codes(0, [3, 1, 1, 1, 1, 1, 1], [0, 2, 3, 1, 4, 5, 6, 7, 8]),
        // For the others, 16 times the zeros in front of it, and its number of bits. 0 ends a block.
        ...codes(16, [2, 3, 1, 1, 1, 1, 1], [1, 2, 0, 17, 3, 33, 18, 49, 4, 65]),
        // The same for scans with one more bit of each level. 16 ends two or three blocks.
        ...codes(17, [3, 1, 1, 1, 1, 1, 1], [1, 0, 17, 16, 33, 49, 65, 32, 81]),
    ];
    // A scan has the components, the first and the last level of a block, 16 times the bits that were there plus those that will follow, and the size
    const area = width * height, scans = progressive ? [
        [[1, 2, 3], 0, 0, 1, area / 80], [[1], 1, 63, 1, area / 16], [[2], 1, 63, 1, area / 64], [[3], 1, 63, 1, area / 64],
        [[1, 2, 3], 0, 0, 16, area / 320], [[1], 1, 63, 16, area / 40], [[2], 1, 63, 16, area / 150], [[3], 1, 63, 16, area / 150],
    ] : [[[1, 2, 3], 0, 63, 0, area / 6]];
    const file = new Uint8Array(400 + area / 6);
    let at = 0;
    const add = bytes => {
        file.set(bytes, at);
        at += bytes.length;
    };
    add([
        255, 216, 255, 219, 0, 67, 0, ...Array(64).fill(6),
        255, progressive ? 194 : 192, 0, 17, 8, height >> 8, height & 255, width >> 8, width & 255, 3, 1, 34, 0, 2, 17, 0, 3, 17, 0,
        255, 196, 0, 2 + tables.length, ...tables,
    ]);
    for (const [components, first, last, bits, size] of scans) {
        add([255, 218, 0, 6 + 2 * components.length, components.length, ...components.flatMap(id => [id, bits >> 4]), first, last, bits]);
        add(noise.subarray(0, size));
    }
    add([255, 217]);
    return file.subarray(0, at);
}

// Everything that is common in drawings
const drawing = '<?xml version="1.0"?><svg xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" viewBox="0 0 48 48" width="240" height="240"><title>a</title><defs><linearGradient id="a" x1="0" y1="0" x2="1" y2="1"><stop offset="0" stop-color="#08f"/><stop offset="1" stop-color="#fff" stop-opacity=".4"/></linearGradient><radialGradient id="b" cx="24" cy="24" r="20" gradientUnits="userSpaceOnUse"><stop offset=".2" stop-color="red"/><stop offset="1" style="stop-color:#ff0"/></radialGradient><clipPath id="c"><circle cx="24" cy="24" r="20"/></clipPath><path id="d" d="M4 40q8-8 16 0t16 0"/></defs><g clip-path="url(#c)" transform="rotate(9 24 24)"><path fill="url(#a)" d="M0 0h48v48H0z"/><circle fill="url(#b)" cx="20" cy="18" r="12"/></g><g style="fill:none;stroke:#024;stroke-width:3" stroke-linecap="round" opacity=".8"><use xlink:href="#d"/><path d="M8 30 20 12C24 6 30 9 34 20A9 7 0 0 1 40 32" stroke-dasharray="6 3" stroke-linejoin="round"/></g><rect x="30" y="4" width="14" height="9" rx="3" fill="#0a5" fill-rule="evenodd"/><polygon points="4,4 12,4 8,11"/></svg>';

// A block of a GIF file with 63 pixels: a clear code, and a code for each of
// them. These 64 codes of 9 bits fill exactly 72 bytes.
function gifBlock(pixel) {
    const block = new Uint8Array(73);
    block[0] = 72;
    for (let i = 0; i < 64; i++) {
        const code = i ? pixel(i - 1) : 256, byte = 1 + (i * 9 >> 3), shift = i & 7;
        block[byte] |= code << shift;
        block[byte + 1] |= code >> (8 - shift);
    }
    return block;
}

// A recording whose first frame is noise, because only one with losses is
// followed by what most recordings need. In the others, two parts move, and the
// gap between them lets the WebP writer use a mask for the unchanged squares.
// There are enough of them to be coded in groups. The last one has a palette of
// its own, as each frame of many recordings does.
function recording() {
    const height = 64, frames = 10, clear = gifBlock(() => 255), noise = [];
    let at = 0, random = 1;
    for (let i = 0; i < 13; i++) noise.push(gifBlock(x => {
        random = random >> 1 ^ -(random & 1) & 0x20000029;
        return 40 + x + (random & 31);
    }));
    const file = new Uint8Array(2048 + frames * (32 + 2 * height * clear.length));
    function add(bytes) {
        file.set(bytes, at);
        at += bytes.length;
    }
    add([71, 73, 70, 56, 57, 97, 126, 0, height, 0, 0xf7, 0, 0]);
    for (let i = 0; i < 256; i++) {
        file[at++] = i;
        file[at++] = 255 - i;
        file[at++] = i >> 1;
    }
    for (let frame = 0; frame < frames; frame++) {
        const last = frame === frames - 1;
        add([33, 249, 4, 5, 5, 0, 255, 0, 44, 0, 0, 0, 0, 126, 0, height, 0, last ? 0x87 : 0]);
        if (last) {
            file.copyWithin(at, 13, 13 + 768);
            file[at] = 9; // One other color is enough
            at += 768;
        }
        file[at++] = 8;
        for (let y = 0; y < height; y++) for (let part = 0; part < 2; part++) {
            const top = 2 * frame + (part === (frame & 1) ? 0 : 30), moves = y >= top && y < top + 16;
            add(frame && !moves ? clear : noise[(5 * part + y + 3 * frame) % 13]);
        }
        add([2, 1, 1, 0]); // End code 257, then the end of the blocks
    }
    file[at++] = 59;
    return file.subarray(0, at);
}

export async function warmUp(convert, { reads, writes, usual, format: wanted }) {
    // Without a part of kotsubu that a conversion needs, there is no result, and also none of the conversions that begin with it.
    const make = async (input, width, format = usual, quality = "auto") => input && reads.has(identify(input)) && writes.has(format)
        ? (await convert(input, { width, format, quality })).data : undefined;
    // Uint8Array.from() would leave a text and more for each letter.
    const file = base64 => {
        const text = atob(base64), bytes = new Uint8Array(text.length);
        for (let i = 0; i < bytes.length; i++) bytes[i] = text.charCodeAt(i);
        return bytes;
    };
    for (let i = 0, random = 1; i < noise.length; i++) {
        // A shift register, whose numbers stay below 2^30
        for (let k = 0; k < 7; k++) random = random >> 1 ^ -(random & 1) & 0x20000029;
        noise[i] = random & 254;
    }
    const large = photo(528, 352), svg = new TextEncoder().encode(drawing);
    // The request that starts a Worker comes right after this. So what most requests need comes first, and a few
    // times: other threads optimize it then, while the rest runs here. Repeating it at the end would only delay the
    // request. This is a photo that gets smaller, and an SVG file.
    for (let i = 0; i < 3; i++) await make(large, 180);
    for (let i = 0; i < 2; i++) await make(svg, 128);
    // V8 optimizes the large functions for recordings in the third round. Until then, the first one would run slow code.
    const screen = recording();
    for (let i = 0; i < 3 && usual === "webp"; i++) await make(screen, 90, undefined, 90);
    // PNG with the areas and lines of a screenshot
    await make(file(screenshot), 180);
    // JPEG at an eighth of its size, which small pictures of large photos need
    await make(large, 60);
    // The palette of an icon as a PNG and as a lossless WebP file
    await make(await make(await make(file(icon), 112, "png") ?? file(icon), 112), 90);
    await make(photo(360, 240, true), 60);
    await make(large, 90, "jpeg");
    // Lossy WebP, PNG with noise, and lossless WebP with many colors. Each result is also the input of another conversion.
    await make(await make(large, 360), 60);
    await make(await make(large, 90, "png"), 60, "png");
    await make(await make(large, 90, "webp", 100), 48);
    // Only on request, because this takes 6 ms more: photos as AVIF, with a module of its own. If AVIF is the usual format, all of the above did that.
    if ((wanted === "avif" || wanted === "auto") && usual !== "avif") for (let i = 0; i < 3; i++) await make(large, 180, "avif");
    // Nearly every Worker reads the URL of its request. The first use of this class
    // takes 0.2 ms, which belongs to the start and not to that request.
    new URL("http://a/b").pathname;
}
