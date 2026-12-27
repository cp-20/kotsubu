// V8 compiles a Wasm function when it first runs, and optimizes it once it
// has run for a while. So these pictures have to reach the code of common
// conversions, and they have to be large enough for the inner loops. All of
// them are made here, most of them by the conversions themselves.
//
// They should leave little garbage. V8 collects it after about 1 MB, and the
// request in which that happens has to wait. In Workers, whole numbers from 2^30
// on and fractions need memory of their own while V8 hasn't optimized a loop.

// A JPEG file whose blocks are noise, so that nobody has to encode it. With its
// codes, any bits mean something, as long as the last bit of each byte is 0:
// then no byte is 255, which would begin a marker.
function photo(width, height) {
    const file = new Uint8Array(200 + width * height / 6);
    // How many codes there are for each length, and what they mean
    const codes = (kind, counts, symbols) => [kind, 0, ...counts, ...Array(15 - counts.length).fill(0), ...symbols];
    const tables = [
        // The number of bits of the first level of a block
        ...codes(0, [3, 1, 1, 1, 1, 1, 1], [0, 2, 3, 1, 4, 5, 6, 7, 8]),
        // For the others, 16 times the zeros in front of it, and its number of bits. 0 ends a block.
        ...codes(16, [2, 3, 1, 1, 1, 1, 1], [1, 2, 0, 17, 3, 33, 18, 49, 4, 65]),
    ];
    const head = [
        255, 216, 255, 219, 0, 67, 0, ...Array(64).fill(6),
        255, 192, 0, 17, 8, height >> 8, height & 255, width >> 8, width & 255, 3, 1, 34, 0, 2, 17, 0, 3, 17, 0,
        255, 196, 0, 2 + tables.length, ...tables, 255, 218, 0, 12, 3, 1, 0, 2, 0, 3, 0, 0, 63, 0,
    ];
    file.set(head);
    for (let i = head.length, random = 1; i < file.length - 2; i++) {
        // A shift register, whose numbers stay below 2^30
        for (let k = 0; k < 7; k++) random = random >> 1 ^ -(random & 1) & 0x20000029;
        file[i] = random & 254;
    }
    file.set([255, 217], file.length - 2);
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
    const make = async (input, width, format, quality = 80) => (await convert(input, { width, format, quality })).data;
    const large = photo(528, 352), drawing = shapes(240, 240, ""), paper = `<path fill="#fff" d="M-48 0h144v48H-48z"/>`;
    // The request that starts a Worker comes right after this. So what most requests need comes first, and a few
    // times: other threads optimize it then, while the rest runs here. Repeating it at the end would only delay the
    // request. This is a photo that gets smaller, and an SVG file.
    for (let i = 0; i < 3; i++) await make(large, 180);
    for (let i = 0; i < 2; i++) await make(drawing, 128);
    // Each result here is also the input of another conversion. PNG with the areas and lines of a screenshot
    await make(await make(shapes(528, 264, paper), undefined, "png"), 180);
    // JPEG at an eighth of its size, which small pictures of large photos need
    await make(large, 60);
    // The palette of an icon as a PNG and as a lossless WebP file. The logo has few enough colors for both.
    await make(await make(await make(logo, 112, "png"), 112), 90);
    // Progressive JPEG, lossy WebP, PNG with noise, and lossless WebP with many colors
    await make(await make(large, 360, "jpeg"), 60);
    await make(await make(large, 360), 60);
    await make(await make(large, 90, "png"), 60, "png");
    await make(await make(shapes(128, 128, paper), undefined, "webp", 100), 48);
    // GIF, whose frames change everything or leave most of it as it is
    await make(animation(false), 56);
    await make(animation(true), 56);
    // Nearly every Worker reads the URL of its request. The first use of this class
    // takes 0.2 ms, which belongs to the start and not to that request.
    new URL("http://a/b").pathname;
}
