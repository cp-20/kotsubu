export const mime = {
    png: "image/png", jpeg: "image/jpeg", gif: "image/gif", webp: "image/webp",
    avif: "image/avif", bmp: "image/bmp", tiff: "image/tiff",
    svg: "image/svg+xml",
};

function has(bytes, i, text) {
    for (let k = 0; k < text.length; k++)
        if (bytes[i + k] !== text.charCodeAt(k)) return false;
    return true;
}
const isSpace = c => c === 32 || c === 10 || c === 13 || c === 9;

// The end of the name svg, which can have a prefix, or 0 for another one
function nameEnd(bytes, start) {
    let i = start;
    while (i < bytes.length && !isSpace(bytes[i]) && !has(bytes, i, "/") && !has(bytes, i, ">") && !has(bytes, i, "[")) i++;
    const right = i < bytes.length && has(bytes, i - 3, "svg") && (i - 3 === start || (i - 4 > start && has(bytes, i - 4, ":")));
    return right ? i : 0;
}

// Is svg the first element? In front of it, there can be declarations, comments
// and a document type, which may define entities. SVG inside of HTML, of a
// comment or of a processing instruction doesn't count. The actual reader parses
// XML. All letters that matter here have a single byte.
function isSvg(bytes) {
    const quote = 0x22, apostrophe = 0x27, less = 0x3c, more = 0x3e, open = 0x5b, close = 0x5d;
    // Are we in a document type, and there between the brackets around its definitions?
    let type = false, definitions = false;
    for (let i = has(bytes, 0, "\xef\xbb\xbf") ? 3 : 0; i < bytes.length; i++) {
        const c = bytes[i];
        if (c === less && has(bytes, i, "<!--")) {
            i += 6;
            while (i < bytes.length && (bytes[i] !== more || !has(bytes, i - 2, "--"))) i++;
        } else if (c === less && has(bytes, i, "<?")) {
            i += 3;
            while (i < bytes.length && (bytes[i] !== more || !has(bytes, i - 1, "?"))) i++;
        } else if (type) {
            if (c === quote || c === apostrophe) {
                i++;
                while (i < bytes.length && bytes[i] !== c) i++;
            }
            else if (c === open || c === close) definitions = c === open;
            else if (c === more) type = definitions;
        } else if (c === less && has(bytes, i, "<!DOCTYPE")) {
            i += 9;
            while (isSpace(bytes[i])) i++;
            i = nameEnd(bytes, i) - 1;
            if (i < 0) return false;
            type = true;
        } else if (!isSpace(c))
            return c === less && nameEnd(bytes, i + 1) > 0;
    }
    return false;
}

// Where a JPEG file starts: at FF D8, with another marker behind it. Every marker can have more
// bytes FF in front of it (T.81, B.1.1.2). Other files have no such place, and -1 instead.
export function jpegStart(bytes) {
    let i = 0;
    while (bytes[i] === 0xff) i++;
    return i && bytes[i] === 0xd8 && bytes[i + 1] === 0xff ? i - 1 : -1;
}

// AVIF files begin with a box that lists their brands: the major one, a version, and all
// others (ISO/IEC 14496-12, 4.2 and 4.3). One of them says how the pictures are compressed. HEIC files have that box, too.
function brand(view) {
    if (view.byteLength < 16 || view.getUint32(4) !== 0x66747970) return;
    // The size of a box can also have 64 bits behind its type. 0 means that it's the last one.
    const size = view.getUint32(0), start = size === 1 ? 16 : 8;
    const end = Math.min(size === 1 ? Number(view.getBigUint64(8)) : size || Infinity, view.byteLength);
    let kind;
    for (let i = start; i + 4 <= end; i += 4) if (i !== start + 4) switch (view.getUint32(i)) {
        case 0x61766966: case 0x61766973: return "avif"; // avif, avis
        // heic, heix, hevc, hevx, and mif1, which an AVIF file can have, too
        case 0x68656963: case 0x68656978: case 0x68657663: case 0x68657678: case 0x6d696631: kind = "heic";
    }
    return kind;
}

/** The format of a file by its first bytes. Nothing here reads HEIC files, but people should hear what it is: many phones make them. */
export function identify(bytes) {
    if (bytes.length < 2) return;
    const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
    if (view.getUint16(0) === 0x424d) return "bmp";
    if (jpegStart(bytes) >= 0) return "jpeg";
    if (bytes.length < 4) return;
    const head = view.getUint32(0);
    if (head === 0x89504e47 && bytes.length >= 8 && view.getUint32(4) === 0x0d0a1a0a) return "png";
    if (head === 0x47494638 && (bytes[4] === 0x37 || bytes[4] === 0x39) && bytes[5] === 0x61) return "gif";
    if (head === 0x52494646 && bytes.length >= 12 && view.getUint32(8) === 0x57454250) return "webp";
    if (head === 0x49492a00 || head === 0x4d4d002a || head === 0x49492b00 || head === 0x4d4d002b)
        return "tiff";
    return brand(view) ?? (isSvg(bytes) ? "svg" : undefined);
}
