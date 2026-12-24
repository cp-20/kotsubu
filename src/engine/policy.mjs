export const mime = {
    png: "image/png", jpeg: "image/jpeg", gif: "image/gif", webp: "image/webp",
    avif: "image/avif", heic: "image/heic", bmp: "image/bmp", tiff: "image/tiff",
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

export function identify(bytes) {
    if (bytes.length < 2) return;
    const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
    const first = view.getUint16(0);
    if (first === 0x424d) return "bmp";
    if (first === 0xffd8 && bytes[2] === 0xff) return "jpeg";
    if (bytes.length < 4) return;
    const head = view.getUint32(0);
    if (head === 0x89504e47 && bytes.length >= 8 && view.getUint32(4) === 0x0d0a1a0a) return "png";
    if (head === 0x47494638 && (bytes[4] === 0x37 || bytes[4] === 0x39) && bytes[5] === 0x61) return "gif";
    if (head === 0x52494646 && bytes.length >= 12 && view.getUint32(8) === 0x57454250) return "webp";
    if (head === 0x49492a00 || head === 0x4d4d002a || head === 0x49492b00 || head === 0x4d4d002b)
        return "tiff";
    if (bytes.length >= 16 && view.getUint32(4) === 0x66747970) {
        const end = Math.min(head, bytes.length, 4096);
        let heic = false;
        // ftyp major brand, minor version, compatible brands. A generic
        // mif1 major brand can also be used for AVIF.
        for (let i = 8; i + 4 <= end; i += 4) {
            if (i === 12) continue;
            const brand = view.getUint32(i);
            if (brand === 0x61766966 || brand === 0x61766973) return "avif";
            if ([0x68656963, 0x68656978, 0x68657663, 0x68657678, 0x6d696631].includes(brand)) heic = true;
        }
        if (heic) return "heic";
    }
    if (isSvg(bytes)) return "svg";
}
