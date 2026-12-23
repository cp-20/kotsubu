export const mime = {
    png: "image/png", jpeg: "image/jpeg", gif: "image/gif", webp: "image/webp",
    avif: "image/avif", heic: "image/heic", bmp: "image/bmp", tiff: "image/tiff",
    svg: "image/svg+xml",
};

// What can be in front of the first element: declarations, comments and a
// document type, which may define entities. Do not match SVG inside of HTML,
// of a comment or of a processing instruction. The actual reader parses XML.
// There is only one way to match a text, so this takes linear time.
const decoder = new TextDecoder();
const quoted = `"[^"]*"|'[^']*'`, comment = "<!--(?:[^-]|-(?!->))*-->";
const definitions = `\\[(?:${comment}|${quoted}|<(?!!--)|[^"'<\\]])*\\]`;
const prologue = new RegExp(`\\s+|<\\?(?:[^?]|\\?(?!>))*\\?>|${comment}|` +
    `<!DOCTYPE\\s+(?:[\\w.-]+:)?svg(?=[\\s>[])(?:[^"'[>]|${quoted})*(?:${definitions}\\s*)?>`, "y");
const root = /<(?:[\w.-]+:)?svg(?=[\s/>])/y;
function isSvg(data) {
    const text = decoder.decode(data.subarray(0, 65536));
    prologue.lastIndex = 0;
    do root.lastIndex = prologue.lastIndex;
    while (prologue.test(text));
    return root.test(text);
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
