// Only call this after the compact parser has recognized static shapes,
// or on the sanitized XML from the general parser. General documents
// with selectors, resources, text or references must keep their markup.
const decoder = new TextDecoder(), encoder = new TextEncoder();
export function simpleVector(bytes, general = false) {
    if (bytes.length > 65536) return;
    const source = decoder.decode(bytes);
    if (/['&]|\sid\s*=/.test(source)) return;
    if (general && (!source.startsWith("<svg ") ||
        /[^\x09\x0a\x0d\x20-\x7e]|<(?!\/?(?:svg|path|rect|g|circle|ellipse)(?=[\s/>]))|\sxlink:/.test(source) ||
        /\s(?:style|class|href|[\w-]+:href)\s*=|url\s*\(/i.test(source) ||
        source.indexOf("<svg", 1) >= 0)) return;
    let compact = source
        .replace(/>\s+</g, "><")
        .replace(/ xmlns:xlink="http:\/\/www.w3.org\/1999\/xlink"| xml:space="preserve"/g, "")
        .replace(/\s+\/>/g, "/>")
        .replace(/ (fill|stroke)="#([0-9a-fA-F])\2([0-9a-fA-F])\3([0-9a-fA-F])\4"/g, ' $1="#$2$3$4"');
    // A flat list of explicitly painted children can inherit its most
    // frequent fill from the root. Skip any unpainted shape or group.
    const end = compact.indexOf(">");
    const root = compact.slice(0, end);
    const body = compact.slice(end + 1);
    if (!/\sfill\s*=/.test(root) && !body.includes("<g")) {
        const colors = new Map();
        let best = "", saving = 0;
        for (const match of body.matchAll(/<(?:path|rect|circle|ellipse)\s[^>]*>/g)) {
            const fill = match[0].match(/ fill="#[0-9a-fA-F]{3,6}"/)?.[0];
            if (!fill) {
                best = "";
                break;
            }
            const amount = (colors.get(fill) ?? -fill.length) + fill.length;
            colors.set(fill, amount);
            if (amount > saving) {
                saving = amount;
                best = fill;
            }
        }
        if (best) compact = root + best + ">" + body.replaceAll(best, "");
    }
    return compact.length < bytes.length ? encoder.encode(compact) : undefined;
}
