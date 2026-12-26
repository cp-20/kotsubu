const decoder = new TextDecoder(), encoder = new TextEncoder();

// Make a cleaned SVG file shorter if it only consists of shapes. Anything that
// could depend on names, styles, texts or other files stays as it is. Returns
// undefined if there is nothing to gain.
export function shorterVector(bytes) {
    if (bytes.length > 65536) return;
    const source = decoder.decode(bytes);
    if (/['&]|[^\n\x20-\x7e]|<(?!\/?(?:svg|path|rect|g|circle|ellipse)[ />])|<svg.*<svg/s.test(source) ||
        / (?:id|style|class|[\w-]*:?href)=|url\s*\(/i.test(source)) return;
    let compact = source
        .replace(/>\s+</g, "><")
        .replace(/ xmlns:xlink="http:\/\/www.w3.org\/1999\/xlink"| xml:space="preserve"/g, "")
        .replace(/ (fill|stroke)="#([0-9a-f])\2([0-9a-f])\3([0-9a-f])\4"/gi, ' $1="#$2$3$4"');
    // If all shapes have their own color, they can get the most frequent one
    // from the root element instead.
    // A value can contain ">", but never "<". Here the tags are adjacent.
    const end = compact.indexOf("><"), root = compact.slice(0, end), body = compact.slice(end + 1);
    if (end >= 0 && !/ fill=/.test(root) && !body.includes("<g")) {
        const colors = new Map();
        let best = "", saving = 0;
        for (const [shape] of body.matchAll(/<\w[^<]*/g)) {
            const fill = shape.match(/ fill="#[0-9a-f]{3,6}"/i)?.[0];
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
