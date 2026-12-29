// Numbers for the page and for the chart in README.md. Times are those of Cloudflare, by our estimate: measured time × factor.

/** What the page shows as one kind of picture, and the groups of pictures.json in it */
export const rows = [
    { id: "photos", name: "Photos", note: "JPEG, to 4 megapixels", kinds: ["photos", "photos-web", "web", "products", "faces"] },
    { id: "camera", name: "Camera photos", note: "JPEG, from 8 megapixels", kinds: ["large", "phone", "photos-phone"] },
    { id: "photos-webp", name: "WebP photos", note: "with losses", kinds: ["photos-webp", "webp"] },
    { id: "photos-avif", name: "AVIF photos", note: "about 0.8 megapixels", kinds: ["photos-avif"] },
    { id: "papers", name: "Scans and prints", note: "JPEG", kinds: ["scans", "documents", "comics"] },
    { id: "screens", name: "Screenshots", note: "mostly PNG", kinds: ["screens", "phones"] },
    { id: "screens-webp", name: "WebP screenshots", note: "lossless", kinds: ["screens-webp"] },
    { id: "graphics", name: "Charts and icons", note: "mostly PNG", kinds: ["charts", "banners", "stickers", "icons", "pixels"] },
    { id: "drawings", name: "Drawings", note: "SVG", kinds: ["drawings", "drawings-svg"] },
    { id: "recordings", name: "Screen recordings", note: "animated GIF", kinds: ["recordings"] },
    { id: "small", name: "Small animations", note: "GIF, WebP, APNG", kinds: ["small", "small-animations"] },
];

/** The file formats of the pictures, with what most of them show here */
export const formats = [
    { id: "jpeg", name: "JPEG", note: "photos" }, { id: "png", name: "PNG", note: "screenshots" }, { id: "webp", name: "WebP", note: "both" },
    { id: "avif", name: "AVIF", note: "photos" }, { id: "gif", name: "GIF", note: "recordings" }, { id: "svg", name: "SVG", note: "drawings" },
];

export const quantile = (values, p) => {
    const all = values.filter(Number.isFinite).sort((a, b) => a - b), at = (all.length - 1) * p, low = Math.floor(at);
    return all.length ? all[low] + (all[Math.ceil(at)] - all[low]) * (at - low) : NaN;
};
export const median = values => quantile(values, .5);

/** Every picture with its times on Cloudflare: { ...picture, k, o } in ms, or Infinity if the package refuses it */
export const timed = (data, size = "s360") => data.pictures.map(p => ({ ...p, ours: p[size]?.k, theirs: p[size]?.o, k: (p[size]?.k?.[0] ?? Infinity) * data.cloud.factor, o: (p[size]?.o?.[0] ?? Infinity) * data.cloud.factor }));
export const share = (all, who, ms) => all.filter(p => p[who] <= ms).length / all.length;

/** Animations have no score */
const looks = p => Number.isFinite(p.ours?.[2]) && Number.isFinite(p.theirs?.[2]);

/** One line of the comparison. A median only counts pictures that both packages convert. */
export function line(row, all) {
    const own = all.filter(p => row.kinds.includes(p.kind)), both = own.filter(p => p.ours && p.theirs), seen = both.filter(looks);
    if (!own.length) return;
    return {
        ...row, count: own.length, both: both.length, refused: { k: own.filter(p => !p.ours).length, o: own.filter(p => !p.theirs).length },
        time: { k: median(both.map(p => p.k)), o: median(both.map(p => p.o)) }, range: { k: [.1, .9].map(q => quantile(both.map(p => p.k), q)), o: [.1, .9].map(q => quantile(both.map(p => p.o), q)) },
        fits: { k: share(own, "k", 10), o: share(own, "o", 10) }, number: { k: own.filter(p => p.k <= 10).length, o: own.filter(p => p.o <= 10).length },
        size: both.length ? { k: median(both.map(p => p.ours[1])), o: median(both.map(p => p.theirs[1])) } : undefined,
        looks: seen.length ? { k: median(seen.map(p => p.ours[2])), o: median(seen.map(p => p.theirs[2])) } : undefined,
        memory: both.length ? { k: Math.max(...both.map(p => p.ours[3])), o: Math.max(...both.map(p => p.theirs[3])) } : undefined,
    };
}

/** What holds for the usual picture: medians of all pictures that both packages convert */
export function facts(all) {
    const both = all.filter(p => p.ours && p.theirs), seen = both.filter(looks), ratio = i => median(both.map(p => p.ours[i] / p.theirs[i]));
    return { time: { k: median(both.map(p => p.k)), o: median(both.map(p => p.o)) }, faster: median(both.map(p => p.o / p.k)), smaller: 1 - ratio(1), looks: { k: median(seen.map(p => p.ours[2])), o: median(seen.map(p => p.theirs[2])) }, less: 1 - ratio(3) };
}
export const percent = v => v > .99 && v < 1 ? "99%" : v > 0 && v < .01 ? "1%" : `${Math.round(100 * v)}%`;
export const ms = v => !Number.isFinite(v) ? "–" : v < 9.95 ? `${v.toFixed(1)} ms` : v < 999.5 ? `${Math.round(v)} ms` : `${(v / 1000).toFixed(1)} s`;
export const size = n => n < 1e6 ? `${Math.round(n / 1000)} KB` : n < 1e9 ? `${n < 1e7 ? (n / 1e6).toFixed(1) : Math.round(n / 1e6)} MB` : `${(n / 1e9).toFixed(1)} GB`;
export const times = v => v < 10 ? v.toFixed(1).replace(".0", "") : String(Math.round(v));
