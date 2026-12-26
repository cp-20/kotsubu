// Files of the High Efficiency Image File Format (ISO/IEC 23008-12) around pictures that x265 or libaom encoded
const bytes = (size, values) => Buffer.concat(values.map(v => {
    const all = Buffer.alloc(size);
    all.writeUIntBE(v, 0, size);
    return all;
}));
const u8 = (...values) => bytes(1, values), u16 = (...values) => bytes(2, values), u32 = (...values) => bytes(4, values);
const box = (type, ...parts) => {
    const data = Buffer.concat(parts);
    return Buffer.concat([u32(8 + data.length), Buffer.from(type), data]);
};
const full = (type, version, flags, ...parts) => box(type, u8(version), bytes(3, [flags]), ...parts);

// Properties of pictures. irot counts quarter turns counterclockwise. imir exchanges top and bottom (0), or left and right (1).
export const size = (w, h) => full("ispe", 0, 0, u32(w, h)), rotated = turns => box("irot", u8(turns)), mirrored = axis => box("imir", u8(axis));
// The clean aperture has offsets from the centre, in pixels.
export function cropped(w, h, x, y, width, height) {
    return box("clap", u32(width, 1, height, 1, (2 * x + width - w) >>> 0, 2, (2 * y + height - h) >>> 0, 2));
}
export const depth = (channels, bits) => full("pixi", 0, 0, u8(channels, ...Array(channels).fill(bits)));
export const colors = (primaries, transfer, matrix, wide) => box("colr", Buffer.from("nclx"), u16(primaries, transfer, matrix), u8(wide ? 128 : 0));
export const profile = data => box("colr", Buffer.from("prof"), data);
export const alpha = full("auxC", 0, 0, Buffer.from("urn:mpeg:mpegB:cicp:systems:auxiliary:alpha\0"));

// The first picture of a stream with start codes (H.265, Annex B): { data, decoder }, where the latter is the property that says how
// to decode it.
export function fromStream(stream, chroma, bits) {
    const units = stream.toString("latin1").split(/\0\0\x01/).slice(1).map(unit => Buffer.from(unit.replace(/\0+$/, ""), "latin1")), kind = unit => unit[0] >> 1 & 63;
    const sets = [32, 33, 34].map(k => units.filter(unit => kind(unit) === k).slice(0, 1)), slices = units.filter(unit => kind(unit) < 32);
    // The profile, constraints and level in hvcC have no emulation prevention bytes.
    const sps = sets[1][0], raw = sps.filter((v, i) => v !== 3 || sps[i - 1] !== 0 || sps[i - 2] !== 0);
    return {
        data: Buffer.concat(slices.flatMap(slice => [u32(slice.length), slice])),
        decoder: box("hvcC", u8(1), raw.subarray(3, 15), u16(0xf000), u8(0xfc, 0xfc | chroma, 0xf8 | bits - 8, 0xf8 | bits - 8), u16(0), u8(0x0f, sets.length),
            ...sets.flatMap(([set], i) => [u8(128 | 32 + i), u16(1, set.length), set])),
    };
}

// The same for a file with a single picture: its data, and the box that says how to decode it
export function fromAvif(file) {
    const at = file.indexOf("av1C") - 4, start = file.indexOf("mdat") + 4;
    return { data: file.subarray(start, start + file.readUInt32BE(start - 8) - 8), decoder: file.subarray(at, at + file.readUInt32BE(at)) };
}

// In sequences the display matrix belongs to each track, including the alpha track.
// The last row moves the turned picture back into the positive quadrant.
export function orientTracks(source, orientation) {
    const file = Buffer.from(source);
    const [a, b, c, d] = [[1, 0, 0, 1], [-1, 0, 0, 1], [-1, 0, 0, -1], [1, 0, 0, -1],
        [0, 1, 1, 0], [0, 1, -1, 0], [0, -1, -1, 0], [0, -1, 1, 0]][orientation - 1];
    // Files from ffmpeg and libavif have boxes with 32-bit sizes.
    function boxes(data, name) {
        const found = [];
        for (let pos = 0; pos < data.length;) {
            const size = data.readUInt32BE(pos);
            if (size < 8 || pos + size > data.length) throw new Error("Unexpected box size");
            if (data.toString("latin1", pos + 4, pos + 8) === name) found.push(data.subarray(pos + 8, pos + size));
            pos += size;
        }
        return found;
    }
    const headers = ["moov", "trak", "tkhd"].reduce((all, name) => all.flatMap(data => boxes(data, name)), [file]);
    if (!headers.length) throw new Error("Missing track header");
    for (const header of headers) {
        const at = header.length - 44, w = header.readUInt32BE(at + 36), h = header.readUInt32BE(at + 40);
        const x = a < 0 ? w : c < 0 ? h : 0, y = b < 0 ? w : d < 0 ? h : 0;
        header.set(u32(...[a, b, 0, c, d, 0].map(n => n << 16 >>> 0), x, y, 1 << 30), at);
    }
    return file;
}

// A picture made of tiles, which are all items that it refers to
export const grid = (rows, columns, w, h) => Buffer.concat([u8(0, 0, rows - 1, columns - 1), u16(w, h)]);

// A file with these items: { type, data, properties, uses: { dimg: [2, 3] }, hidden }. The first one is the picture, and has the number 1.
export function heif(items, brand) {
    const known = [], optional = ["ispe", "pixi", "colr", "auxC"];
    const chosen = items.map(({ properties = [] }) => properties.map(property => {
        let i = known.findIndex(other => other.equals(property));
        if (i < 0) i = known.push(property) - 1;
        return (optional.includes(property.toString("latin1", 4, 8)) ? 0 : 0x8000) + i + 1;
    }));
    const uses = items.flatMap(({ uses = {} }, i) => Object.entries(uses).map(([type, others]) => box(type, u16(i + 1, others.length, ...others))));
    const meta = start => {
        const places = items.map(({ data }, i) => {
            start += i && items[i - 1].data.length;
            return Buffer.concat([u16(i + 1, 0, 1), u32(start, data.length)]);
        });
        return full("meta", 0, 0, full("hdlr", 0, 0, u32(0), Buffer.from("pict"), u32(0, 0, 0), u8(0)), full("pitm", 0, 0, u16(1)), full("iloc", 0, 0, u8(0x44, 0), u16(items.length), ...places),
            full("iinf", 0, 0, u16(items.length), ...items.map(({ type, hidden }, i) => full("infe", 2, hidden ? 1 : 0, u16(i + 1, 0), Buffer.from(`${type}\0`)))),
            ...uses.length ? [full("iref", 0, 0, ...uses)] : [],
            box("iprp", box("ipco", ...known), full("ipma", 0, 1, u32(items.length), ...chosen.map((list, i) => Buffer.concat([u16(i + 1), u8(list.length), u16(...list)])))));
    };
    // Main 10 and the range extensions need the heix brand.
    if (known.some(p => p.toString("latin1", 4, 8) === "hvcC" && [2, 4].includes(p[9] & 31))) brand = "heix";
    const head = box("ftyp", Buffer.from(`${brand}\0\0\0\0mif1${brand}${brand === "avif" ? "miaf" : ""}`));
    return Buffer.concat([head, meta(head.length + meta(0).length + 8), box("mdat", ...items.map(({ data }) => data))]);
}
