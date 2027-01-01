// The option `frame`: one picture of an animation as a file of its own, so that nobody reads what comes later. This only looks at how the parts of a
// file follow each other. The C functions find everything that is wrong inside of them.

function gif(b, index) {
    const colors = i => b[i] & 128 ? 6 << (b[i] & 7) : 0;
    let at = 13 + colors(10), count = 0, end;
    const skip = () => { while (b[at]) at += b[at] + 1; at++; };
    // Another picture has to be there, or this isn't an animation.
    while (at < b.length && !(end && count > 1)) {
        const kind = b[at];
        if (kind === 0x21) at += 2;
        else if (kind !== 0x2c) break;
        // The next picture after the one that somebody wants
        else if (end) { count++; break; }
        else at += 11 + colors(at + 9);
        skip();
        if (kind === 0x2c && at <= b.length && ++count > index) end = at;
    }
    if (count < 2) return;
    if (!end) return { bytes: b, index };
    const bytes = new Uint8Array(end + 1);
    bytes.set(b.subarray(0, end));
    bytes[end] = 0x3b;
    return { bytes, index, still: !index };
}

/** The parts of a file, one after the other, and then `end`. `part(at)` says how long the one at this place is, and whether it stays. */
function keep(b, at, part, end = []) {
    const all = [b.subarray(0, at)];
    while (at + 8 <= b.length) {
        const [length, stays] = part(at);
        if (stays) all.push(b.subarray(at, at + length));
        at += length;
    }
    all.push(end);
    const bytes = new Uint8Array(all.reduce((sum, one) => sum + one.length, 0));
    let to = 0;
    for (const one of all) { bytes.set(one, to); to += one.length; }
    return bytes;
}

function webp(b, index, view) {
    let count = 0;
    // ANMF. EXIF data can say that the picture is turned, and it's behind all frames.
    const bytes = keep(b, 12, at => {
        const length = view.getUint32(at + 4, true);
        return [8 + length + length % 2, view.getUint32(at) !== 0x414e4d46 || count++ <= index];
    });
    if (count < 2) return;
    new DataView(bytes.buffer).setUint32(4, bytes.length - 8, true);
    return { bytes, index, still: !index };
}

// The last part of a PNG file, IEND
const last = [0, 0, 0, 0, 0x49, 0x45, 0x4e, 0x44, 0xae, 0x42, 0x60, 0x82];

function png(b, index, view) {
    let moves, first, data;
    const bytes = keep(b, 8, at => {
        const kind = view.getUint32(at + 4);
        if (kind === 0x49454e44) return [b.length, false];
        // IDAT, the picture for programs that don't know animations. It's also the first frame if fcTL stands in front of it.
        if (kind === 0x49444154) data = true;
        // acTL, fcTL and fdAT
        else if (kind === 0x6163544c && !data) moves = at + 12 <= b.length && view.getUint32(at + 8) > 1;
        else if (kind === 0x6663544c) first ||= !data;
        else if (kind !== 0x66644154) return [12 + view.getUint32(at), true];
        return [12 + view.getUint32(at), kind === 0x49444154];
    }, last);
    if (moves) return index || !first ? { bytes: b, index } : { bytes, index, still: true };
}

const cut = { gif, webp, png };

/** Nothing for a still picture, or `bytes` with all frames up to this one, of which there can be fewer. With `still`, that is the file of a still picture. */
export const upTo = (bytes, kind, index) => cut[kind]?.(bytes, index, new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength));
