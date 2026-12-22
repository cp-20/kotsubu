// All bytes are generated here. Tests need no network or native codec.
import { deflateSync, crc32 } from "node:zlib";

function u32(n) {
    const bytes = Buffer.alloc(4);
    bytes.writeUInt32BE(n);
    return bytes;
}
function chunk(name, data = Buffer.alloc(0)) {
    const tagged = Buffer.concat([Buffer.from(name), data]);
    return Buffer.concat([u32(data.length), tagged, u32(crc32(tagged))]);
}
export function png(w = 60, h = 40, noisy = false) {
    const rows = Buffer.alloc((w * 4 + 1) * h);
    let seed = 1;
    for (let y = 0; y < h; y++) {
        for (let x = 0; x < w; x++) {
            seed = (Math.imul(1664525, seed) + 1013904223) >>> 0;
            const p = y * (w * 4 + 1) + x * 4 + 1;
            if (noisy) rows.writeUInt32LE(seed, p);
            else rows.set([x * 7, y * 13, x ^ y, x === 0 ? 0 : 255], p);
        }
    }
    const header = Buffer.concat([u32(w), u32(h), Buffer.from([8, 6, 0, 0, 0])]);
    return Buffer.concat([Buffer.from("89504e470d0a1a0a", "hex"), chunk("IHDR", header),
        chunk("IDAT", deflateSync(rows)), chunk("IEND")]);
}

export function movie() {
    // The LZW stream resets before each pixel, so every code is three bits.
    const bytes = [...Buffer.from("GIF89a"), 2,0,2,0,128,0,0, 250,40,40, 50,210,80,
        33,255,11, ...Buffer.from("NETSCAPE2.0"), 3,1,3,0,0];
    for (const [color, delay] of [[0,4], [1,9], [0,5]]) {
        bytes.push(33,249,4,4,delay,0,0,0, 44,0,0,0,0,2,0,2,0,0, 2,4);
        const codes = [4,color,4,color,4,color,4,color,5];
        const bits = codes.reduce((a, k, i) => a | (k << (3 * i)), 0);
        bytes.push(bits, bits >>> 8, bits >>> 16, bits >>> 24, 0);
    }
    return Uint8Array.from([...bytes,59]);
}

export function stream(bytes, chunk = 211) {
    let offset = 0;
    return new ReadableStream({
        pull(controller) {
            if (offset === bytes.length) return controller.close();
            const end = Math.min(offset + chunk, bytes.length);
            controller.enqueue(bytes.subarray(offset, end));
            offset = end;
        }
    });
}
export const svg = new TextEncoder().encode(
    '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 30 20">  <rect width="30" height="20" fill="#ff0000" />  </svg>');
