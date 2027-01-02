// Pictures as they are, but without what the camera has written
import assert from "node:assert/strict";
import { test } from "node:test";
import { convert, metadata } from "kotsubu";
import sharp from "sharp";
import { clean } from "../dist/engine/clean.mjs";

const SECRET = "35.0116N-135.7681E", width = 64, height = 40;
const pixels = Buffer.from(Array.from({ length: width * height * 3 }, (_, i) => (i * 7 + (i >> 6) * 31) % 256));
const exif = { IFD0: { Copyright: SECRET, Make: SECRET }, IFD3: { GPSLatitudeRef: "N", GPSLatitude: "35/1 0/1 41/1" } };
const xmp = `<?xpacket begin="" id="W5M0MpCehiHzreSzNTczkc9d"?><x:xmpmeta xmlns:x="adobe:ns:meta/"><rdf:RDF xmlns:rdf="http://www.w3.org/1999/02/22-rdf-syntax-ns#"><rdf:Description rdf:about="${SECRET}"/></rdf:RDF></x:xmpmeta><?xpacket end="w"?>`;
const made = (format, orientation, options) => sharp(pixels, { raw: { width, height, channels: 3 } }).withIccProfile("p3").withExif(exif).withXmp(xmp).withMetadata({ orientation })[format](options).toBuffer();
const from = (bytes, size = bytes.length) => new ReadableStream({ start(c) { for (let i = 0; i < bytes.length; i += size) c.enqueue(new Uint8Array(bytes.subarray(i, i + size))); c.close(); } });
const cleaned = async (bytes, size) => { const body = await clean(from(bytes, size)); return body && Buffer.from(await new Response(body).arrayBuffer()); };
const shown = async bytes => (await convert(new Uint8Array(bytes), { format: "png" })).data;
const marker = (kind, text) => { const data = Buffer.from(text, "latin1"), head = Buffer.from([255, kind, 0, 0]); head.writeUInt16BE(data.length + 2, 2); return Buffer.concat([head, data]); };
const film = Buffer.concat([Buffer.from("\0\0\0\x18ftypmp42", "latin1"), Buffer.from(SECRET), Buffer.alloc(3000, 255)]);

const files = {};
for (const orientation of [1, 6]) {
    files[`JPEG, ${orientation}`] = await made("jpeg", orientation);
    files[`progressive JPEG, ${orientation}`] = await made("jpeg", orientation, { progressive: true });
    files[`PNG, ${orientation}`] = await made("png", orientation);
    files[`WebP, ${orientation}`] = await made("webp", orientation);
    files[`WebP without losses, ${orientation}`] = await made("webp", orientation, { lossless: true });
    files[`AVIF, ${orientation}`] = await made("avif", orientation);
}
const plain = files["JPEG, 6"];
files["JPEG with a film and a second photo behind it"] = Buffer.concat([plain.subarray(0, 2), marker(0xe2, "MPF\0" + SECRET), marker(0xed, "Photoshop 3.0\0" + SECRET), marker(0xfe, SECRET), marker(0xe7, SECRET), plain.subarray(2), plain, film]);
files["PNG with text and a film behind it"] = (() => { const d = files["PNG, 1"], text = Buffer.concat([Buffer.from([0, 0, 0, SECRET.length + 2]), Buffer.from("tEXta\0" + SECRET), Buffer.alloc(4)]); return Buffer.concat([d.subarray(0, 33), text, d.subarray(33), film]); })();
files["WebP with a film behind it"] = Buffer.concat([files["WebP, 6"], film]);
files["AVIF with a film behind it"] = Buffer.concat([files["AVIF, 1"], Buffer.from([0, 0, 0, 8 + film.length]), Buffer.from("mpvd"), film]);

test("the place of a photo is gone, and the picture is the same", async t => {
    for (const [name, file] of Object.entries(files)) await t.test(name, async () => {
        assert(file.includes(SECRET), "the file has nothing to remove");
        const result = await cleaned(file);
        assert(!result.includes(SECRET));
        assert(!result.includes("GPS") && !result.includes("xpacket") && !result.includes("mp42"));
        assert(result.length <= file.length);
        const { orientation, width, height, format } = await metadata(new Uint8Array(file)), after = await metadata(new Uint8Array(result));
        assert.deepEqual([after.width, after.height, after.format, after.orientation], [width, height, format, orientation]);
        assert.deepEqual(await shown(result), await shown(file));
        // Another program sees the same: how it is turned, its colors, and each pixel
        const [a, b] = await Promise.all([file, result].map(async bytes => ({ ...await sharp(bytes).metadata(), pixels: await sharp(bytes).raw().toBuffer() })));
        assert.deepEqual([b.orientation ?? 1, b.width, b.height, b.icc?.length], [a.orientation ?? 1, a.width, a.height, a.icc?.length]);
        assert(a.pixels.equals(b.pixels));
        assert.equal(b.xmp?.toString().replaceAll("\0", "") ?? "", "");
        // However it arrives
        for (const size of [1, 2, 3, 7, 64, 1000, 4096]) assert((await cleaned(file, size)).equals(result), `pieces of ${size} bytes`);
        // A file that ends too early has nothing of it, either.
        for (let end = 16; end < file.length; end += 1 + (file.length >> 7)) assert(!(await cleaned(file.subarray(0, end), 500))?.includes(SECRET), `only ${end} bytes`);
    });
});

test("what nobody can clean isn't sent, and everything without a camera stays as it is", async () => {
    const tiff = await made("tiff", 1), gif = await sharp(pixels, { raw: { width, height, channels: 3 } }).gif().toBuffer(), svg = Buffer.from('<svg xmlns="http://www.w3.org/2000/svg" width="9" height="9"/>');
    assert.equal(await cleaned(tiff), undefined);
    for (const same of [gif, svg, Buffer.from("BM"), Buffer.alloc(0)]) assert((await cleaned(same)).equals(same));
    // The list of what is where comes after the picture.
    const d = files["AVIF, 1"], first = d.readUInt32BE(0), meta = d.readUInt32BE(first);
    assert.equal(await cleaned(Buffer.concat([d.subarray(0, first), d.subarray(first + meta), d.subarray(first, first + meta)])), undefined);
});

test("the bytes of somebody else stay as they are", async () => {
    const file = new Uint8Array(files["JPEG with a film and a second photo behind it"]), before = file.slice();
    await new Response(await clean(new Response(file).body)).arrayBuffer();
    assert.deepEqual(file, before);
});
