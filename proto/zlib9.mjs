import { readFileSync, writeFileSync } from "node:fs"; import { deflateSync, inflateSync } from "node:zlib";
const d = readFileSync(process.argv[2]), parts = [d.subarray(0, 33)]; const idat = [];
for (let at = 33; at < d.length;) { const n = d.readUInt32BE(at); if (d.toString("latin1", at + 4, at + 8) === "IDAT") idat.push(d.subarray(at + 8, at + 8 + n)); at += n + 12; }
const z = deflateSync(inflateSync(Buffer.concat(idat)), { level: 9, memLevel: 9 }), h = Buffer.alloc(8); h.writeUInt32BE(z.length); h.write("IDAT", 4); writeFileSync(process.argv[3], Buffer.concat([parts[0], h, z, Buffer.alloc(4)]));
