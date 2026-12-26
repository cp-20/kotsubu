// flat.mjs PNG...: of the RGBA rows that go together, how many blocks of 16 pixels have only zero differences in all four rows, or in one or both pairs
import { readFileSync } from "node:fs"; import { inflateSync } from "node:zlib";
for (const f of process.argv.slice(2)) {
    const d = readFileSync(f), parts = []; const w = d.readUInt32BE(16), h = d.readUInt32BE(20), depth = d[24], type = d[25];
    for (let at = 8; at + 12 <= d.length;) { const n = d.readUInt32BE(at); if (d.toString("latin1", at + 4, at + 8) === "IDAT") parts.push(d.subarray(at + 8, at + 8 + n)); at += 12 + n; }
    const step = [1, 0, 3, 1, 2, 0, 4][type], stride = 1 + w * step, z = inflateSync(Buffer.concat(parts)); let runs = "", all = 0, four = 0, pair = 0, single = 0;
    if (depth !== 8 || step < 3) { console.log(f, "other"); continue; }
    const count = { S: 0, U: 0, N: 0, P1: 0, P2: 0, P4: 0, A1: 0, A2: 0, A4: 0 };
    for (let y = 0; y < h;) { const a = z[y * stride]; let n = 1; if (a >= 3) while (n < 4 && y + n < h && z[(y + n) * stride] === a) n++; if (n === 3) n = 2;
        count[a < 3 ? "NSU"[a] : "AP"[a - 3] + n] += n;
        if (n === 4) for (let x = 0; x + 16 <= w; x += 16) { const zero = [0, 1, 2, 3].map(k => { for (let i = 0; i < 16 * step; i++) if (z[(y + k) * stride + 1 + x * step + i]) return 0; return 1; }); all++; const p = zero[0] & zero[1], q = zero[2] & zero[3]; four += p & q; pair += p + q; }
        y += n; }
    console.log(f.split("/").pop(), `${w}x${h}`, step === 3 ? "RGB" : "RGBA", JSON.stringify(count), `blocks of four rows: ${all}, flat in all four ${(100 * four / all).toFixed(1)}%, flat pairs ${(50 * pair / all).toFixed(1)}%`);
}
