// node bench/wall.mjs [DIST]: the small pictures at the top of the website, as docs/wall.avif and docs/wall.webp
//
// These are some of the pictures of the benchmark, without logos, without faces that one could recognize, and without licenses that the whole would inherit. Each is cut to a square,
// and Kotsubu itself writes the files. results/wall.json has their names, in the order of the wall. The website links to the list of all authors.
import { createHash } from "node:crypto";
import { existsSync, readFileSync, writeFileSync } from "node:fs";
import { pathToFileURL } from "node:url";
import { resolve } from "node:path";
import sharp from "sharp";
import { pictures } from "./pictures.mjs";

const chosen = {
    photos: "0 2 3 7 8 10 12 13 15 16 17 19 20 22 23 25 26 28 29 30 34 36 37 38 39 40 42 48 49 50 51 52 54 55 57 59 60 61 62 63 64 65 67 68 70 71 72 74 75 76 78 79 81 82 84 86 87 88 89 91 92 94 97 98 100 101 104 107 108 109 110 111 112 113 114 115 116 118",
    large: "4 5 7 13 15 18 21 22 23 30 33 35 37 42 43 44 45 52 57 58 25 6 49 10 3", web: "1 2 3 5 21 22 23 24 25 26 27 28 30 34 37 41 43 45 49 50 59 62 63 67 69 70 71 79 85 87", products: "16 18 21 24 26 34 35 39 41 42 46 48 51 53",
    comics: "2 7 8 11 16 17 20 22 24 25 30 32 34 15", drawings: "0 2 10 18 22 26 30 38 50 54 58 62 66 70 86 90 94 98 102 106 110 24", stickers: "3 20 21 22 23 38 42 57",
};
/** The side of each square, and how many are in a row */
export const SIDE = 160, ACROSS = 16;

if (import.meta.main) {
    const { convert } = await import(pathToFileURL(resolve(process.argv[2] ?? "dist", "node.mjs")).href), known = new Map(pictures.map(p => [p.id, p]));
    // Neighbours are of different kinds: steps of the golden ratio spread each kind over the whole wall.
    const ids = Object.entries(chosen).flatMap(([group, list]) => list.split(" ").map(n => `${group}/${n.padStart(3, "0")}`)).map((id, i) => ({ id, at: i * .6180339887 % 1 })).sort((a, b) => a.at - b.at).map(x => x.id);
    const get = async (url, again = 4) => { try { const r = await fetch(url); if (!r.ok) throw new Error(`${r.status} ${url}`); return Buffer.from(await r.arrayBuffer()); } catch (error) { if (!again) throw error; await new Promise(done => setTimeout(done, 2000)); return get(url, again - 1); } };
    const load = async p => { const data = existsSync(p.path) ? readFileSync(p.path) : await get(p.url); if (createHash("sha256").update(data).digest("hex") !== p.sha256) throw new Error(`${p.id}: this is another file now`); return data; };
    const tiles = new Map(), queue = [...ids];
    await Promise.all(Array.from({ length: 6 }, async () => { while (queue.length) {
        const id = queue.shift(), p = known.get(id), drawn = p.kind === "svg" || id.startsWith("stickers/");
        tiles.set(id, await load(p).then(data => sharp(data, { limitInputPixels: false, density: p.kind === "svg" ? 300 : undefined }).autoOrient().resize(SIDE, SIDE, { fit: drawn ? "contain" : "cover", position: "attention", background: "#fff" }).flatten({ background: "#fff" }).toColourspace("srgb").png().toBuffer()));
    } }));
    const wall = await sharp({ create: { width: ACROSS * SIDE, height: Math.ceil(ids.length / ACROSS) * SIDE, channels: 3, background: "#000" } })
        .composite(ids.map((id, i) => ({ input: tiles.get(id), left: i % ACROSS * SIDE, top: Math.floor(i / ACROSS) * SIDE }))).webp({ lossless: true }).toBuffer();
    for (const format of ["avif", "webp"]) { const { data } = await convert(wall, { format, quality: { avif: 52, webp: 68 }[format] }); writeFileSync(`docs/wall.${format}`, data); console.log(format, data.length); }
    writeFileSync("bench/results/wall.json", JSON.stringify(ids) + "\n");
    console.log(ids.length, "pictures");
}
