import { readFileSync, readdirSync } from "node:fs";
const quality = Number(process.env.QUALITY ?? 80); if (!(Number.isInteger(quality) && quality >= 1 && quality <= 100)) throw new Error("QUALITY is no number from 1 to 100");
export { quality };
const cache = import.meta.dirname + "/cache/";
export const list = readdirSync(cache).filter(f => f.endsWith(".json")).sort().map(f => ({ ...JSON.parse(readFileSync(cache + f)), data: readFileSync(cache + f.replace(".json", ".bin")) }));
export const groups = [...new Set(list.map(p => p.group))].sort((a, b) => ["photos", "large", "screens", "drawings"].indexOf(a) - ["photos", "large", "screens", "drawings"].indexOf(b));
export const module = async name => { const m = await (await import(`./out/${name}.mjs`)).default(); return { m, encode: p => { p.at ??= {}; if (!p.at[name]) { p.at[name] = m._malloc(p.data.length); m.HEAPU8.set(p.data, p.at[name]); } return m._encode(p.at[name], p.w, p.h, quality, p.planes); } }; };
