// The first requests that are measured: some pictures of each group at 360 px, and other kinds of requests. node cases.mjs EACH -> cases/list.json
import { mkdirSync, readFileSync, writeFileSync } from "node:fs"; import { resolve } from "node:path"; import { get } from "./get.mjs";
const root = resolve(import.meta.dirname, ".."), here = import.meta.dirname + "/cases/", each = +(process.argv[2] ?? 8); mkdirSync(here, { recursive: true });
const { pictures } = await import(root + "/bench/pictures.mjs"), { convert } = await import(root + "/build/base/node.mjs");
const list = [], wanted = []; for (const g of ["photos", "large", "photos-webp", "screens", "screens-webp", "drawings", "recordings"]) { const all = pictures.filter(p => p.group === g); for (let i = 0; i < each; i++) wanted.push(all[Math.floor((i + .5) * all.length / each)]); }
await Promise.all(Array.from({ length: 4 }, async () => { for (let p; (p = wanted.pop());) list.push({ group: p.group, id: p.id, file: await get(p), options: { width: 360, height: 360 } }); }));
const add = (group, id, data, options) => { const file = here + `${group}-${id}`.replaceAll("/", "-"); writeFileSync(file, data); list.push({ group, id: `${group}/${id}`, file, options }); };
const picture = (g, i) => readFileSync(list.filter(p => p.group === g).sort((a, b) => a.id < b.id ? -1 : 1)[i].file);
// Icons, which are the most common small requests: drawings of our own as SVG, PNG and WebP at 128 px
const icons = { player: '<path fill="#314dcc" d="M1 1h30v30H1z"/><path fill="#fff" d="M9 7v18l17-9z"/>', folder: '<path fill="#a7572d" d="M1 4h12l4 4h14v20H1z"/><path fill="#f29829" d="M1 13h30v15H1z"/>', ring: '<circle fill="#fc9616" cx="16" cy="16" r="15"/><circle fill="#742561" cx="16" cy="16" r="11"/><circle fill="#fff" cx="16" cy="16" r="6"/>' };
for (const [name, body] of Object.entries(icons)) { const svg = Buffer.from(`<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 32 32">${body}</svg>`), size = { width: 128, height: 128 }, png = (await convert(svg, { width: 256, format: "png" })).data;
    add("icon svg", name, svg, size); add("icon png", name, png, size); add("icon webp", name, (await convert(png, {})).data, size); add("icon to png", name, png, { ...size, format: "png" }); }
// Other results, and small ones
for (let i = 0; i < Math.min(3, each); i++) { add("photo to png", i, picture("photos", i), { width: 360, format: "png" }); add("photo to jpeg", i, picture("photos", i), { width: 360, format: "jpeg" }); add("photo to 96 px", i, picture("photos", i), { width: 96, height: 96 }); add("screen to png", i, picture("screens", i), { width: 360, format: "png" }); add("drawing to 96 px", i, picture("drawings", i), { width: 96, height: 96 }); add("photo at Q100", i, picture("photos", i), { width: 360, quality: 100 }); }
const kept = []; for (const c of list) try { const r = await convert(readFileSync(c.file), c.options); kept.push({ ...c, bytes: r.data.length }); } catch (e) { console.log("left out: " + c.id + " " + (e.code ?? e.message)); }
kept.sort((a, b) => a.id < b.id ? -1 : 1); writeFileSync(here + "list.json", JSON.stringify(kept)); console.log(kept.length + " requests");
