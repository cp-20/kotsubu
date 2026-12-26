// others.mjs OUT COUNT: photos of the same public collection that are not among ours. The order is that of a hash, so nobody chose them.
import { readFileSync, writeFileSync } from "node:fs"; import { createHash } from "node:crypto";
const [out, count] = process.argv.slice(2), ours = new Set(JSON.parse(readFileSync("bench/pictures.json")).map(p => p.url.split("/").pop().split(".")[0]));
const r = await fetch("https://storage.googleapis.com/openimages/2018_04/validation/validation-images-with-rotation.csv"); if (!r.ok) throw Error("no list: " + r.status);
const ids = (await r.text()).split("\n").slice(1).map(l => l.split(",")[0]).filter(id => /^[0-9a-f]{16}$/.test(id)), free = ids.filter(id => !ours.has(id)), key = id => createHash("sha256").update("held out " + id).digest("hex");
const all = free.map(id => [key(id), id]).sort((a, b) => a[0] < b[0] ? -1 : 1).slice(0, count);
console.log(ids.length, "photos in the list,", ids.length - free.length, "of them are ours, took", all.length);
if (ids.length < 1000 || ids.length - free.length < 100) throw Error("this isn't the collection of our photos");
writeFileSync(out, JSON.stringify(all.map(([, id]) => ({ id: "photos/" + id, url: `https://open-images-dataset.s3.amazonaws.com/validation/${id}.jpg` }))));
