// The pictures of the benchmark: 500 public files, and some of them again in other formats.
import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";

export const folder = fileURLToPath(new URL("local/pictures/", import.meta.url));

export const groups = [
    { id: "photos", name: "Photos", note: "JPEG, about 0.8 megapixels" },
    { id: "large", name: "Large photos", note: "JPEG, about 9 megapixels" },
    { id: "photos-webp", name: "Photos in WebP", note: "about 0.8 megapixels", of: "photos", kind: "webp", options: { quality: 80 } },
    { id: "photos-avif", name: "Photos in AVIF", note: "about 0.8 megapixels", of: "photos", kind: "avif", options: { quality: 60 } },
    { id: "screens", name: "Screenshots", note: "PNG" },
    { id: "screens-webp", name: "Screenshots in WebP", note: "lossless", of: "screens", kind: "webp", options: { lossless: true } },
    { id: "drawings", name: "Drawings", note: "SVG" },
    { id: "recordings", name: "Animations", note: "GIF, mostly recordings of a screen" },
];

const list = JSON.parse(readFileSync(new URL("pictures.json", import.meta.url)));
const withFile = p => ({ ...p, group: p.id.split("/")[0], file: `${p.id}.${p.kind === "jpeg" ? "jpg" : p.kind}` });

// Every second picture of a group also exists in another format. fetch.mjs makes these files.
export const pictures = groups.flatMap(({ id, of, kind, options }) => list
    .filter(p => p.id.startsWith((of ?? id) + "/") && (!of || p.id.slice(-1) % 2 === 0))
    .map(p => withFile(of ? { ...p, id: p.id.replace(of, id), kind, options, from: withFile(p).file, bytes: undefined, sha256: undefined } : p)));

// Where somebody can see a picture with its context. Files on GitHub have a page of their own.
export const page = p => p.page ?? p.url.replace(/^https:\/\/raw\.githubusercontent\.com\/([^/]+\/[^/]+)\//, "https://github.com/$1/blob/");
