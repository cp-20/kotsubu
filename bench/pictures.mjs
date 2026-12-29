// The pictures of the benchmark: 500 public files, and some of them again in other formats. With --more, there are 205 others
// instead: kinds that are rare or missing among the first ones, from other sources.
import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";

const folderOf = more => fileURLToPath(new URL(more ? "local/more-pictures/" : "local/pictures/", import.meta.url));

const groupsOf = more => more ? [
    { id: "phone", name: "Original photos", note: "JPEG from phones and cameras, 8 megapixels or more" },
    { id: "web", name: "Photos from websites", note: "JPEG, compressed before" },
    { id: "products", name: "Food products", note: "JPEG" },
    { id: "faces", name: "Faces", note: "JPEG" },
    { id: "scans", name: "Scans", note: "JPEG, sheets with plants and labels" },
    { id: "phones", name: "Screenshots of phones", note: "PNG and JPEG" },
    { id: "comics", name: "Prints and drawings", note: "JPEG" },
    { id: "pixels", name: "Pixel art", note: "PNG" },
    { id: "charts", name: "Charts and maps", note: "PNG" },
    { id: "banners", name: "Banners", note: "PNG, JPEG and WebP" },
    { id: "stickers", name: "Icons and logos", note: "PNG, 32 to 512 pixels" },
    { id: "small", name: "Small animations", note: "GIF, WebP and animated PNG" },
] : [
    { id: "photos", name: "Photos", note: "JPEG, about 0.8 megapixels" },
    { id: "large", name: "Large photos", note: "JPEG, about 9 megapixels" },
    { id: "photos-webp", name: "Photos in WebP", note: "about 0.8 megapixels", of: "photos", kind: "webp", options: { quality: 80 } },
    { id: "photos-avif", name: "Photos in AVIF", note: "about 0.8 megapixels", of: "photos", kind: "avif", options: { quality: 60 } },
    { id: "screens", name: "Screenshots", note: "PNG" },
    { id: "screens-webp", name: "Screenshots in WebP", note: "lossless", of: "screens", kind: "webp", options: { lossless: true } },
    { id: "drawings", name: "Drawings", note: "SVG" },
    { id: "recordings", name: "Animations", note: "GIF, mostly recordings of a screen" },
];

const withFile = p => ({ ...p, group: p.id.split("/")[0], file: `${p.id}.${p.kind === "jpeg" ? "jpg" : p.kind}` });

// Every second picture of a group also exists in another format. fetch.mjs makes these files.
function picturesOf(more) {
    const list = JSON.parse(readFileSync(new URL(more ? "more.json" : "pictures.json", import.meta.url)));
    return groupsOf(more).flatMap(({ id, of, kind, options }) => list
        .filter(p => p.id.startsWith((of ?? id) + "/") && (!of || p.id.slice(-1) % 2 === 0))
        .map(p => withFile(of ? { ...p, id: p.id.replace(of, id), kind, options, from: withFile(p).file, bytes: undefined, sha256: undefined } : p)));
}

const more = process.argv.includes("--more");
export const folder = folderOf(more), groups = groupsOf(more), pictures = picturesOf(more);

/** The groups of both sets */
export const kinds = [false, true].flatMap(more => groupsOf(more).map(({ id, name, note }) => ({ id, name, note })));

/** Both sets together, each picture with the path of its file */
export const everything = () => [false, true].flatMap(more => picturesOf(more).map(p => ({ ...p, path: folderOf(more) + p.file })));

// Where somebody can see a picture with its context. Files on GitHub have a page of their own.
export const page = p => p.page ?? p.url.replace(/^https:\/\/raw\.githubusercontent\.com\/([^/]+\/[^/]+)\//, "https://github.com/$1/blob/");
