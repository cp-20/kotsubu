// The pictures of the benchmark: 500 public files, 201 others of kinds that are rare or missing among them, and some of the first
// ones again in other formats. held-out.json has pictures of the same kinds which nobody used to improve Kotsubu.
import { existsSync, readFileSync } from "node:fs";
import { resolve } from "node:path";
import { fileURLToPath } from "node:url";

export const groups = [
    { id: "photos", name: "Photos", note: "JPEG, about 0.8 megapixels" },
    { id: "large", name: "Large photos", note: "JPEG, about 9 megapixels" },
    { id: "photos-webp", name: "Photos in WebP", note: "about 0.8 megapixels", of: "photos", kind: "webp", options: { quality: 80 } },
    { id: "photos-avif", name: "Photos in AVIF", note: "about 0.8 megapixels", of: "photos", kind: "avif", options: { quality: 60 } },
    { id: "screens", name: "Screenshots", note: "PNG" },
    { id: "screens-webp", name: "Screenshots in WebP", note: "lossless", of: "screens", kind: "webp", options: { lossless: true } },
    { id: "drawings", name: "Drawings", note: "SVG" },
    { id: "recordings", name: "Animations", note: "GIF, mostly recordings of a screen" },
    { id: "phone", name: "Original photos", note: "JPEG from phones and cameras, 8 megapixels or more" },
    { id: "web", name: "Photos from websites", note: "JPEG, compressed before" },
    { id: "products", name: "Products", note: "JPEG" },
    { id: "faces", name: "Faces", note: "JPEG" },
    { id: "scans", name: "Scans", note: "JPEG, sheets with plants and labels, and printed pages" },
    { id: "phones", name: "Screenshots of phones", note: "PNG and JPEG" },
    { id: "comics", name: "Prints and drawings", note: "JPEG" },
    { id: "pixels", name: "Pixel art", note: "PNG" },
    { id: "charts", name: "Charts and maps", note: "PNG" },
    { id: "banners", name: "Banners", note: "PNG, JPEG and WebP" },
    { id: "stickers", name: "Icons and logos", note: "PNG, 32 to 512 pixels" },
    { id: "small", name: "Small animations", note: "GIF, WebP and animated PNG" },
    { id: "webp", name: "WebP from websites", note: "photos and drawings" },
];
// Nine of the "original photos" are scans of forms, 2550 x 3300 pixels large, a letter at 300 dpi. They have a `row`, which says
// where the page counts them. Their names stay, so that every run still takes the same pictures.
export const moving = ["recordings", "small"];

const read = name => existsSync(new URL(name, import.meta.url)) ? JSON.parse(readFileSync(new URL(name, import.meta.url))) : [];
const folderOf = name => fileURLToPath(new URL(`local/${name}/`, import.meta.url));
const withFile = folder => p => { const file = `${p.id}.${p.kind === "jpeg" ? "jpg" : p.kind}`; return { ...p, group: p.id.split("/")[0], file, folder, path: folder + file }; };

// Every second picture of a group also exists in another format. fetch.mjs makes these files.
const list = read("pictures.json").map(withFile(folderOf("pictures"))), again = groups.filter(g => g.of).flatMap(({ id, of, kind, options }) => list
    .filter(p => p.group === of && p.id.slice(-1) % 2 === 0)
    .map(p => withFile(p.folder)({ ...p, id: p.id.replace(of, id), kind, options, from: p.file, bytes: undefined, sha256: undefined })));
const heldOut = read("held-out.json").map(withFile(folderOf("held-out-pictures"))), fileOf = new Map(heldOut.map(p => [p.id, p.file]));
const all = [...list, ...again, ...read("more.json").map(withFile(folderOf("more-pictures"))), ...heldOut.map(p => p.from ? { ...p, from: fileOf.get(p.from) } : p)];

/** All of them, one group after another */
export const pictures = groups.flatMap(g => all.filter(p => p.group === g.id));

/** Which pictures of each group a run takes, and where its results are. --part=I/N is for several computers, each with its own part. */
export function scope(args = process.argv) {
    const smoke = args.includes("--smoke"), option = name => args.find(a => a.startsWith(`--${name}=`))?.slice(name.length + 3), every = Number(option("every") ?? 1);
    if (!Number.isSafeInteger(every) || every < 1) throw new Error("--every needs a positive integer");
    const [part, parts] = (option("part") ?? "1/1").split("/").map(Number);
    if (!(Number.isSafeInteger(part) && Number.isSafeInteger(parts) && part >= 1 && part <= parts)) throw new Error("--part needs two numbers, such as 1/4");
    const chosen = groups.flatMap(g => pictures.filter(p => p.group === g.id).filter((_, i) => smoke ? i === 0 : i % every === 0)).filter((_, i) => i % parts === part - 1);
    return { smoke, every, part, parts, chosen, complete: !smoke && every === 1, root: resolve("bench/local", smoke ? "smoke" : every > 1 ? "every" + every : "run") };
}

/** The pictures of a run whose files are there, and the names of the others. fetch.mjs says why they are missing. */
export function present(chosen) {
    const there = chosen.filter(p => existsSync(p.path)), absent = chosen.filter(p => !there.includes(p)).map(p => p.id);
    if (absent.length) console.log("Without a file:", absent.join(", "));
    if (absent.length > chosen.length / 4) throw new Error("Too many pictures are missing. Run bench/fetch.mjs.");
    return { there, absent };
}

// Where somebody can see a picture with its context. Files on GitHub have a page of their own.
export const page = p => p.page ?? p.url.replace(/^https:\/\/raw\.githubusercontent\.com\/([^/]+\/[^/]+)\//, "https://github.com/$1/blob/");
