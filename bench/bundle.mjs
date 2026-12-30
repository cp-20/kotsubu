// node bench/bundle.mjs [FILE.json]: how large a Worker is with Kotsubu and with the other package, as Wrangler uploads it
//
// Each Worker makes a picture smaller and sends it back. Cloudflare counts the size after gzip, and a Worker of the free plan can
// have 3 MB. Kotsubu has a module for each format, so what a Worker imports decides. The other package has one for everything.
import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { bundle } from "../scripts/workerd.mjs";

const list = names => names.map(name => name.split("/").map((part, i) => i ? part[0].toUpperCase() + part.slice(1) : part).join(""));
/** A Worker with these parts of Kotsubu, or with an entry that has more */
function kotsubu(entry, parts) {
    const from = parts ? `import { createKotsubu } from "kotsubu/custom";
${parts.map((part, i) => `import ${list(parts)[i]} from "kotsubu/${part}";`).join("\n")}
const { convert, warmUp } = createKotsubu([${list(parts).join(", ")}]);` : `import { convert, warmUp } from "${entry}";`;
    const format = parts?.includes("write/avif") ? `, format: "avif"` : "";
    return `${from}
await warmUp();
export default { async fetch(request) {
    const { data, contentType } = await convert(request.body, { width: 360, quality: 80${format} });
    return new Response(data, { headers: { "Content-Type": contentType } });
} };`;
}
const other = `import { optimizeImage } from "wasm-image-optimization/workerd";
export default { async fetch(request) {
    const { data } = await optimizeImage({ image: await request.arrayBuffer(), width: 360, quality: 80, format: "webp" });
    return new Response(data, { headers: { "Content-Type": "image/webp" } });
} };`;
const versionOf = path => JSON.parse(readFileSync(path)).version;

/** [name, the same for a narrow column, a note, the parts of Kotsubu or an entry] */
const workers = [
    ["JPEG and PNG to WebP", "JPEG, PNG → WebP", "", ["read/jpeg", "read/png", "write/webp"]],
    ["JPEG, PNG, WebP and GIF to WebP", "+ GIF and WebP", "with animations", ["read/jpeg", "read/png", "read/webp", "read/gif", "write/webp"]],
    ["JPEG and PNG to AVIF", "JPEG, PNG → AVIF", "", ["read/jpeg", "read/png", "write/avif"]],
    ["kotsubu/lite", "All but AVIF, HEIC", "kotsubu/lite", "kotsubu/lite"],
    ["kotsubu", "All formats", "kotsubu", "kotsubu"],
];
const root = "bench/local/bundle";
function size(name, code) {
    const folder = join(root, name);
    mkdirSync(folder, { recursive: true });
    writeFileSync(join(folder, "index.mjs"), code);
    const { upload, modules } = bundle(folder);
    return { ...upload, modules: modules.length - 1 };
}
const rows = workers.map(([name, short, note, from], i) => ({ name, short, note, ...size("kotsubu-" + i, Array.isArray(from) ? kotsubu("", from) : kotsubu(from)) }));
const result = { date: new Date().toISOString().slice(0, 10), version: versionOf("package.json"), other: { name: "wasm-image-optimization", version: versionOf("node_modules/wasm-image-optimization/package.json"), ...size("other", other) }, rows };
const { [2]: file } = process.argv;
if (file) writeFileSync(file, JSON.stringify(result, null, 1) + "\n");
for (const { name, bytes, gzip, modules } of [...rows, result.other]) console.log(`${String(Math.round(gzip / 1e3)).padStart(5)} KB, ${String(Math.round(bytes / 1e3)).padStart(5)} KB without gzip, ${String(modules).padStart(2)} modules  ${name}`);
