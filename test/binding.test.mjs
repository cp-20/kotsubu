// The methods of the binding for Cloudflare Images, next to the copy of it that Miniflare has. That one knows width and height, but neither fit nor quality.
import assert from "node:assert/strict";
import { cpSync, mkdtempSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { after, test } from "node:test";
import { fileURLToPath } from "node:url";
import { convert, metadata } from "kotsubu";
import sharp from "sharp";
import { bundle, worker } from "../scripts/workerd.mjs";

const here = name => fileURLToPath(new URL(name, import.meta.url)), folder = mkdtempSync(join(tmpdir(), "kotsubu-binding-"));
cpSync(here("../dist"), join(folder, "dist"), { recursive: true });
cpSync(here("binding"), folder, { recursive: true });
const app = worker(bundle(folder, "worker.mjs"), { images: { binding: "IMAGES" }, additionalUnboundDurableObjects: [{ className: "Images", useSQLite: true }] });
// A Worker that only changes this one line of its code, without a class for the objects
const small = join(folder, "small");
for (const from of ["../dist", "binding"]) cpSync(here(from), from === "binding" ? small : join(small, "dist"), { recursive: true });
const simple = worker(bundle(small, "calls.mjs"));
after(async () => { await app.dispose(); await simple.dispose(); rmSync(folder, { recursive: true, force: true }); });

const [W, H] = [600, 400], photo = await sharp(Buffer.alloc(3 * W * H).map((_, i) => 128 + 100 * Math.sin(i / 997) + i * 7919 % 31), { raw: { width: W, height: H, channels: 3 } }).jpeg({ quality: 92 }).toBuffer();
const film = await sharp(Buffer.alloc(3 * 60 * 200).map((_, i) => (i * 37) % 251), { raw: { width: 60, height: 200, channels: 3, pageHeight: 50 } }).gif({ delay: 100 }).toBuffer();
// Read at once, because an answer that waits for others can lose its connection.
const ask = async (binding, call, body = photo) => {
    const answer = await (binding === "here" ? simple : app).dispatchFetch(`http://localhost/?${new URLSearchParams({ with: binding === "here" ? "own" : binding, call: JSON.stringify(call) })}`, { method: "POST", body });
    return { status: answer.status, headers: answer.headers, data: Buffer.from(await answer.arrayBuffer()) };
};
const bytes = ({ status, data }) => { assert.equal(status, 200, data.toString("latin1", 0, 300)); return data; }, problem = ({ status, data }) => { assert.equal(status, 500); return JSON.parse(data); };
const webp = { format: "image/webp" };

test("what OpenNext, vinext, upwind and Astro call gives the same type and size as that of Cloudflare", async () => {
    for (const format of ["image/webp", "image/avif", "image/jpeg", "image/png"]) for (const call of [
        { steps: [{ width: 300, fit: "scale-down" }], output: { format, quality: 75 }, image: true }, { steps: [{ width: 300 }], output: { format, quality: 75 } },
        { steps: [{}], output: { format, quality: 75 } }, { steps: [{ width: 300, fit: "scale-down" }], output: { format, quality: 75, anim: true } },
        { steps: [{ width: 5000, height: undefined }], output: { format } },
    ]) {
        const [right, ...own] = await Promise.all(["cloudflare", "own", "alone", "here"].map(name => ask(name, call))), size = await metadata(bytes(right));
        for (const answer of own) {
            assert.equal(answer.headers.get("Content-Type"), format);
            assert.equal(answer.headers.get("Cache-Control"), right.headers.get("Cache-Control"));
            const { width, height } = await metadata(bytes(answer));
            assert.deepEqual([width, height], [size.width, size.height], JSON.stringify(call));
        }
    }
});

test("the bytes are those of convert()", async () => {
    const small = { effort: "small" };
    for (const [step, options] of [
        [{ width: 300 }, { width: 300 }], [{ width: 200, height: 200 }, { width: 200, height: 200 }], [{ width: 200, height: 200, fit: "contain" }, { width: 200, height: 200 }],
        [{ width: 200, height: 200, fit: "cover" }, { width: 200, height: 200, fit: "cover" }], [{ width: 200, height: 200, fit: "crop", gravity: "left" }, { width: 200, height: 200, fit: "cover", position: { x: 0 } }],
        [{ width: 300, height: 100, fit: "cover", gravity: { x: 0.2, y: 0.3, mode: "remainder" } }, { width: 300, height: 100, fit: "cover", position: { x: 0.2, y: 0.3 } }],
        [{ width: 300, height: 100, fit: "cover", gravity: { y: 1 } }, { width: 300, height: 100, fit: "cover", position: { y: 1 } }], [{ width: 300, fit: "cover" }, { width: 300 }],
    ]) assert.deepEqual(bytes(await ask("own", { steps: [step], output: { ...webp, quality: 60 } })), Buffer.from((await convert(photo, { ...options, ...small, quality: 60, format: "webp" })).data), JSON.stringify(step));
    assert.deepEqual(bytes(await ask("here", { steps: [{ width: 300 }], output: webp })), Buffer.from((await convert(photo, { width: 300, format: "webp" })).data));
    assert.equal((await metadata(bytes(await ask("own", { steps: [{ width: 30 }], output: webp }, film)))).frames, 4);
});

test("info() has the same numbers", async () => {
    for (const body of [photo, film]) assert.deepEqual(JSON.parse(bytes(await ask("own", { info: true }, body))), JSON.parse(bytes(await ask("cloudflare", { info: true }, body))));
    assert.deepEqual(JSON.parse(bytes(await ask("own", { info: true }, Buffer.from('<svg xmlns="http://www.w3.org/2000/svg" width="9" height="9"/>')))), { format: "image/svg+xml" });
});

test("errors have the numbers of Cloudflare, and nothing is left out in silence", async () => {
    const own = async (call, body) => problem(await ask("own", { output: webp, ...call }, body));
    assert.deepEqual((({ name, ...others }) => others)(await own({ twice: true })), (({ name, ...others }) => others)(problem(await ask("cloudflare", { output: webp, twice: true }))));
    for (const name of ["own", "here"]) assert.equal((problem(await ask(name, { output: webp }, Buffer.from("<html>no</html>")))).code, 9412);
    assert.equal((await own({ info: true }, Buffer.from("<html>no</html>"))).code, 9412);
    for (const format of ["image/gif", "rgba", undefined, "toString"]) assert.equal((await own({ output: { format } })).code, 9520);
    for (const [name, value] of Object.entries({ blur: 5, rotate: 90, flip: "h", background: "red", trim: "border", draw: [], sharpen: 1, border: { width: 1 }, segment: "foreground" })) {
        const { code, message } = await own({ steps: [{ width: 9, [name]: value }] });
        assert.equal(code, 9432);
        assert.match(message, new RegExp(`^IMAGES_TRANSFORM_ERROR 9432: .*\\b${name}\\b`));
    }
    for (const call of [
        ...["pad", "squeeze", "scale-up", "no"].map(fit => ({ steps: [{ width: 9, height: 9, fit }] })), ...["face", "auto", "entropy", "toString", { x: 1, mode: "box-center" }].map(gravity => ({ steps: [{ width: 9, height: 9, fit: "cover", gravity }] })),
        { steps: [{ width: 9 }, { height: 9 }] }, { steps: [{ width: -1 }] }, { output: { ...webp, quality: 200 } }, { output: { ...webp, quality: "high" } }, { output: { ...webp, anim: false } }, { output: { ...webp, background: "red" } },
        { method: "draw" }, { method: "text" }, { method: "hosted" },
    ]) assert.equal((await own(call)).code, 9432, JSON.stringify(call));
});
