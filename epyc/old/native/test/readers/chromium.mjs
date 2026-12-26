// What Chromium shows, as another decoder that knows everything. CHROMIUM is the path of its program, for example of the
// one that Playwright installs. Without it, tests leave out this comparison.
import { spawn } from "node:child_process";
import { once } from "node:events";
import { mkdtempSync, rmSync } from "node:fs";
import { createServer } from "node:http";
import { tmpdir } from "node:os";
import { join } from "node:path";

export const program = process.env.CHROMIUM;

// This runs in a page. It decodes each file, and sends back the frames.
async function decode(type, files) {
    const results = [];
    for (const file of files) {
        const decoder = new ImageDecoder({ data: Uint8Array.from(atob(file), c => c.charCodeAt(0)), type, colorSpaceConversion: "none" });
        try {
            await Promise.all([decoder.tracks.ready, decoder.completed]);
            const { frameCount, repetitionCount } = decoder.tracks.selectedTrack, screens = [], times = [];
            let w, h;
            for (let frameIndex = 0; frameIndex < frameCount; frameIndex++) {
                const { image } = await decoder.decode({ frameIndex }), pixels = new Uint8Array(image.allocationSize({ format: "RGBA" }));
                await image.copyTo(pixels, { format: "RGBA" });
                [w, h] = [image.codedWidth, image.codedHeight];
                screens.push(btoa(Array.from(pixels, byte => String.fromCharCode(byte)).join("")));
                times.push(image.duration / 1000);
                image.close();
            }
            results.push({ w, h, screens, times, plays: repetitionCount === Infinity ? 0 : repetitionCount + 1 });
        } catch {
            results.push(null);
        }
        decoder.close();
    }
    await fetch("/", { method: "POST", body: JSON.stringify(results) });
}

// For each file { w, h, screens, times, plays }, or null for an error. The screens have straight colors, but these were
// multiplied with alpha and rounded before.
export async function chromium(files, type = "image/png") {
    const page = `<!doctype html><script type="module">(${decode})(${JSON.stringify(type)}, ${JSON.stringify(files.map(file => file.toString("base64")))});</script>`;
    const folder = mkdtempSync(join(tmpdir(), "kotsubu-")), server = createServer();
    const answer = new Promise(resolve => server.on("request", async (request, response) => {
        if (request.method === "GET") return response.setHeader("Content-Type", "text/html").end(page);
        const parts = await request.toArray();
        response.end();
        resolve(JSON.parse(Buffer.concat(parts)));
    }));
    await once(server.listen(0, "127.0.0.1"), "listening");
    const browser = spawn(program, ["--headless", "--no-sandbox", "--disable-gpu", `--user-data-dir=${folder}`, `http://127.0.0.1:${server.address().port}/`], { stdio: "ignore" });
    const stopped = once(browser, "exit");
    try {
        const results = await Promise.race([answer, stopped.then(() => { throw new Error("Chromium stops without an answer."); })]);
        return results.map(found => found && { ...found, screens: found.screens.map(pixels => Buffer.from(pixels, "base64")) });
    } finally {
        browser.kill();
        await stopped;
        server.close();
        rmSync(folder, { recursive: true, maxRetries: 9 });
    }
}
