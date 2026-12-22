import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { cpSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { files } from "./assets.mjs";
import { bundle, worker } from "./workerd.mjs";
import { movie, png, svg } from "../test/inputs.mjs";

const cwd = mkdtempSync(join(tmpdir(), "kotsubu-"));
const run = (cmd, args, dir = cwd) => execFileSync(cmd, args, {
    cwd: dir, encoding: "utf8", stdio: ["ignore", "pipe", "inherit"],
});
try {
    const [pack] = JSON.parse(run("npm", ["pack", "--json", "--pack-destination", cwd], process.cwd()));
    assert.equal(pack.name, "kotsubu");
    const expected = ["README.md", "README.ja.md", "LICENSE", "package.json", ...files("dist")].sort();
    assert.deepEqual(pack.files.map(f => f.path).sort(), expected);
    for (const entry of pack.files) {
        if (entry.path.startsWith("dist/"))
            assert.equal(entry.mode, entry.path.endsWith(".sh") ? 0o755 : 0o644,
                "Unexpected permissions in the archive: " + entry.path);
    }
    console.log("npm archive: " + pack.size + " bytes, " + expected.length + " files");
    writeFileSync(join(cwd, "package.json"), '{"type":"module","private":true}');
    run("npm", ["install", "--offline", "--ignore-scripts", "--no-audit", "--no-fund", "./" + pack.filename]);
    const install = join(cwd, "node_modules/kotsubu");
    for (const file of expected) {
        assert(readFileSync(join(install, file)).equals(readFileSync(file)), "Packed bytes differ: " + file);
    }

    // Test the tarball outside the checkout. Package self-resolution must not
    // hide missing exports, assets or accidental dependency on a devDependency.
    writeFileSync(join(cwd, "input.png"), png(320, 240));
    writeFileSync(join(cwd, "input.gif"), movie());
    writeFileSync(join(cwd, "input.svg"), svg);
    cpSync("examples/node.mjs", join(cwd, "node.mjs"));
    run(process.execPath, ["node.mjs", "input.png", "thumb.webp"]);
    run(process.execPath, ["--input-type=module", "-e", `
        import assert from "node:assert/strict";
        import { readFileSync as read } from "node:fs";
        import { convert, metadata } from "kotsubu";
        import * as lite from "kotsubu/lite";
        assert.equal((await metadata(read("thumb.webp"))).width, 256);
        assert.equal((await lite.convert(read("input.gif"))).frames, 3);
        assert.equal((await convert(read("input.svg"))).format, "webp");
        assert.equal((await convert(read("input.png"), { format: "avif" })).format, "avif");
    `]);

    for (const lite of [true, false]) {
        const source = readFileSync("examples/worker/src/index.ts", "utf8");
        writeFileSync(join(cwd, "index.ts"), lite ? source : source.replace("kotsubu/lite", "kotsubu"));
        const build = bundle(cwd, "index.ts");
        assert.equal(build.parts.length, lite ? 2 : 5);
        assert(build.bytes < (lite ? 2 : 7) * 1024 ** 2, "Uncompressed Worker bundle grew too large");
        assert(build.gzip < (lite ? 1 : 3) * 1024 ** 2, "Compressed Worker bundle grew too large");
        assert(!readFileSync(build.modules[0].path, "utf8").includes("node:fs"));
        console.log((lite ? "lite" : "full") + ": " + build.bytes + " bytes, " + build.gzip + " gzip");
        const app = worker(build);
        try {
            const send = body => app.dispatchFetch("http://localhost/", { method: "POST", body });
            for (const bytes of [png(320, 240), movie(), svg]) {
                const response = await send(bytes);
                const out = Buffer.from(await response.arrayBuffer());
                const rejected = lite && bytes === svg;
                assert.equal(response.status, rejected ? 415 : 200, out.toString("utf8", 0, 100));
                if (rejected) continue;
                assert.equal(response.headers.get("content-type"), "image/webp");
                assert.equal(out.toString("ascii", 8, 12), "WEBP");
                if (bytes[0] === 71) assert(out.includes(Buffer.from("ANIM")));
            }
            const invalid = await send(new Uint8Array([1, 2]));
            assert.equal(invalid.status, 415);
            assert.equal(await invalid.text(), "UNSUPPORTED_FORMAT");
        } finally {
            await app.dispose();
        }
    }
} finally {
    rmSync(cwd, { recursive: true, force: true });
}
