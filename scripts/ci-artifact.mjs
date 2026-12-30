// Test jobs start with a checkout and this archive. The package needs every
// build input in the manifest, including the two sources for relinking HEIC.
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";

const manifest = "build/manifest.json";
const inputs = Object.keys(JSON.parse(readFileSync(manifest))).filter(file => file.startsWith("build/"));
execFileSync("tar", ["--zstd", "-cf", "built.tar.zst",
    manifest, ...inputs, "dist", "build/wasm/raster.wasm.symbols",
    // The font, headers and reference libraries for the native tests and proofs.
    ...["src/Abel-Regular.ttf", "src/Abel-OFL.txt", "font", "avif/prefix/include", "avif/prefix/lib", "av1-spec", "jpeg", "webp", "prefix"]
        .map(file => "build/native/" + file),
], { stdio: "inherit" });
