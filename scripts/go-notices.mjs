// The notices for go/raster.wasm: those of build/wasm/THIRD_PARTY.txt, without the modules for AVIF and HEIC
import { readFileSync, writeFileSync } from "node:fs";

const inside = ["libwebp (tables of the VP8 format)", "libwebp patents", "libtiff (table of the colors in SGI LogLuv data)", "Emscripten", "musl", "Abel Regular", "compiler-rt"];
const [, ...all] = readFileSync("build/wasm/THIRD_PARTY.txt", "utf8").split(/^(?=----- .* -----$)/m);
const parts = inside.map(title => {
    const part = all.find(part => part.startsWith(`----- ${title} -----\n`));
    if (!part) throw new Error("No notice for " + title);
    return part.trimEnd();
});
writeFileSync("go/THIRD_PARTY.txt", ["Third-party notices for raster.wasm, which this package contains.", ...parts].join("\n\n") + "\n");
