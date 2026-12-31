// The notices for go/raster.wasm and go/avif.wasm: those of build/wasm/THIRD_PARTY.txt, without HEIC
import { readFileSync, writeFileSync } from "node:fs";

const inside = ["libwebp (tables of the VP8 format)", "libwebp patents", "libtiff (table of the colors in SGI LogLuv data)", "AV1 specification (tables of the AV1 format)", "AV1 patents", "Emscripten", "musl", "Abel Regular", "compiler-rt"];
const [, ...all] = readFileSync("build/wasm/THIRD_PARTY.txt", "utf8").split(/^(?=----- .* -----$)/m);
const parts = inside.map(title => {
    const part = all.find(part => part.startsWith(`----- ${title} -----\n`));
    if (!part) throw new Error("No notice for " + title);
    return part.trimEnd();
});
writeFileSync("go/THIRD_PARTY.txt", ["Third-party notices for raster.wasm and avif.wasm, which this package contains.", ...parts].join("\n\n") + "\n");
