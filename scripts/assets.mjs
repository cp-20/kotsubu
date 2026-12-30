import { createHash } from "node:crypto";
import { lstatSync, readdirSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";

export const wasm = ["core.wasm", ...["read-jpeg", "read-png", "read-gif", "read-webp", "read-tiff", "read-svg", "write-webp", "write-jpeg", "write-png"].map(name => name + ".wasm"), "avif-write.wasm", "avif-read.wasm", "avif-library.wasm", "heic.wasm"];
export const notices = ["THIRD_PARTY.txt"];
export const heicSources = ["libheif-1.23.7.tar.gz", "libde265-1.1.3.tar.gz"];

export function files(dir, ignore = []) {
    return readdirSync(dir, { withFileTypes: true }).sort((a,b) => a.name.localeCompare(b.name))
        .flatMap(entry => {
            if (ignore.includes(entry.name)) return [];
            const path = join(dir, entry.name);
            if (entry.isDirectory()) return files(path, ignore);
            if (!entry.isFile()) throw new Error("Unexpected filesystem entry: " + path);
            return [path];
        });
}

export function digest(path) {
    if (!lstatSync(path).isFile()) throw new Error("Expected regular file: " + path);
    return createHash("sha256").update(readFileSync(path)).digest("hex");
}

// Refuse stale outputs after a native edit, even if dist/ still exists.
export function manifest() {
    const paths = [
        "scripts/build-native.sh", ...files("native", ["__pycache__", "test"]),
        ...[...wasm, ...notices].map(name => "build/wasm/" + name),
        ...heicSources.map(name => "build/native/heic/" + name),
    ];
    return JSON.stringify(Object.fromEntries(paths.sort().map(file => [file, digest(file)])), null, 2) + "\n";
}

if (import.meta.main) writeFileSync("build/manifest.json", manifest());
