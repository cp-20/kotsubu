// How long do valid files take that make as much work as possible? Each one is read, or refused by a rule of
// native/proofs/Spec/Limits.lean or docs/api.md. The C tests count the work. Times are only for people:
// node worst.mjs [--largest] [NAME...]
import { convert, metadata } from "../../../dist/lite-node.mjs";
import { check, finish } from "./programs.mjs";
import { worstFiles } from "./writers/worst.mjs";

const largest = process.argv[2] === "--largest", names = process.argv.slice(largest ? 3 : 2);
for (const [name, [make, code = "read", options = { width: 16 }]] of Object.entries(worstFiles(largest))) {
    if (names.length && !names.some(some => name.includes(some))) continue;
    const file = await make(), { width, height, frames = 1 } = await metadata(file).catch(() => ({}));
    const once = async () => {
        const start = process.cpuUsage();
        const found = await convert(file, { format: "png", ...options }).then(() => "read", error => error.code);
        return [found, process.cpuUsage(start).user / 1000];
    };
    await once();
    const [found, time] = await once(), each = n => (time * 1e6 / n).toFixed(1);
    console.log(`${name}: ${found}, ${time.toFixed(0)} ms for ${file.length} bytes${width ? ` and ${width} × ${height} × ${frames} pixels, ${each(file.length)} ns for each byte or ${each(width * height * frames)} for each pixel` : ""}`);
    check(found === code, `${name}: ${found}`, file.subarray(0, 100));
}
finish();
