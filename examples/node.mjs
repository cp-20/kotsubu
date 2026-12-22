import { readFile, writeFile } from "node:fs/promises";
import { convert } from "kotsubu";

const [source, target] = process.argv.slice(2);
if (!source || !target) {
    console.error("Usage: node examples/node.mjs input.png thumbnail.webp");
    process.exitCode = 1;
} else {
    const image = await convert(await readFile(source), { width: 256, height: 256 });
    await writeFile(target, image.data, { flag: "wx" });
    console.log(image.width + " × " + image.height, image.frames + " frame(s)", image.data.length + " bytes");
}
