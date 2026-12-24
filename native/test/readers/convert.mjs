// Convert files with the built package: node convert.mjs OPTIONS OUT FILE...
// Each result goes to OUT/NUMBER, and a line of JSON says what it is.
import { readFileSync, writeFileSync } from "node:fs";
import { convert } from "../../../dist/lite-node.mjs";

const [options, out, ...files] = process.argv.slice(2);
for (const [i, file] of files.entries()) {
    try {
        const { data, ...rest } = await convert(readFileSync(file), JSON.parse(options));
        writeFileSync(`${out}/${i}`, data);
        console.log(JSON.stringify(rest));
    } catch (error) {
        console.log(JSON.stringify({ error: error.code ?? String(error) }));
    }
}
