// A section without a meaning at the end of a module, so that V8 doesn't share its code with one that is the same otherwise
import { appendFileSync } from "node:fs"; const [name] = process.argv.slice(2), text = Buffer.from("u" + name); appendFileSync(`build/${name}/wasm/raster.wasm`, Buffer.concat([Buffer.from([0, text.length + 1, text.length]), text]));
