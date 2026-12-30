// node --import plant.mjs: with PLANT, a list of a file of src/engine, a text in there and another one, that file has the other text.
// Only this process sees it, so others can use the file meanwhile.
import { registerHooks } from "node:module";

const [name, from, to] = JSON.parse(process.env.PLANT ?? "[]"), place = new URL("../../src/engine/" + name, import.meta.url).href;
registerHooks({
    load(url, context, next) {
        const loaded = next(url, context);
        return name && url === place ? { ...loaded, source: loaded.source.toString().replace(from, () => to) } : loaded;
    },
});
