import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
import { checkData } from "./stats.mjs";
import { csv } from "./csv.mjs";
import { summary } from "./summary.mjs";

const read = name => readFileSync(new URL(name, import.meta.url), "utf8");
const embed = name => read(name).replace(/^import .* from "\.\/stats\.mjs";\n+/m, "").replace(/^export /gm, "").trimEnd();
export function render(data) {
    checkData(data);
    const stats = embed("stats.mjs").split("function checkData(")[0].trimEnd();
    return read("report.html")
        .replace("/* REPORT_STYLE */", () => read("report.css").trimEnd())
        .replace("/* REPORT_STATISTICS */", () => stats + "\n" + embed("csv.mjs"))
        .replace("/* REPORT_APP */", () => read("report-app.mjs").trimEnd())
        .replace("__REPORT_DATA__", () => JSON.stringify(data).replaceAll("<", "\\u003c"));
}

export function save(data, directory) {
    const path = fileURLToPath(new URL(directory + "/", import.meta.url));
    mkdirSync(path, { recursive: true });
    writeFileSync(path + "index.html", render(data));
    writeFileSync(path + "summary.csv", csv(data));
    writeFileSync(path + "comparison.svg", summary(data));
    console.log("Wrote " + directory + "/index.html and summary.csv");
}

if (import.meta.main) {
    const arg = process.argv[2];
    if (arg && !["--smoke", "--reference"].includes(arg))
        throw new Error("Usage: npm run bench:report [-- --reference | --smoke]");
    const reference = arg === "--reference";
    const folder = arg === "--smoke" ? "local/smoke" : "local/run";
    const data = JSON.parse(read(reference ? "results/reference.json" : folder + "/verified.json"));
    if (reference && data.smoke) throw new Error("The published report requires a full run.");
    save(data, reference ? "../docs" : folder);
}
