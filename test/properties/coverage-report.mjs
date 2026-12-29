// What coverage.mjs has counted, as a list: functions that never run, conditions that are always true or always false, and those that are rarely one of them.
import { existsSync, readdirSync, readFileSync } from "node:fs";
import { join, resolve } from "node:path";

const native = resolve(import.meta.dirname, "../../native");
const short = (text, n) => text.length > n ? text.slice(0, n) + "…" : text;

/** All counts of these folders together: { conversions, files: file → "line column line column" → [yes, no], functions: file → name → [line, end, count], ways } */
export function add(folders) {
    const sum = { code: 0, ways: 0, files: {}, functions: {}, counts: undefined, list: existsSync(join(folders[0], "list.json")) && JSON.parse(readFileSync(join(folders[0], "list.json"), "utf8")) };
    for (const folder of folders) for (const name of readdirSync(folder)) {
        const kind = name.match(/\.(code|ways)\.json$/)?.[1];
        if (!kind) continue;
        const { conversions = 0, files, functions, counts } = JSON.parse(readFileSync(join(folder, name), "utf8"));
        sum[kind] += conversions;
        if (counts) { sum.counts ? counts.forEach((n, i) => sum.counts[i] += n) : sum.counts = counts; continue; }
        for (const [file, list] of Object.entries(files)) for (const [l, c, l2, c2, yes, no] of list) {
            const at = (sum.files[file] ??= {})[`${l} ${c} ${l2} ${c2}`] ??= [0, 0];
            at[0] += yes, at[1] += no;
        }
        for (const [file, list] of Object.entries(functions)) for (const [name, [line, end, count]] of Object.entries(list)) ((sum.functions[file] ??= {})[name] ??= [line, end, 0])[2] += count;
    }
    return sum;
}

/** The ways of the C code that are taken less often than `rare` of all conversions: { file, line, name, text, way, count }. A function that never runs has no text. */
export function codeWays(sum, rare) {
    const found = [];
    for (const [file, places] of Object.entries(sum.files)) {
        if (!existsSync(join(native, file)) || /^(test|proofs)\//.test(file)) continue;
        const source = readFileSync(join(native, file), "utf8").split("\n"), functions = Object.entries(sum.functions[file] ?? {}).sort((a, b) => a[1][1] - a[1][0] - b[1][1] + b[1][0]);
        for (const [name, [line, , count]] of functions) if (!count) found.push({ file, line, name, count });
        for (const [place, counts] of Object.entries(places)) {
            const [l, c, l2, c2] = place.split(" ").map(Number), [name, [, , calls] = []] = functions.find(([, [begin, end]]) => begin <= l && l <= end) ?? ["(macro)"];
            if (calls === 0 || !counts[0] && !counts[1]) continue;
            const text = (l === l2 ? source[l - 1].slice(c - 1, c2 - 1) : [source[l - 1].slice(c - 1), ...source.slice(l, l2 - 1), source[l2 - 1].slice(0, c2 - 1)].join(" ")).replace(/\s+/g, " ");
            counts.forEach((count, i) => { if (!count || count < rare * sum.code) found.push({ file, line: l, name, text, way: !i, count, other: counts[1 - i] }); });
        }
    }
    return found.sort((a, b) => a.file < b.file ? -1 : a.file > b.file ? 1 : a.line - b.line);
}

/** The same for the module: { name, op, text, way, count } */
export function moduleWays(sum, rare) {
    let place = 0;
    const all = sum.list.map(([name, op, text, ways]) => ({ name, op, text, counts: sum.counts.slice(place, place += ways) })), runs = new Set(all.filter(({ counts }) => counts.some(Boolean)).map(({ name }) => name));
    return [...new Set(all.map(({ name }) => name))].filter(name => !runs.has(name)).map(name => ({ name, count: 0 })).concat(all.filter(({ counts }) => counts.some(Boolean)).flatMap(({ name, op, text, counts }) =>
        counts.flatMap((count, i) => !count || count < rare * sum.ways ? [{ name, op, text, way: op === "br_table" ? i : !!i, count }] : [])));
}

export function report(folders, { rare, file, code, ways }) {
    const sum = add(folders), wanted = file?.split(",");
    if (!ways) {
        const all = codeWays(sum, +rare).filter(({ file }) => !wanted || wanted.includes(file)), never = all.filter(({ count }) => !count);
        console.log(`C: ${sum.code} conversions. ${never.filter(({ text }) => !text).length} functions never run, ${never.filter(({ text }) => text).length} ways are never taken, ${all.length - never.length} rarely`);
        for (const [file, list] of Object.entries(Object.groupBy(all, ({ file }) => file))) {
            console.log(`\n## ${file}`);
            for (const { line, name, text, way, count, other } of list) console.log(text ? `${line} ${name}: ${way}: ${short(text, 160)}  [${count}, other ${other}]` : `${line} ${name}: never runs`);
        }
    }
    if (!code && sum.counts) {
        const all = moduleWays(sum, +rare), never = all.filter(({ count }) => !count);
        console.log(`\nModule: ${sum.ways} conversions. ${never.filter(({ text }) => !text).length} functions never run, ${never.filter(({ text }) => text).length} ways are never taken, ${all.length - never.length} rarely\n`);
        for (const { name, text, way, count } of all) if (!wanted || wanted.includes(name)) console.log(text ? `${name}: ${way}: ${short(text, 220)}  [${count}]` : `${name}: never runs`);
    }
}
