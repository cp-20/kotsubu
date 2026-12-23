import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";
import { runInNewContext } from "node:vm";
import { Window } from "happy-dom";
import { render } from "./report.mjs";
import { summary } from "./summary.mjs";
import { csv } from "./csv.mjs";
import { aggregate, summarize } from "./stats.mjs";
import { groups, qualities } from "./schedule.mjs";
import data from "./results/reference.json" with { type: "json" };

test("the offline report and CSV are generated from the release measurements", () => {
    assert.equal(readFileSync("docs/index.html", "utf8"), render(data));
    assert.equal(readFileSync("docs/comparison.svg", "utf8"), summary(data));
    const text = csv(data);
    assert.equal(readFileSync("docs/summary.csv", "utf8"), text);
    assert.equal(text.trimEnd().split("\r\n").length, 1 + data.rows.length);
    assert.doesNotMatch(render(data), /<script [^>]*src=|<link .*stylesheet|<iframe|fetch\(/i);
    const fake = structuredClone(data);
    fake.environment.cpu = "</script><p>test</p>";
    assert(!render(fake).includes(fake.environment.cpu));
});

test("both READMEs give the numbers of the release measurements", () => {
    const stats = summarize(data, "all", 90);
    const [ours, theirs] = ["kotsubu", "v215"].map(engine => {
        const cpu = data.rows.filter(r => r.engine === engine && r.q === 90).flatMap(r => r.samples.map(s => s[0] / 1000));
        const mean = cpu.reduce((sum, ms) => sum + ms, 0) / cpu.length;
        return { share: stats[engine].ratio.toFixed(1), mean: mean.toFixed(1), fast: stats[engine].onTime, all: cpu.length };
    });
    const other = "wasm-image-optimization", version = data.environment.v215;
    const mib = entry => (data.bundles[entry].bytes / 1024 ** 2).toFixed(2);
    const wanted = {
        "README.md": [
            `At Q90, Kotsubu used ${ours.share}% of the source bytes, versus ${theirs.share}% for ${other} ${version}. ` +
            `A conversion took ${ours.mean} ms of CPU on average, versus ${theirs.mean} ms. ` +
            `${ours.fast === ours.all ? "All" : ours.fast + " of"} ${ours.all} requests finished within 10 ms of CPU, versus ${theirs.fast}.`,
            `about **${mib("lite")} MiB** with \`kotsubu/lite\` and **${mib("kotsubu")} MiB** with \`kotsubu\``,
        ],
        "README.ja.md": [
            `合計サイズはKotsubuで原本の${ours.share}%、${other} ${version}で${theirs.share}%になりました。` +
            `CPU時間の平均はKotsubuが${ours.mean}ms、${other}が${theirs.mean}msです。` +
            `10ms以内に終わったのは、Kotsubuが${ours.all}回中${ours.fast}回、${other}が${theirs.fast}回でした。`,
            `\`kotsubu/lite\` が約${mib("lite")}MiB、\`kotsubu\` が約${mib("kotsubu")}MiB`,
        ],
    };
    for (const [file, sentences] of Object.entries(wanted)) {
        const text = readFileSync(file, "utf8").replace(/\s+/g, " ");
        for (const sentence of sentences) assert(text.includes(sentence), file + " should say: " + sentence);
    }
});

test("the report works offline with all workloads, policies, metrics and quality tabs", async () => {
    const window = new Window({ settings: { disableJavaScriptEvaluation: true } });
    try {
        const { document } = window;
        document.write(render(data));
        const app = document.querySelector("script:not([type])").textContent;
        runInNewContext(app, { document });
        const get = id => document.getElementById(id);
        function choose(id, option) {
            const select = get(id);
            select.value = option;
            select.dispatchEvent(new window.Event("change"));
        }
        assert.equal(get("plot").querySelectorAll(".bar").length, 9);
        const measures = Array.from(get("metric").options, o => o.value);
        assert.equal(measures.length, 9);
        for (const group of ["all", ...groups]) {
            choose("group", group);
            assert.equal(get("image").options.length, group === "all" ? 48 : 8);
            for (const policy of ["keep", "kotsubu"]) {
                choose("policy", policy);
                for (const metric of measures) {
                    choose("metric", metric);
                    assert.equal(get("plot").querySelectorAll('[data-brand="' + policy + '"]').length, 3);
                    for (const el of get("plot").querySelectorAll(".track")) {
                        const value = parseFloat(el.style.getPropertyValue("--length"));
                        assert(value >= 0 && value <= 100, metric);
                    }
                    assert.doesNotMatch(get("plot").textContent, /undefined|NaN|Infinity/);
                }
                for (const q of qualities) {
                    document.querySelector('[data-q="' + q + '"]').click();
                    assert.equal(document.querySelector('[aria-pressed="true"]').dataset.q, String(q));
                    assert.equal(get("numbers").querySelector("th").textContent, "Q" + q);
                    const row = data.rows.find(r => r.id === get("image").value && r.engine === policy && r.q === q);
                    const item = data.cases.find(c => c.id === row.id);
                    const { ratio } = aggregate([{ ...row, input: item.bytes }], data.batchSize);
                    assert(get("individual").textContent.includes(ratio.toFixed(1) + "%"));
                }
            }
        }
        for (const label of document.querySelectorAll("label")) {
            assert(label.querySelector("select"));
            assert(label.firstChild.textContent.length <= 18);
        }
        for (const b of document.querySelectorAll("button")) assert(b.textContent.trim().length < 14);
        assert.doesNotMatch(document.body.innerText, /click here|please select|ください/i);
    } finally {
        await window.happyDOM.close();
    }
});
