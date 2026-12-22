import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";
import { runInNewContext } from "node:vm";
import { Window } from "happy-dom";
import { render } from "./report.mjs";
import { summary } from "./summary.mjs";
import { csv } from "./csv.mjs";
import { aggregate } from "./stats.mjs";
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
