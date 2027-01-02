// SVG files are drawn, or cleaned so that nothing in them can run or load
// something.
import assert from "node:assert/strict";
import { test } from "node:test";
import sharp from "sharp";
import { convert, metadata, optimize, KotsubuError } from "kotsubu";
import * as lite from "kotsubu/lite";
import { flat, movie, png } from "./inputs.mjs";

const code = expected => error => error instanceof KotsubuError && error.code === expected;
const bytes = text => new TextEncoder().encode(text), text = result => new TextDecoder().decode(result.data);
const file = (content, more = 'viewBox="0 0 80 32"') => bytes(`<svg xmlns="http://www.w3.org/2000/svg" ${more}>${content}</svg>`);
const vector = input => optimize(input, { format: "svg" });

test("a cleaned file keeps its text, but no scripts or links to other files", async () => {
    const letters = file('<text y="16">A B</text>');
    assert.equal((await vector(letters)).action, "original");
    const blank = (await convert(file(""), { quality: 100 })).data;
    assert.notDeepEqual((await convert(letters, { quality: 100 })).data, blank);
    for (const content of [
        '<script>noop()</script>', '<g onclick="noop()"/>', '<image href="https://example.invalid/noop"/>', '<image href="/noop"/>',
        '<a href="javascript:noop()"><rect/></a>', '<use href="noop.svg#a"/>', '<rect style="fill:url(//noop)"/>', '<rect fill="url(noop#a)"/>',
        '<style>@import "noop.css";</style>', '<style>rect { fill: url(noop) }</style>', '<foreignObject><iframe src="noop"/></foreignObject>',
        '<image href="data:text/html,noop"/>', '<animate onbegin="noop()"/>', '<?noop?>', '<!-- noop -->',
        '<rect xmlns:n="noop" n:a="noop"/>', '<n:noop xmlns:n="http://example.invalid/"/>',
    ]) {
        const result = await vector(file(content + "<path d='M1 2 9 9V2Z'/>"));
        assert.equal(result.action, "svg", content);
        assert.doesNotMatch(text(result), /noop/, content);
        assert.match(text(result), /<path d="M1 2 9 9V2Z"\/>/);
        // What has been cleaned stays as it is.
        assert.equal((await vector(result.data)).action, "original", content);
    }
});

test("an optimized SVG keeps the same static picture as the raster output", async () => {
    const shape = '<rect width="9" height="5"', still = file(shape + "/>");
    for (const motion of [
        '<animate attributeName="x" from="0" to="20" dur="2s" repeatCount="indefinite"/>',
        '<animateMotion path="M0 0L20 0" dur="2s"/>',
        '<animateTransform attributeName="transform" type="translate" from="0 0" to="20 0" dur="2s"/>',
        '<set attributeName="x" to="20" begin="1s"/>',
    ]) {
        const input = file(shape + ">" + motion + "</rect>");
        for (const entry of [{ convert, optimize }, lite]) {
            const result = await entry.optimize(input, { format: "svg" });
            assert.equal(result.action, "svg", motion);
            assert.deepEqual(result.data, still, motion);
            assert.deepEqual(await entry.convert(input), await entry.convert(still), motion);
        }
    }
});

test("CSS keyframes disappear without losing the static styles around them", async () => {
    const drawing = rule => file('<style>rect{fill:blue;animation:pulse 2s infinite}' + rule +
        'rect{stroke:red}</style><rect width="9" height="5"/>');
    const input = drawing("@keyframes pulse{from{opacity:1}50%,to{opacity:.5}}" +
        "@keyframes 'Bob\\'s pulse'{to{opacity:0}}");
    const result = await vector(input);
    assert.equal(result.action, "svg");
    assert.deepEqual(result.data, drawing(""));
    assert.deepEqual(await convert(input), await convert(drawing("")));
    assert.equal((await vector(result.data)).action, "original");

    const quoted = file('<style>rect[data-name="a,@keyframes pulse"]{fill:red}</style>' +
        '<rect data-name="a,@keyframes pulse" width="9" height="5"/>');
    assert.equal((await vector(quoted)).action, "original");
    assert.deepEqual(await convert(quoted), await convert(file('<rect fill="red" width="9" height="5"/>')));
});

test("a looping diagram keeps the dashed edge and the dot in their original places", async () => {
    const diagram = (rules, motion) => file('<style>.dot{fill:blue;animation:pulse 1s infinite}' + rules +
        '.edge{stroke:red;stroke-dasharray:6,3;animation:dash 2s linear infinite}</style>' +
        '<path id="line" class="edge" d="M4 12H68"/>' +
        '<circle class="dot" cx="12" cy="12" r="8"' + (motion ? ">" + motion + "</circle>" : "/>"));
    const input = diagram(
        '@-webkit-keyframes pulse{to{opacity:.5}}@keyframes pulse{to{opacity:0}}@keyframes dash{to{stroke-dashoffset:0}}' +
        '<![CDATA[@KEYFRAMES pulse{0%,100%{opacity:1}50%{opacity:.5}}]]>',
        '<animate attributeName="r" values="8;4;8" dur="1s" repeatCount="3"/>' +
        '<animateMotion dur="2s" repeatCount="indefinite"><mpath href="#line"/></animateMotion>' +
        '<animateTransform attributeName="transform" type="rotate" from="0 30 12" to="360 30 12" dur="1s" repeatDur="8s"/>');
    const still = diagram("", ""), plain = file('<path stroke="red" stroke-dasharray="6,3" d="M4 12H68"/>' +
        '<circle fill="blue" cx="12" cy="12" r="8"/>');
    for (const entry of [{ convert, optimize }, lite]) {
        const result = await entry.optimize(input, { format: "svg" });
        assert.deepEqual(result.data, still);
        assert.equal((await entry.optimize(result.data, { format: "svg" })).action, "original");
        const expected = await entry.convert(plain);
        assert.deepEqual(await entry.convert(input), expected);
        assert.deepEqual(await entry.convert(result.data), expected);
    }
});

test("a prefix or an entity can stand for something in an SVG file", async () => {
    const plain = '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 30 20"><g fill="red"><path d="M1 2 9 9V2Z"/><path d="M1 2h4"/></g></svg>';
    const prefix = plain.replaceAll("</", "</s:").replaceAll(/<(?=\w)/g, "<s:").replace("xmlns", "xmlns:s");
    const entity = `<!DOCTYPE svg [ <!ENTITY red "red"> ]>${plain.replace('"red"', '"&red;"')}`;
    const expected = await convert(bytes(plain), { width: 60 });
    assert.equal((await vector(bytes(plain))).action, "original");
    for (const source of [prefix, entity]) {
        assert.deepEqual(await convert(bytes(source), { width: 60 }), expected);
        assert.equal(text(await vector(bytes(source))), plain);
    }
});

test("an SVG can grow when the original is ineligible and both alternatives are larger", async () => {
    const word = "a".repeat(30);
    const source = bytes(`<!DOCTYPE svg [<!ENTITY word "${word}">]><svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 300 200">` +
        '<title>&word;&word;&word;&word;</title><circle r="50"/></svg>');
    for (const entry of [{ convert, optimize }, lite]) {
        const compact = await entry.optimize(source, { format: "svg" });
        assert.equal(compact.action, "svg");
        assert(compact.data.length > source.length);
        assert(text(compact).includes(word.repeat(4)));
        const jpeg = await entry.convert(source, { format: "jpeg" });
        assert(jpeg.data.length > source.length);
        assert.deepEqual(await entry.optimize(source, { format: "jpeg" }),
            compact.data.length <= jpeg.data.length ? compact : jpeg);
    }
});

test("SVG metadata measures a box even when its pixels would exceed the canvas limit", async () => {
    const scalable = file("<g/>", 'viewBox="0 0 80 40"');
    const fixed = file("<g/>", 'width="3000" height="2000"');
    for (const entry of [{ convert, metadata, optimize }, lite]) {
        for (const [input, bounds, originalWidth, originalHeight, width, height] of [
            [scalable, { width: 4096 }, 80, 40, 4096, 2048],
            [fixed, {}, 3000, 2000, 3000, 2000],
        ]) {
            assert.deepEqual(await entry.metadata(input, bounds), {
                format: "svg", contentType: "image/svg+xml", byteLength: input.length, frames: 1,
                originalWidth, originalHeight, width, height,
            });
            await assert.rejects(entry.convert(input, bounds), code("LIMIT_EXCEEDED"));
            assert.equal((await entry.optimize(input, bounds)).action, "original");
        }
    }
    const { width, height } = await convert(scalable, { width: 2048 });
    assert.deepEqual([width, height], [2048, 1024]);
});

test("the size of an SVG without a viewBox follows the turned shape through effects", async () => {
    for (const effect of ["", 'opacity=".5"', 'filter="opacity(.7)"']) {
        const input = file(`<g transform="matrix(1 -1 1 1 5 20)" ${effect}><path d="M0 0H10V10Z"/></g>`, "");
        for (const source of [input, (await vector(input)).data]) {
            const info = await metadata(source), picture = await convert(source, { format: "png" });
            assert.deepEqual([info.originalWidth, info.originalHeight], [25, 20], effect);
            assert.deepEqual([picture.width, picture.height], [25, 20], effect);
        }
    }
});

test("moving a shared fill to the root keeps attribute values intact", async () => {
    const shapes = '<rect aria-label="3 > 2" width="32" height="16" fill="#ff0000"/><circle cx="64" cy="16" r="12" fill="#ff0000"/>';
    for (const label of ["A > B", "A &gt; B", "A > B > C", "A"]) {
        const input = file(shapes, `viewBox="0 0 80 32" aria-label="${label}"`);
        const result = await vector(input);
        assert.equal(result.action, "svg");
        assert.ok(text(result).includes(` aria-label="${label.replaceAll("&gt;", ">")}" fill="#f00">`), text(result));
        assert.equal((await vector(result.data)).action, "original");
        assert.deepEqual(await convert(result.data, { format: "png" }), await convert(input, { format: "png" }));
    }
});

test("joining text across markup never writes a CDATA end in character data", async () => {
    for (const tag of ["text", "title", "desc"]) {
        const expected = file(`<${tag}>]]&gt;</${tag}>`);
        for (const content of ["]]<!-- gap -->>", "]]<![CDATA[>]]>", "]<!-- gap -->]<!-- gap -->&gt;"]) {
            const result = await vector(file(`<${tag}>${content}</${tag}>`));
            assert.deepEqual(result.data, expected, content);
            assert.equal((await vector(result.data)).action, "original");
        }
    }
});

test("a zero side of the viewBox hides the drawing and keeps the viewport size", async () => {
    const size = 'width="80" height="32"', blank = await convert(file("", size), { format: "png" });
    for (const box of ["0 0 80 0", "0 0 0 32", "5 3 0 0"]) {
        const input = file('<rect width="80" height="32" fill="red"/>', `${size} viewBox="${box}"`);
        assert.deepEqual(await convert(input, { format: "png" }), blank, box);
        const { width, height } = await metadata(input);
        assert.deepEqual([width, height], [80, 32], box);
    }
});

test("SVG files that are too large differ from damaged ones", async () => {
    const large = file("<g/>", 'width="3000" height="2000"');
    await assert.rejects(convert(large), code("LIMIT_EXCEEDED"));
    await assert.rejects(convert(file(" ".repeat(1 << 20))), code("LIMIT_EXCEEDED"));
    assert.equal((await convert(large, { width: 300 })).width, 300);
    assert.equal((await optimize(large)).action, "original");
    for (const damaged of ["<svg ", '<svg xmlns="http://www.w3.org/2000/svg">', '<svg xmlns="http://www.w3.org/2000/svg"><g></svg>',
        '<svg xmlns="http://www.w3.org/2000/svg"/><g/>', '<svg xmlns="http://www.w3.org/2000/svg" a="1" a="2"/>'])
        await assert.rejects(convert(bytes(damaged)), code("DECODE_FAILED"), damaged);
});

test("letters without a shape in the built-in font keep the vector", async () => {
    const unknown = file('<text y="16">A 日本語</text>');
    await assert.rejects(convert(unknown), code("UNSUPPORTED_FORMAT"));
    assert.equal((await optimize(unknown)).action, "original");
    const { width, height, originalWidth, originalHeight } = await metadata(unknown, { width: 40 });
    assert.deepEqual([width, height, originalWidth, originalHeight], [40, 16, 80, 32]);
    // They don't matter if nobody sees them.
    await convert(file('<title>日本語</title><g display="none"><text>日本語</text></g>'));
    const rect = '<rect width="20" height="20" fill="red"/>', red = await convert(file(rect));
    for (const hidden of [
        '<text y="16" visibility="hidden">日本語</text>', '<g opacity="0"><text y="16">日本語</text></g>',
        '<text y="16" fill="none">日本語</text>', '<text y="16"><tspan visibility="hidden">日本語</tspan></text>',
        '<text y="16"><tspan opacity="0"><tspan>日本語</tspan></tspan></text>',
    ]) {
        assert.deepEqual(await convert(file(rect + hidden)), red, hidden);
        assert.match(text(await vector(file(rect + hidden))), /日本語/);
    }
    // A stroke, a child with its own style or a clipping path can need the letters anyway.
    for (const visible of [
        '<text y="16" fill="none" stroke="red">日本語</text>',
        '<text y="16"><tspan opacity="0.5">日本語</tspan></text>',
        '<text y="16" visibility="hidden"><tspan visibility="visible">日本語</tspan></text>',
        '<text y="16" fill="none"><tspan fill="red">日本語</tspan></text>',
        '<clipPath id="c"><text y="16" fill="none">日本語</text></clipPath><rect width="30" height="20" clip-path="url(#c)"/>',
    ]) await assert.rejects(convert(file(visible)), code("UNSUPPORTED_FORMAT"), visible);
});

const html = (text, more = 'width="80" height="32"', attributes = "") => `<foreignObject ${more}><div xmlns="http://www.w3.org/1999/xhtml"${attributes}>${text}</div></foreignObject>`;
test("visible text in HTML is never lost without an error", async () => {
    const box = '<rect width="9" height="5"/>', lost = { code: "UNSUPPORTED_FORMAT", message: /HTML text.*htmlLabels: false/ };
    const inner = content => `<image width="80" height="32" href="data:image/svg+xml,${encodeURIComponent(text({ data: file(content) }))}"/>`;
    for (const visible of [
        html("A"), html('<p>A<br/><b class="a" style="color:#111">B</b></p>'), `<g><a href="https://example.com/">${html("A")}</a></g>`, html("A", ""), html("A", 'width="100%" height="5"'), html("A", 'width="0" height="0" style="overflow:visible"'),
        html("A", 'width="9" height="9" requiredFeatures="http://www.w3.org/TR/SVG11/feature#Extensibility"'), '<foreignObject width="9" height="9">A</foreignObject>', `<switch>${html("A")}</switch>`, `<switch><g>${html("A")}</g><text y="9">A</text></switch>`,
        `<style>.a { color: red } @keyframes b { to { opacity: 0 } }</style>${html("A")}`, inner(html("A")), html('<svg xmlns="http://www.w3.org/2000/svg"><text>A</text></svg>'), html('<a href="https://example.com/" title="B">A</a>'), `<!-- a --><n:a xmlns:n="http://example.com/n" n:b="c:d"/>${html("A")}`,
    ]) {
        const input = file(box + visible);
        await assert.rejects(convert(input), lost, visible);
        for (const options of [{}, { format: "svg" }, { format: "webp", width: 40 }]) {
            const result = await optimize(input, options);
            assert.deepEqual([result.action, result.data], ["original", input], visible);
        }
        await assert.rejects(optimize(input, { accept: ["webp"] }), lost, visible);
        assert.equal((await metadata(input)).width, 80);
    }
    // Nobody gets a file back that could run something.
    for (const harm of [
        '<script>noop()</script>', '<g onclick="noop()"/>', '<g ONCLICK="noop()"/>', '<image href="https://example.invalid/noop"/>', '<a href="javascript:noop()"><rect/></a>', '<style>@import "noop.css";</style>', '<style>rect { fill: url(noop) }</style>',
        "<style>@keyframes a { to { fill: url(noop) } }</style>", '<rect style="fill:url(//noop)"/>', '<animate onbegin="noop()"/>', '<set attributeName="href" to="javascript:noop()"/>', "<?noop?>", '<g cursor="url(noop)"/>', '<g xml:base="http://example.invalid/"/>',
        html("A", 'width="9" height="9"', ' onclick="noop()"'), html("A", 'width="9" height="9"', ' style="background:url(noop)"'), ...["script", "style", "img", "iframe", "form", "object"].map(name => html(`<${name}>A</${name}>`)), html('<a href="javascript:noop()">A</a>'), html('<a href="java&#115;cript:noop()">A</a>'),
    ]) await assert.rejects(optimize(file(box + harm + html("A"))), lost, harm);
});

test("text in HTML that nobody sees, or that has another text in its place, is left out as before", async () => {
    const box = '<rect width="9" height="5"/>', right = await convert(file(box));
    for (const hidden of [
        html(""), html(" \n"), html("&#160;"), html("<p><br/></p>"), "<foreignObject/>", html("<title>A</title>"), html("A", 'width="0" height="9"'), html("A", 'width="9" height="9" display="none"'), html("A", 'width="9" height="9" visibility="hidden"'), html("A", 'width="9" height="9" opacity="0"'),
        `<g style="display:none">${html("A")}</g>`, `<style>.a { opacity: 0 }</style><g class="a">${html("A")}</g>`, `<defs>${html("A")}</defs>`, `<symbol id="a">${html("A")}</symbol><use href="#a"/>`, html("A", 'width="9" height="9" requiredExtensions="http://example.com/a"'), `<title>${html("A")}</title>`,
    ]) {
        const input = file(box + hidden);
        assert.deepEqual((await convert(input)).data, right.data, hidden);
        assert.equal((await optimize(input, { format: "svg" })).action, "svg", hidden);
        assert.doesNotMatch(text(await optimize(input, { format: "svg" })), /foreignObject/, hidden);
    }
    const words = '<text y="16">A B</text>', labelled = file(`<switch>${html("A longer B", 'width="80" height="32" requiredFeatures="http://www.w3.org/TR/SVG11/feature#Extensibility"')}${words}</switch>`);
    assert.deepEqual((await convert(labelled)).data, (await convert(file(words))).data);
    assert.deepEqual((await optimize(labelled, { format: "svg" })).data, file(`<switch>${words}</switch>`));
});

test("variables in styles stand for their values", async () => {
    const draw = async content => (await convert(file(content), { format: "png", width: 160 })).data, box = (more, fill = "") => `<rect width="40" height="20" ${fill && `fill="${fill}"`} ${more}/>`;
    const sheet = css => `<style>${css}</style>`;
    for (const [content, right] of [
        // What Figma writes: nobody sets the variable.
        [box("", "var(--fill-0, black)"), box("", "#000")], [box("", "var(--fill-0, #f00)"), box("", "#f00")], [box('style="fill:var( --a , rgb(1, 200, 3) )"'), box("", "#01c803")],
        [`<g style="--a:#f00">${box("", "var(--a, blue)")}</g>`, box("", "#f00")], [`<g style="--a:#f00"><g style="--a:#0f0">${box("", "var(--a)")}</g></g>`, box("", "#0f0")],
        [sheet(":root { --a: #f00; --b: var(--a) } rect { fill: var(--b) }") + box(""), box("", "#f00")], [sheet("rect { fill: hsl(var(--a), 50%) } svg { --a: 120, 100% }") + box(""), box("", "hsl(120, 100%, 50%)")],
        [sheet("g { --a: #f00 } .b { --a: #00f } g { --a: #0f0 }") + `<g class="b">${box("", "var(--a)")}</g>`, box("", "#00f")], [sheet("g { --a: #f00 !important }") + `<g style="--a: #00f">${box("", "var(--a)")}</g>`, box("", "#f00")],
        // The value belongs to where it's set.
        [sheet(".a { --a: #f00; --b: var(--a) } .b { --a: #00f }") + `<g class="a"><g class="b">${box("", "var(--b)")}</g></g>`, box("", "#f00")],
        // Names have small and large letters, and can look like each other.
        [`<g style="--A:#f00;--aa:#00f">${box("", "var(--a, #0f0)")}</g>`, box("", "#0f0")],
        // Without a value, a property isn't set, and nothing else takes its place.
        [`<g fill="#f00">${box('style="fill:#00f;fill:var(--a)"')}</g>`, box("", "#f00")], [`<g style="--a:#f00"><g style="--a:initial">${box("", "var(--a, #00f)")}</g></g>`, box("", "#00f")], [`<g style="--a:#f00"><g style="--a:inherit">${box("", "var(--a, #00f)")}</g></g>`, box("", "#f00")],
        [`<g style="--a:5px">${box('opacity="var(--o, .5)" stroke="#00f" style="stroke-width:var(--a)"')}</g>`, box('opacity=".5" stroke="#00f" stroke-width="5"')], [box("", "var(--a, var(--b, var(--c, #f0f)))"), box("", "#f0f")], [box("", "var(--a,)"), box("")],
        // In a circle, and so many of them that there is no end
        [`<g style="--a:var(--b);--b:var(--a)">${box("", "var(--a, #0ff)")}</g>`, box("", "#0ff")],
        // A symbol takes over what is around the use element.
        ...['<symbol id="s">B</symbol>', '<g id="s" opacity="1">B</g>'].map(s => [`<defs style="--a:#f00">${s.replace("B", box("", "var(--a, #00f)"))}</defs><use href="#s" style="--a:#0f0"/><use href="#s" y="10"/>`, box("", "#0f0") + box('y="10"', "#00f")]),
        [`<defs><g id="s">${box("", "var(--a)")}</g><g id="t"><use href="#s"/></g></defs><g style="--a:#f00"><use href="#t"/></g>`, box("", "#f00")],
        [`<linearGradient id="a" style="--a:#f00"><stop stop-color="var(--a)"/></linearGradient><g style="--b:url(#a)">${box("", "var(--b)")}</g>`, box("", "#f00")],
        [`<g style="--s:0 0 2px #f00">${box('style="filter:drop-shadow(var(--s))"')}</g>`, box('style="filter:drop-shadow(0 0 2px #f00)"')],
    ]) assert.deepEqual(await draw(content), await draw(right), content);
    // The cleaned file keeps them.
    assert.match(text(await vector(file(`<g style="--a:#f00">${box("", "var(--a)")}</g><!-- -->`))), /style="--a:#f00".*fill="var\(--a\)"/);
    assert.doesNotMatch(text(await vector(file(`<g style="--a:url(https://example.invalid/)">${box("", "var(--a)")}</g>`))), /example/);
    // Each doubles the one before.
    const many = Array.from({ length: 15 }, (_, i) => `--v${i + 1}:var(--v${i}) var(--v${i})`).join(";");
    await assert.rejects(convert(file(`<g style="--v0:abcdefgh;${many}">${box("", "var(--v15)")}</g>`)), code("LIMIT_EXCEEDED"));
});

test("a badge keeps the width and opacity of its label when the words have their own styles", async () => {
    const badge = (place, opacity, adjust, words) => file('<rect width="80" height="32" rx="4" fill="#326"/>' +
        `<g ${place} text-anchor="middle" font-size="110" fill="white"><text ${opacity} x="350" y="160" ` +
        `textLength="500" lengthAdjust="${adjust}">${words}</text></g>`);
    for (const adjust of ["spacing", "spacingAndGlyphs"]) {
        const plain = badge('transform="translate(5 4) scale(.1)"', 'opacity=".5"', adjust, "build 87");
        const expected = await convert(plain, { format: "png" });
        for (const offset of ["5px,4px", "6.25%,12.5%"]) {
            const input = badge(`style="transform:translate(${offset}) scale(.1)"`, "", adjust,
                '<tspan opacity=".5">build<tspan> 87</tspan></tspan>');
            assert.deepEqual(await convert(input, { format: "png" }), expected);
            assert.deepEqual(await convert((await vector(input)).data, { format: "png" }), expected);
        }
    }
});

test("spaces between parts of a text stay", async () => {
    const spaced = file('<text y="16"><tspan>A</tspan> <tspan>B</tspan></text>'), result = await optimize(spaced, { format: "svg" });
    assert.match(text(result), /A<\/tspan> <tspan>B/);
    assert.notDeepEqual(await convert(spaced, { quality: 100 }), await convert(file('<text y="16"><tspan>A</tspan><tspan>B</tspan></text>'), { quality: 100 }));
});

test("two stops of a gradient that are extremely close make a sharp edge", async () => {
    const first = 'red" stop-opacity=".5', last = 'blue" stop-opacity=".9', area = (color, more) => `<rect ${more} fill="${color.replace("stop", "fill")}"/>`;
    const pixels = content => convert(file(content), { format: "png" });
    // The centers of column 20 and of the pixel at (20, 9) are exactly at the first stop, all others are far from both. Offsets that
    // are the same as floats are equal, and then this place has the color of the last stop.
    const everything = area(last, 'width="80" height="32"');
    const edge = async x => pixels(area(first, `width="${x}" height="32"`) + area(last, `x="${x}" width="${80 - x}" height="32"`));
    const point = await pixels(area(first, 'x="20" y="9" width="1" height="1"') + area(last, 'width="80" height="9"') + area(last, 'y="10" width="80" height="22"') +
        area(last, 'y="9" width="20" height="1"') + area(last, 'x="21" y="9" width="59" height="1"'));
    for (const start of [0, 0.5]) for (const step of [1e-7, 1e-9, 1e-15, 1e-37, 1e-40, 1e-300]) for (const colors of ["sRGB", "linearRGB"]) {
        const end = start + step, same = Math.fround(end) === start, fill = '<rect width="80" height="32" fill="url(#a)"/>';
        const stops = `color-interpolation="${colors}" gradientUnits="userSpaceOnUse"><stop offset="${start}" stop-color="${first}"/><stop offset="${end}" stop-color="${last}"/>`;
        const name = `stops at ${start} and ${end}, ${colors}`;
        assert.deepEqual(await pixels(`<linearGradient id="a" x1="${20.5 - 64 * start}" x2="${84.5 - 64 * start}" ${stops}</linearGradient>` + fill), await edge(same ? 20 : 21), name);
        if (!start) assert.deepEqual(await pixels(`<radialGradient id="a" cx="20.5" cy="9.5" r="64" ${stops}</radialGradient>` + fill), same ? await pixels(everything) : point, name);
    }
});

test("pictures inside of SVG files are drawn", async () => {
    const gray = color => file(`<rect x="10" y="4" width="48" height="24" fill="${color}"/>`);
    const inside = (type, data, more = "") => file(`<image x="10" y="4" width="48" height="24" href="data:${type};base64,${Buffer.from(data).toString("base64")}"${more}/>`);
    const near = async (a, b, most) => {
        const [x, y] = await Promise.all([a, b].map(async s => (await convert(s, { format: "png" })).data));
        assert.equal(x.length > 0, y.length > 0);
        // Files with the same few colors have nearly the same size.
        assert(Math.abs(x.length - y.length) <= most, `${x.length} ${y.length}`);
    };
    for (const [type, data] of [["image/png", flat.gray(48, 24)], ["image/jpeg", flat.jpeg(48, 24)], ["image/jpg", flat.progressive(96, 48)],
        ["image/gif", flat.gif(48, 24)], ["image/webp", flat.webp(48, 24)]]) {
        await near(inside(type, data), gray("#4d4d4d"), 60);
        const kept = await vector(inside(type, data));
        assert.equal(kept.action, "original", type);
    }
    // The first frame, a picture that is much larger than its place, and one
    // that is damaged
    await convert(inside("image/gif", movie()));
    await convert(inside("image/png", png(1200, 600)));
    assert.deepEqual(await convert(inside("image/png", png().subarray(0, 60))), await convert(file("")));
});

test("SVG files inside of SVG files are drawn like svg elements, and know nothing of the document around them", async () => {
    const own = '<defs><linearGradient id="a"><stop stop-color="#2040c0"/><stop offset="1" stop-color="#20c060"/></linearGradient></defs><style>.b{stroke:#111;stroke-width:3}</style><rect class="b" x="3" y="3" width="24" height="14" fill="url(#a)"/><circle cx="24" cy="14" r="5"/>';
    const escaped = (inner, more) => encodeURIComponent(`<svg xmlns="http://www.w3.org/2000/svg" ${more}>${inner}</svg>`).replaceAll("'", "%27"), base64 = (inner, more) => Buffer.from(`<svg xmlns="http://www.w3.org/2000/svg" ${more}>${inner}</svg>`).toString("base64");
    const pixels = async content => (await sharp(Buffer.from((await convert(file(content), { format: "png" })).data)).ensureAlpha().raw().toBuffer());
    const same = async (a, b, what, most = 2) => { const [x, y] = [await pixels(a), await pixels(b)]; assert.equal(x.length, y.length, what); let far = 0; for (let i = 0; i < x.length; i++) far = Math.max(far, Math.abs(x[i] - y[i])); assert(far <= most, `${what}: ${far}`); };
    const blank = await pixels(""), view = 'viewBox="0 0 30 20"';
    // The document around it has the same id and the same class, and other usual values.
    const around = content => `<defs><linearGradient id="a"><stop stop-color="red"/></linearGradient></defs><style>.b{stroke:#f0f}image{fill:red}</style><g fill="red" stroke="lime" stroke-width="5" font-size="40">${content}</g>`;
    for (const [what, place, shown = `x="20" y="5" width="30" height="20" ${view}`, more = ""] of [
        ["its own size", 'x="20" y="5"', undefined, 'width="30" height="20"'],
        ["larger", 'x="5" y="1" width="45" height="30"', `x="5" y="1" width="45" height="30" ${view}`],
        ["another shape", 'x="5" y="1" width="60" height="30"', `x="5" y="1" width="60" height="30" ${view}`],
        ["cut off", 'x="5" y="1" width="60" height="20" preserveAspectRatio="xMinYMax slice"', `x="5" y="1" width="60" height="20" preserveAspectRatio="xMinYMax slice" ${view}`],
        ["stretched", 'x="5" y="1" width="60" height="20" preserveAspectRatio="none"', `x="5" y="1" width="60" height="20" preserveAspectRatio="none" ${view}`],
        ["turned", 'x="20" y="5" width="30" height="20" transform="rotate(20 35 15)"', `x="20" y="5" width="30" height="20" ${view} transform="rotate(20 35 15)"`],
    ]) {
        const wanted = `<svg ${shown}>${own}</svg>`;
        for (const [way, url] of [["escaped", "image/svg+xml;utf8," + escaped(own, more ? `${view} ${more}` : view)], ["base64", "image/svg+xml;base64," + base64(own, more ? `${view} ${more}` : view)], ["capitals", "image/SVG+XML;charset=utf-8;base64," + base64(own, more ? `${view} ${more}` : view)]]) {
            const found = around(`<image ${place} href="data:${url}"/>`);
            await same(found, wanted, `${what}, ${way}`);
            assert.equal((await vector(file(found))).action, "original");
        }
        assert(!(await pixels(wanted)).equals(blank));
    }
    const link = more => `data:image/svg+xml;base64,${base64(own, view)}"${more}`, image = more => `<image x="20" y="5" width="30" height="20" href="${link(more)}/>`, nested = more => `<g${more}><svg x="20" y="5" width="30" height="20" ${view}>${own}</svg></g>`;
    for (const more of [' opacity=".4"', ' clip-path="url(#c)"', ' mask="url(#m)"', ' filter="url(#f)"', ' style="mix-blend-mode:multiply"', ' visibility="hidden"']) {
        const defs = '<defs><clipPath id="c"><circle cx="35" cy="15" r="9"/></clipPath><mask id="m" maskUnits="userSpaceOnUse" width="80" height="32"><rect width="40" height="32" fill="#888"/></mask><filter id="f" filterUnits="userSpaceOnUse" width="80" height="32"><feGaussianBlur stdDeviation="2"/></filter></defs><rect width="40" height="32" fill="#fc8"/>';
        await same(defs + image(more), defs + nested(more.replace("visibility", 'display="none" visibility')), more);
    }
    // Used several times, as a pattern, and as a picture in a filter
    await same(`<defs><g id="i">${image("")}</g></defs><use href="#i" x="-18"/><use href="#i" x="20" y="3"/>`, `<g transform="translate(-18)">${nested("")}</g><g transform="translate(20 3)">${nested("")}</g>`, "used");
    await same(`<pattern id="p" patternUnits="userSpaceOnUse" width="30" height="20"><image width="30" height="20" href="${link("")}/></pattern><rect width="80" height="32" fill="url(#p)"/>`, [0, 30, 60].flatMap(x => [0, 20].map(y => `<svg x="${x}" y="${y}" width="30" height="20" ${view}>${own}</svg>`)).join(""), "a pattern", 40);
    // What is mixed with something in it isn't mixed with what is behind it.
    const mixed = '<rect width="30" height="20" fill="#08f" style="mix-blend-mode:multiply"/>';
    await same(`<rect width="80" height="32" fill="#fc8"/><image x="20" y="5" width="30" height="20" href="data:image/svg+xml;base64,${base64(mixed, view)}"/>`, '<rect width="80" height="32" fill="#fc8"/><rect x="20" y="5" width="30" height="20" fill="#08f"/>', "mixed");
    // Without any size, it takes that of its place. Other pictures in it are drawn, but no third SVG file.
    await same(`<image x="20" y="5" width="30" height="20" href="data:image/svg+xml;base64,${base64('<rect width="50%" height="100%"/>', "")}"/>`, '<rect x="20" y="5" width="15" height="20"/>', "no size");
    const gray = `<image width="30" height="20" href="data:image/png;base64,${Buffer.from(flat.gray(30, 20)).toString("base64")}"/>`;
    await same(`<image x="20" y="5" width="30" height="20" href="data:image/svg+xml;base64,${base64(gray, view)}"/>`, `<g transform="translate(20 5)">${gray}</g>`, "a PNG file in it");
    const third = `<image width="30" height="20" href="data:image/svg+xml;base64,${base64(own, view)}"/>`;
    assert.deepEqual(await pixels(`<image width="30" height="20" href="data:image/svg+xml;base64,${base64(third, view)}"/>`), blank);
    for (const damaged of ["", "<svg", "<g/>", '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 0 9"/>']) assert.deepEqual(await pixels(`<image width="30" height="20" href="data:image/svg+xml;base64,${Buffer.from(damaged).toString("base64")}"/>`), blank, damaged);
});

test("SVG files inside of SVG files are cleaned, too", async () => {
    const shape = '<path d="M1 2 9 9V2Z"/>', inside = inner => file(`<image width="9" height="9" href="data:image/svg+xml,${encodeURIComponent(`<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 9 9">${inner}</svg>`).replaceAll("'", "%27")}"/>`);
    for (const inner of ["<script>noop()</script>", '<g onclick="noop()"/>', '<image href="https://example.invalid/noop"/>', "<style>@import 'noop.css';</style>", `<image href="data:image/svg+xml,${encodeURIComponent('<svg xmlns="http://www.w3.org/2000/svg"><script>noop()</script></svg>')}"/>`]) {
        const result = await vector(inside(inner + shape)), found = Buffer.from(/base64,([^"]*)"/.exec(text(result))[1], "base64").toString();
        assert.equal(result.action, "svg", inner);
        assert.match(found, /<path d="M1 2 9 9V2Z"\/>/);
        assert.doesNotMatch(found, /noop/, inner);
        assert.equal((await vector(result.data)).action, "original", inner);
        assert.deepEqual(await convert(result.data, { format: "png" }), await convert(inside(shape), { format: "png" }), inner);
    }
});

test("many SVG files inside of one, and those that take long, stop at the same limit as everything else", async () => {
    const url = inner => `data:image/svg+xml,${encodeURIComponent(`<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 9 9">${inner}</svg>`).replaceAll("'", "%27")}`, small = url('<circle cx="4" cy="4" r="4"/>');
    const drawn = await convert(file(Array.from({ length: 800 }, (_, i) => `<image x="${i % 40 * 2}" y="${Math.floor(i / 40)}" width="3" height="3" href="${small}"/>`).join("")), { format: "png" });
    assert.notDeepEqual(drawn, await convert(file(""), { format: "png" }));
    for (const [what, content] of Object.entries({
        "many uses": `<defs><image id="a" width="80" height="32" href="${url(`<filter id="f"><feTurbulence baseFrequency=".1" numOctaves="9"/></filter>${'<rect width="9" height="9" filter="url(#f)"/>'.repeat(20)}`)}"/>${["b", "c", "d", "e"].map((id, i) => `<g id="${id}">${`<use href="#${"abcd"[i]}"/>`.repeat(9)}</g>`).join("")}</defs><use href="#e"/>`,
    })) {
        const start = performance.now();
        await assert.rejects(convert(file(content), { format: "png", width: 300 }), code("LIMIT_EXCEEDED"), what);
        assert(performance.now() - start < 30000, `${what}: ${performance.now() - start}`);
    }
});

test("an animated picture inside of an SVG file keeps its frames, and pixels show the first one", async () => {
    const colors = [[200, 20, 30], [10, 90, 220], [20, 180, 60]], frames = colors.map(color => Buffer.concat(Array(8 * 6).fill(Buffer.from(color))));
    const film = () => sharp(Buffer.concat(frames), { raw: { width: 8, height: 18, channels: 3, pageHeight: 6 } }), delay = [50, 50, 50];
    const gif = await film().gif({ delay }).toBuffer(), webp = await film().webp({ lossless: true, delay }).toBuffer(), apng = (await convert(gif, { format: "png" })).data;
    const base64 = data => Buffer.from(data).toString("base64"), inside = (type, data, more = "") => file(`${more}<image x="8" width="40" height="30" href="data:image/${type};base64,${base64(data)}"/>`);
    const first = await sharp(frames[0], { raw: { width: 8, height: 6, channels: 3 } }).png().toBuffer(), last = await sharp(frames[2], { raw: { width: 8, height: 6, channels: 3 } }).png().toBuffer();
    for (const entry of [{ convert, optimize, metadata }, lite]) {
        const pixels = input => entry.convert(input, { format: "webp", quality: 100 }), expected = await pixels(inside("png", first));
        assert.notDeepEqual(await pixels(inside("png", last)), expected);
        for (const [type, data] of Object.entries({ gif, png: apng, webp })) {
            assert.equal((await entry.metadata(data)).frames, 3, type);
            const input = inside(type, data), kept = await entry.optimize(input, { format: "svg" });
            assert.equal(kept.action, "original", type);
            assert.deepEqual(Buffer.from(kept.data), Buffer.from(input), type);
            const cleaned = await entry.optimize(inside(type, data, "<script>noop()</script>"), { format: "svg" });
            assert.equal(cleaned.action, "svg", type);
            assert(text(cleaned).includes(base64(data)), type);
            assert.deepEqual(await pixels(input), expected, type);
        }
    }
});

test("both entries draw SVG files in the same way", async () => {
    const drawing = file('<defs><linearGradient id="a"><stop stop-color="red"/><stop offset="1" stop-color="blue"/></linearGradient>' +
        '<filter id="b"><feGaussianBlur stdDeviation="2"/></filter></defs>' +
        '<g filter="url(#b)"><circle cx="16" cy="16" r="12" fill="url(#a)" stroke="lime" stroke-dasharray="4 2"/></g><text x="40" y="20">Kotsubu</text>');
    for (const options of [{}, { quality: 100 }, { width: 40 }, { format: "jpeg" }])
        assert.deepEqual(await lite.convert(drawing, options), await convert(drawing, options));
    assert.deepEqual(await lite.optimize(drawing, { format: "svg" }), await optimize(drawing, { format: "svg" }));
    assert.deepEqual(await lite.metadata(drawing), await metadata(drawing));
});

test("a shape is mixed with what is behind it, also inside of a frame, but not inside of a clip path", async () => {
    const shape = '<rect width="20" height="20" fill="#581165" style="mix-blend-mode:color-dodge"/>', behind = '<rect width="20" height="20" fill="#ab2"/>';
    const at = async (inside, x, y) => {
        const { data } = await convert(file(behind + inside, 'viewBox="0 0 20 20" width="20" height="20"'), { format: "png" });
        return [...(await sharp(data).ensureAlpha().raw().toBuffer()).subarray(4 * (20 * y + x)).subarray(0, 4)];
    };
    const mixed = [255, 200, 56, 255];
    assert.deepEqual(await at(shape, 7, 7), mixed);
    for (const [name, frame] of Object.entries({
        "whole pixels": `<svg x="2" y="2" width="12" height="12">${shape}</svg>`,
        "parts of pixels": `<svg x="2.5" y="2.5" width="12" height="12">${shape}</svg>`,
        "a turned frame": `<g transform="rotate(20 8 8)"><svg x="2" y="2" width="12" height="12">${shape}</svg></g>`,
        "a symbol": `<symbol id="s">${shape}</symbol><use href="#s" x="2.5" y="2.5" width="12" height="12"/>`,
        "two frames": `<svg x="2.5" y="2.5" width="12" height="12"><svg x=".2" y=".2" width="11" height="11">${shape}</svg></svg>`,
    })) assert.deepEqual(await at(frame, 7, 7), mixed, name);
    // The word is found at any place in the file.
    for (let n = 1; n <= 17; n++) assert.deepEqual(await at(`<g id="${"m".repeat(n)}"/><svg x="2.5" y="2.5" width="12" height="12">${shape.replace("mix-b", "Mix-B")}</svg>`, 7, 7), mixed, `${n} letters before`);
    // Half of a pixel at the edge shows what is behind the frame.
    for (const [i, v] of (await at(`<svg x="2.5" y="2" width="12" height="12">${shape.replace("<rect", '<rect x="-5"')}</svg>`, 2, 7)).entries()) assert(Math.abs(v - [212.5, 193.5, 45, 255][i]) <= 1, `${v} at ${i}`);
    for (const size of [12, 20]) assert.deepEqual(await at(`<clipPath id="c"><rect width="${size}" height="${size}"/></clipPath><g clip-path="url(#c)">${shape}</g>`, 7, 7), [88, 17, 101, 255], `a clip path of ${size} pixels`);
});
