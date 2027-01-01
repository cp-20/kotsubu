import assert from "node:assert/strict";
import { test } from "node:test";
import { convert, optimize, metadata, warmUp, KotsubuError, MAX_INPUT_BYTES } from "kotsubu";
import * as lite from "kotsubu/lite";
import { movie, png, stream, svg } from "./inputs.mjs";
import { gifOf, padded } from "./screens.mjs";

const webp = x => assert.equal(Buffer.from(x.data).toString("ascii", 8, 12), "WEBP");
const throwsCode = (fn, code) => assert.rejects(fn, e => e instanceof KotsubuError && e.code === code);
const size = x => [x.width, x.height, x.frames];

test("typed views respect offsets, options preserve aspect ratio, defaults make WebP", async () => {
    const input = png(), boxed = Buffer.concat([Buffer.alloc(31), input, Buffer.alloc(33)]);
    const bytes = boxed.subarray(31, 31 + input.length);
    const a = await convert(bytes, { width: 20, height: 19 });
    webp(a);
    assert.deepEqual(size(a), [20,13,1]);
    assert.equal(a.format,"webp");
    assert.equal(a.contentType, "image/webp");
    assert.equal(a.action, "encoded");
    const b = await lite.convert(Uint8Array.from(input).buffer, { width:20, quality:"auto" });
    assert.deepEqual(a, b);
    assert.deepEqual(size(await convert(bytes, { width: 1000 })), [60,40,1]);
    assert.deepEqual(size(await metadata(bytes, { height:10 })), [15,10,1]);
    const info = await metadata(bytes);
    assert.deepEqual(info, { format:"png", contentType:"image/png", byteLength:input.length,
        width:60, height:40, originalWidth:60, originalHeight:40, frames:1 });
    assert.deepEqual(bytes, input);
});

test("Q100 WebP is VP8L, including after a resize", async () => {
    const r = await convert(png(), { height:10, quality:100 });
    webp(r);
    assert(Buffer.from(r.data).includes(Buffer.from("VP8L")));
    assert.deepEqual(size(r), [15,10,1]);
});

test("optimize compares actual byte lengths and returns the original on a tie", async () => {
    const source = png(512,400,true);
    const out = await optimize(source, { width:64 });
    assert.equal(out.action, "encoded");
    assert.ok(out.data.byteLength < source.length);
    assert.deepEqual(out,await convert(source,{width:64}));
    const tiny = (await convert(png(4,4), { quality:100 })).data;
    const encoded = await convert(tiny, {quality:100});
    assert.equal(encoded.data.length, tiny.length);
    const unchanged = await optimize(tiny,{quality:100});
    assert.equal(unchanged.action,"original");
    assert.deepEqual(unchanged.data,tiny);
    assert.equal(unchanged.contentType,"image/webp");
    assert.equal(unchanged.width,undefined);
});

test("output type describes the bytes, including a retained GIF and a compact SVG", async () => {
    const gif=movie();
    const raw=await convert(gif);
    assert.deepEqual(size(raw),[2,2,3]);
    assert.ok(Buffer.from(raw.data).includes(Buffer.from("ANIM")));
    const kept=await optimize(gif);
    assert.equal(kept.action,"original");
    assert.equal(kept.contentType,"image/gif");
    assert.deepEqual(kept.data,gif);
    const small=await optimize(svg,{format:"svg"});
    assert.equal(small.format,"svg");
    assert.equal(small.action,"svg");
    assert.ok(small.data.length < svg.length);
    assert.equal(small.contentType,"image/svg+xml");
    assert.deepEqual(size(await convert(svg,{width:24,height:24})),[24,16,1]);
});

test("animated images stay animated or raise an explicit conversion error",async()=>{
    for(const format of ["png","webp","avif"]){
        const output=await convert(movie(),{format});
        assert.equal(output.frames,3);
        assert.equal((await metadata(output.data)).frames,3);
        if (format === "png") assert.equal((await lite.convert(output.data)).frames,3);
    }
    await throwsCode(()=>convert(movie(),{format:"jpeg"}),"UNSUPPORTED_CONVERSION");
    assert.equal((await optimize(movie(),{format:"jpeg"})).action,"original");
});

test("full and lite share the same raster conversions", async () => {
    for (const format of ["jpeg", "baseline-jpeg", "png", "webp"]) {
        const a=await convert(png(),{format});
        const b=await lite.convert(png(),{format});
        assert.deepEqual(a,b);
        assert.equal(a.format,format==="baseline-jpeg"?"jpeg":format);
        assert.deepEqual(size(await lite.metadata(a.data)),[60,40,1]);
    }
    const avif=await convert(png(),{format:"avif"});
    assert.deepEqual(size(await convert(avif.data)),[60,40,1]);
    await throwsCode(()=>lite.convert(avif.data),"UNSUPPORTED_FORMAT");
    await throwsCode(()=>lite.convert(png(),{format:"avif"}),"UNSUPPORTED_FORMAT");
});

test("WebP quality 1–100 respects bounds, frame counts and the original byte budget", async () => {
    const photo = png(105, 67, true);
    const sources = [
        photo, png(1, 111), png(119, 1), movie(),
        (await convert(photo, { format: "jpeg" })).data,
        (await convert(photo, { quality: 100 })).data,
    ];
    for (const input of sources) {
        const info = await metadata(input);
        const copy = Uint8Array.from(input);
        for (let quality = 1; quality <= 100; quality++) {
            const width = 1 + (quality * 29) % 110;
            const height = 1 + (quality * 13) % 110;
            const options = { width, height, quality };
            const [fixed, smallest, common] = await Promise.all([
                convert(input, options), optimize(input, options), lite.convert(input, options),
            ]);
            assert.deepEqual(fixed, common);
            assert(fixed.width > 0 && fixed.width <= Math.min(info.width, width));
            assert(fixed.height > 0 && fixed.height <= Math.min(info.height, height));
            assert.equal(fixed.frames, info.frames);
            assert.equal(fixed.contentType, "image/webp");
            const keep = copy.length <= fixed.data.length;
            assert.equal(smallest.action, keep ? "original" : "encoded");
            assert.deepEqual(smallest.data, keep ? copy : fixed.data);
        }
        assert.deepEqual(Uint8Array.from(input), copy);
    }
});

test("an animation that gets a single byte smaller replaces the original", async () => {
    for (const quality of [1, 80, 95, 100]) {
        const { data } = await convert(movie(), { quality });
        for (const [size, action] of [[data.length, "original"], [data.length + 1, "encoded"]]) {
            const file = padded(movie(), size), result = await optimize(file, { quality });
            assert.equal(file.length, size);
            assert.equal(result.action, action, `quality ${quality}, ${size} bytes`);
            assert.deepEqual(result.data, action === "encoded" ? data : new Uint8Array(file));
        }
    }
});

// The last frame but one leaves a hole in the canvas here, so the conversion starts again in another way. That file can be
// smaller than what was there before the hole, so optimize() has to wait for the end.
test("optimize() also takes the smaller file if a GIF animation has a hole in a late frame", async () => {
    const colors = Array.from({ length: 256 }, (_, i) => i ? i === 1 ? [0, 0, 255] : [i, i, i] : [255, 0, 0]);
    let smaller = 0;
    for (const n of [34, 35, 36, 60]) for (const same of [1, 4]) {
        const index = i => Math.floor(i / same) % 2, gif = gifOf(1, 1, colors, Array.from({ length: n }, (_, i) =>
            ({ x: 0, y: 0, w: 1, h: 1, delay: 10, indices: [index(i)], gone: i === n - 2 ? 2 : 1, none: i === n - 1 ? index(i) : undefined })));
        const { data } = await convert(gif, { quality: 80 }), rest = data.length + 1 - gif.length;
        for (const file of [gif, ...rest > 4 ? [padded(gif, data.length + 1)] : []]) {
            const best = await optimize(file, { quality: 80 }), right = data.length < file.length ? data : new Uint8Array(file);
            assert.deepEqual(best.data, right, `${n} frames, a new color after ${same}: ${best.data.length} bytes instead of ${right.length}`);
            smaller += right === data;
        }
    }
    assert.ok(smaller > 4);
});

test("warmUp can convert its pictures in both entries and does not change other results", async () => {
    const run = () => Promise.all([png(), movie(), svg].map(input => optimize(input, { width: 24 })));
    const before = await run();
    assert.equal(await warmUp(), undefined);
    assert.deepEqual(await run(), before);
    const [during] = await Promise.all([run(), warmUp(), lite.warmUp()]);
    assert.deepEqual(during, before);
    await Promise.all([warmUp({ format: "auto" }), warmUp({ format: "avif" }), warmUp({}), lite.warmUp({ format: "auto" }), lite.warmUp({ format: "png" })]);
    assert.deepEqual(await run(), before);
    for (const options of [null, 3, "auto", { format: "bmp" }, { format: "svg" }, { width: 9 }, { quality: 80 }, { accept: ["avif"] }])
        await throwsCode(() => warmUp(options), "INVALID_OPTIONS");
    await throwsCode(() => lite.warmUp({ format: "avif" }), "UNSUPPORTED_FORMAT");
});

test("options and invalid inputs fail before encoding",async()=>{
    for (const opts of [{quality:0},{quality:101},{width:8193},{height:1.1},{width:"20"},
        {quality:NaN},null,{format:"bmp"},{format:"svg"},{widht:3},{q:90}])
        await throwsCode(()=>convert(png(),opts),"INVALID_OPTIONS");
    await throwsCode(()=>optimize(png(),{format:"svg"}),"UNSUPPORTED_CONVERSION");
    await throwsCode(()=>metadata(png(),{quality:88}),"INVALID_OPTIONS");
    await throwsCode(()=>convert("https://example.org/"),"INVALID_INPUT");
    await throwsCode(()=>convert(new Uint8Array()),"INVALID_INPUT");
    await throwsCode(()=>optimize(new Uint8Array([1,2,3])),"UNSUPPORTED_FORMAT");
    await throwsCode(()=>optimize(png().subarray(0,18)),"DECODE_FAILED");
    assert.equal(MAX_INPUT_BYTES,33554432);
    await throwsCode(()=>convert(new Uint8Array(MAX_INPUT_BYTES+1)),"LIMIT_EXCEEDED");
    webp(await convert(png()));
});

test("a retained vector is never substituted for a failed mandatory raster conversion",async()=>{
    const data=new TextEncoder().encode('<svg xmlns="http://www.w3.org/2000/svg" width="16" height="16"><script>alert(1)</script><path d="M0 0 H12 V10 Z"/></svg>');
    const result = await optimize(data);
    assert.notEqual(result.action, "original");
    if (result.format === "svg") assert.doesNotMatch(new TextDecoder().decode(result.data), /<script/i);
    webp(await convert(data));
});

test("concurrent calls and byte streams preserve independent results",async()=>{
    const bytes=png(320,240,true);
    const many=Array.from({length:12},(_,i)=>({width:36+i,height:40,quality:i%2?100:95}));
    const ref=await Promise.all(many.map(p=>optimize(bytes,p)));
    const actual=await Promise.all(many.map(p=>optimize(stream(bytes,4000),p)));
    assert.deepEqual(actual,ref);
    const slow=stream(bytes,1<<14);
    assert.deepEqual(await convert(slow),await convert(bytes));
    assert.equal(slow.locked,false);
    assert.deepEqual(await metadata(stream(movie(),1)), await metadata(movie()));
});

test("slow PNG, JPEG and animated GIF streams match the buffered optimizer", async () => {
    const noisy = png(384, 320, true);
    const jpeg = (await convert(noisy, { format: "baseline-jpeg", quality: 95 })).data;
    const gif = movie();
    // Hundreds of 255-byte comment blocks before the trailer span multiple reads.
    const block = Buffer.alloc(256, 65);
    block[0] = 255;
    const commented = Buffer.concat([
        gif.subarray(0, -1), Buffer.from([0x21, 0xfe]), ...Array(300).fill(block),
        Buffer.from([0, 0x3b]),
    ]);
    // Our own reader wants the start of a JPEG file at once, and this one has more bytes in front.
    const late = Buffer.concat([Buffer.alloc(9, 255), jpeg]);
    for (const input of [noisy, jpeg, late, commented]) {
        assert(input.byteLength > 32768);
        for (const quality of [90, 100]) {
            const bounds = { width: 96, height: 96, quality };
            const expected = await optimize(input, bounds);
            const slow = stream(input, 8192);
            const actual = await optimize(slow, bounds);
            assert.deepEqual(actual, expected);
            assert.equal(actual.action, "encoded");
            assert.equal(slow.locked, false);
        }
    }
});

test("oversized and invalid streams are cancelled, transport errors propagate",async()=>{
    for(const [chunk,code] of [[new Uint8Array(MAX_INPUT_BYTES+1),"LIMIT_EXCEEDED"],[42,"INVALID_INPUT"]]){
        let cancelled=false;
        const s=new ReadableStream({pull(c){c.enqueue(chunk)},cancel(){cancelled=true}});
        await throwsCode(()=>optimize(s), code);
        assert(cancelled);
        assert.equal(s.locked,false);
    }
    const broken=new ReadableStream({start(c){c.error(new Error("transport"));}});
    await assert.rejects(convert(broken),/transport/);
    assert(!broken.locked);
});
