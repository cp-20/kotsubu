// The smallest examples of real mistakes: [PROPERTY, EXAMPLE], as run.mjs prints them. Each search begins with these.
export default [
    // The only transparent pixel is the first one, in a drawing with predictions.
    ["exact", { w: 3, h: 86, frames: [{ x: 0, y: 0, w: 3, h: 86, pixels: "0 ff010101+10101*255 ff000000 ff010101" }], source: { kind: "png" }, options: { quality: 100 } }],
    // The last IDAT chunk of the PNG file is empty.
    ["exact", { w: 1, h: 1, frames: [{ x: 0, y: 0, w: 1, h: 1, pixels: "ff000000" }], source: { kind: "png", cuts: [1] }, options: {} }],
];
