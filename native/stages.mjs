// Which part of a conversion each file in native/ is for
const stages = [
    ["read", /^(svg\/|vp8\/(decoder|pixels|bools|draw|smooth|state|tokens)|vp8l-(codes|colors|picture|predict|reader|rows|symbols)|alpha-reader|webp-(reader|file|animation)|png-(reader|chunks|pixels)|apng|tiff-|zlib-|jpeg-(?!writer)|gif(?!-planes)|format-choice|frame-sum|drawn|lzw|bmp|exif|complete\/)/],
    ["reduce", /^(resize|repeats|areas|lanczos|strips|finish|shrink|planes|gif-planes|marks|mark-words|lines|slack)/],
    ["write", /^(vp8|webp|look|alpha-mask|png-writer|jpeg-writer|jpeg-look|deflate|checksums|output|over|sharp-colors|unseen|color-table)/],
    ["rest", /^(animation|bytes|careful|changes|codecs?|contracts|geometry|grow|lines|memory|options|plan|planned|profile|rect|simd)\./],
];

/** "read", "reduce", "write", or "rest" for what several of them use */
export function stageOfFile(file) {
    const stage = stages.find(([, files]) => files.test(file))?.[0];
    if (!stage) throw new Error(`native/stages.mjs doesn't know which stage native/${file} belongs to.`);
    return stage;
}
