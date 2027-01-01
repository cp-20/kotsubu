import readJpeg from "./read-jpeg.mjs";
import readPng from "./read-png.mjs";
import readGif from "./read-gif.mjs";
import readWebp from "./read-webp.mjs";
import readTiff from "./read-tiff.mjs";
import readSvg from "./read-svg.mjs";
import writeWebp from "./write-webp.mjs";
import writeJpeg from "./write-jpeg.mjs";
import writePng from "./write-png.mjs";

// Everything that kotsubu/lite has
export default [readJpeg, readPng, readGif, readWebp, readTiff, readSvg, writeWebp, writeJpeg, writePng];
