import { jumps } from "../../engine/jumps.mjs";
import lite from "./lite.mjs";
import readAvif from "./read-avif.mjs";
import readHeic from "./read-heic.mjs";
import writeAvif from "./write-avif.mjs";

// Everything that kotsubu has: also the libraries for animated and rare AVIF files
export default [...lite, readAvif, readHeic, writeAvif, { module: "avifLibrary", file: "avif-library", imports: jumps }];
