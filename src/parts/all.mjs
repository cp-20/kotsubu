import lite from "./lite.mjs";
import readAvif from "./read-avif.mjs";
import readHeic from "./read-heic.mjs";
import writeAvif from "./write-avif.mjs";

// Everything that kotsubu has
export default [...lite, readAvif, readHeic, writeAvif];
