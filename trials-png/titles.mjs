// titles.mjs [ALL]: the cases of png_rows with three and more rows, or all of them
import { PROOFS } from "../native/test/formulas.mjs";
for (const p of PROOFS) if (p.name === "png_rows" && (process.argv[2] || p.values[3].length > 2)) console.log(p.title);
