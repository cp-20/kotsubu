import { readFileSync, writeFileSync } from "node:fs";
const f = "CHANGELOG.md"; let t = readFileSync(f, "utf8"); if (t.includes("## Unreleased")) throw new Error("there");
writeFileSync(f, t.replace("# Changelog\n\n", () => `# Changelog

## Unreleased

### Faster

- PNG files with many colors. The reader restores up to four rows at the same
  time, which saves 3 to 8% for photos and up to 18% for some screenshots.

`));
