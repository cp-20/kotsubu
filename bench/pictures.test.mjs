import assert from "node:assert/strict";
import { test } from "node:test";
import { groups, page, pictures, scope } from "./pictures.mjs";

test("every picture has a name of its own, a group, an address, a digest and a license", () => {
    assert.equal(new Set(pictures.map(p => p.id)).size, pictures.length);
    for (const p of pictures) {
        assert(groups.some(g => g.id === p.group), p.id);
        assert(p.title && p.license && /^https:/.test(p.url) && /^https:/.test(page(p)), p.id);
        // Those that fetch.mjs makes from others have no digest in the list.
        if (p.from) assert(pictures.some(q => !q.from && q.folder === p.folder && q.file === p.from), p.id);
        else assert.match(p.sha256, /^[0-9a-f]{64}$/, p.id);
    }
});

test("a partial benchmark starts at the first picture of each group, and parts share all of them", () => {
    const own = groups.map(g => pictures.filter(p => p.group === g.id)).filter(list => list.length);
    assert.deepEqual(scope(["--smoke"]).chosen, own.map(list => list[0]));
    assert.deepEqual(scope(["--every=8"]).chosen, own.flatMap(list => list.filter((_, i) => i % 8 === 0)));
    assert.deepEqual(scope([]).chosen, pictures);
    const parts = [1, 2, 3].map(n => scope(["--every=8", `--part=${n}/3`]).chosen);
    assert.deepEqual(new Set(parts.flat()), new Set(scope(["--every=8"]).chosen));
    assert.equal(parts.flat().length, scope(["--every=8"]).chosen.length);
    for (const wrong of ["--every=0", "--part=0/3", "--part=4/3", "--part=1"]) assert.throws(() => scope([wrong]), /need/);
});
