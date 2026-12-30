// The examples shown after a failed proof must satisfy its actual path.
import assert from "node:assert/strict";
import test from "node:test";
import { exampleAgainst, follow, proven } from "./prove.mjs";
import { Module } from "./symbolic.mjs";
import { BitVec, BitVecVal, FPVal, RNE, fpAdd, fpBVToFP, fpEQ, fpToIEEEBV } from "./z3.mjs";

test("a float dropped for the fast check cannot supply a counterexample", () => {
    const bits = BitVec("bits", 32), x = fpBVToFP(bits), one = FPVal(1);
    const path = fpEQ(x, one), result = fpToIEEEBV(fpAdd(RNE(), x, one)), two = BitVecVal(0x40000000, 32);
    assert.equal(exampleAgainst([path, result, two]), null);
    assert.equal(proven([path, result, two, []], new Set()), true);
    // The variable occurs only in the path of the incorrect statement.
    assert.equal(exampleAgainst([path, two, BitVecVal(0, 32)]), "bits = 1065353216");
});

test("each call assigns each path to just one part of a proof", () => {
    const module = new Module(`(module (type $0 (func)) (func $choose (param $0 i32) (result i32)
        (if (local.get $0) (then (return (i32.const 7))))
        (i32.const 2)))`);
    function* twice(execute) {
        for (const name of ["first", "second"]) yield* execute(m => [m.unknown(name, 32)]);
    }
    const paths = values => follow(module, "choose", twice, values).map(m => {
        assert.ok(m.rehearsals.length);
        return m.returned.value;
    });
    const whole = paths([]), [left, right] = [0, 1].map(i => paths(Object.assign([], { part: [i, 2] })));
    assert.deepEqual(whole.toSorted(), [2n, 2n, 7n, 7n]);
    assert.deepEqual(left, [whole[0], whole[2]]);
    assert.deepEqual(right, [whole[1], whole[3]]);
});
