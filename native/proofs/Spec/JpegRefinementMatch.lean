import Spec.JpegRefinementSuffix
import Spec.JpegRefinementChunk

/-! # One physical slot sequence from each coefficient square

A square in the writer's chunk carries a list of new signs,
their grouped skips and a final path. Relate these to the
actual source layout and the reserved end field. Its slot
count, outstanding bits and final-position flag then agree
with the independently compacted list of levels. -/

namespace Kotsubu.Spec.Jpeg.RefinementMatch
open RefinementList RefinementFold RefinementSuffix RefinementSigns

structure Source where
  q : Nat → Int
  cell : ACRunUpdate.Cell

def matchesSquare (scan : Scan) (a : Source) (x : Square) :=
  let p := ACTarget.layout scan a.q 1
  x.cell = a.cell ∧ x.signs.flatMap RefinementSlots.ops = p.ops ∧
    x.signs.length = (note scan a.q).signs ∧ (∀ y ∈ x.signs, RefinementRead.proper y) ∧ x.tail = p.tail

variable {scan : Scan} {a : Source} {x : Square}

theorem existsSquare (ac : ACBytes.later scan) (a : Source) :
    ∃ x, matchesSquare scan a x := by
  obtain ⟨ys, same, n, ok, _⟩ := RefinementCard.layout ac a.q (n := 1) (by decide)
  exact ⟨⟨ys, (ACTarget.layout scan a.q 1).tail, a.cell⟩, rfl, same.symm, n, ok, rfl⟩

theorem valid (ac : ACBytes.later scan) (same : matchesSquare scan a x) : live scan x := by
  obtain ⟨_, ops, _, _, tail⟩ := same
  let p := ACTarget.layout scan a.q 1
  refine ⟨ACSource.cells scan a.q, scan.first, 0, p.endKind, ac.2.1, ?_⟩
  rw [ops, tail]
  exact ACChoose.complete ac.1.1 (blocks := 1) (by decide)

theorem block (order : ACTarget.band scan) (same : matchesSquare scan a x) :
    describe x = note scan a.q := by
  obtain ⟨_, _, n, _, tail⟩ := same
  have flag : (ACTarget.layout scan a.q 1).tail.isEmpty = (note scan a.q).full := by
    rw [Bool.eq_iff_iff, List.isEmpty_iff, RefinementFull.empty order]
  rw [describe, n, tail, flag]

theorem bits (same : matchesSquare scan a x) (bs : List Bool) :
    pending (entries scan a.q) bs = RefinementList.carry bs x := by
  obtain ⟨_, _, n, _, tail⟩ := same
  rw [RefinementSuffix.carry, RefinementList.carry, n, tail]
  split <;> rfl

theorem slots (order : ACTarget.band scan) (same : matchesSquare scan a x) (bs : List Bool) :
    owned (entries scan a.q) = (one bs x).length := by
  rw [occupied order, issuedSlots, block order same]

theorem firstSlot (same : matchesSquare scan a x) (bs : List Bool)
    (has : 0 < (note scan a.q).signs) :
    (one bs x).head? = some (.refinement a.cell (ACCorrections.raw bs)) := by
  obtain ⟨cell, _, n, _, _⟩ := same
  rw [one, n, ite_eq_right (Nat.ne_of_gt has), cell]
  rfl
/-- info: 'Kotsubu.Spec.Jpeg.RefinementMatch.existsSquare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms existsSquare

/-- info: 'Kotsubu.Spec.Jpeg.RefinementMatch.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms valid

/-- info: 'Kotsubu.Spec.Jpeg.RefinementMatch.block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms block

/-- info: 'Kotsubu.Spec.Jpeg.RefinementMatch.bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bits

/-- info: 'Kotsubu.Spec.Jpeg.RefinementMatch.slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms slots

/-- info: 'Kotsubu.Spec.Jpeg.RefinementMatch.firstSlot' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms firstSlot

end Kotsubu.Spec.Jpeg.RefinementMatch
