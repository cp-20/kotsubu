import Spec.JpegRefinementQueue

/-! # Reading a flushed tail at any batch boundary

The input to the batch consists of carried blocks without
unwritten correction bits and the current source squares.
This suffices to identify the pending blocks. No separate
index of the last sign or assumption on its existence is
needed. -/

namespace Kotsubu.Spec.Jpeg.RefinementBoundary
open RefinementMatch (Source)
open RefinementQueue RefinementDrain RefinementFinal RefinementCarried

variable {s : HeaderNames.Scan} {scan : Scan} {old : List ACMany.Block} {src : List Source}
  {o : Output} {left right : List HeaderNames.Input}

theorem found (s : HeaderNames.Scan) (order : ACTarget.band scan)
    (held : carried scan old) (src : List Source) :
    identifies scan src old.length (remaining s scan old src) ∧ ready scan (remaining s scan old src) := by
  rcases partition scan src with no | ⟨prev, a, rest, rfl, has, no⟩
  · rw [quietBatch s old no]
    exact ⟨appended order held no, valid order held no⟩
  · rw [signedBatch s old prev has no]
    exact ⟨identified s order has no prev old.length, suffix s order no a⟩

theorem selected (s : HeaderNames.Scan) (ac : ACBytes.later scan) (held : carried scan old)
    (seen : RefinementPlaced.stored scan src o.cells o.count) :
    flushes o ↔ ACMany.corrections (remaining s scan old src) ≠ [] := by
  rw [← (found s ac.1 held src).1.2]
  exact RefinementFlush.decision ac seen

theorem size (s : HeaderNames.Scan) (ac : ACBytes.later scan) (held : carried scan old)
    (before : old.length ≤ 32735) (few : src.length ≤ 32) :
    (remaining s scan old src).length ≤ 32767 := by
  have fit : ∀ b ∈ RefinementPairs.notes scan src, b.signs ≤ 63 := by
    intro b member
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp member
    exact RefinementSigns.small ac.1 ac.2.1 a.q
  have used := (ACNotes.bounds (ACNotes.beginAt old.length) _ fit).2
  rw [← (found s ac.1 held src).1.1, RefinementFlush.run, RefinementPlaced.state]
  apply Nat.le_trans used
  simp only [ACNotes.beginAt, RefinementPairs.notes, List.length_map]
  omega

attribute [local irreducible] returns remaining ACMany.updated

theorem read (mode : s.mode = 2) (ac : ACBytes.later scan) (held : carried scan old)
    (seen : observed scan src old.length o)
    (header : SquareBytes.Tables s (left ++ ACManyEnd.words s.mode (remaining s scan old src) ++ right))
    (early : Events.fits s.mode left) (late : Events.fits s.mode right) :
    let pending := remaining s scan old src
    returns s scan src old.length o pending (pending.map (ACMany.updated scan)) left right := by
  obtain ⟨same, valid⟩ := found s ac.1 held src
  exact RefinementFinal.read mode ac seen same valid header early late
/-- info: 'Kotsubu.Spec.Jpeg.RefinementBoundary.found' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms found

/-- info: 'Kotsubu.Spec.Jpeg.RefinementBoundary.selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms selected

/-- info: 'Kotsubu.Spec.Jpeg.RefinementBoundary.size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms size

/-- info: 'Kotsubu.Spec.Jpeg.RefinementBoundary.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms read

end Kotsubu.Spec.Jpeg.RefinementBoundary
