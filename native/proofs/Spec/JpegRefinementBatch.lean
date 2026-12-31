import Spec.JpegRefinementPending
import Spec.JpegRefinementPrefix

/-! # The batch record generated from the coefficient band

The count and end flags of the two signed blocks and of all
other blocks come from the target coefficients. Each band
contains at most 63 AC positions. The previous signs, the
intervening zeros and the next sign locate the record. -/

namespace Kotsubu.Spec.Jpeg.RefinementBatch
open RefinementSquares RefinementSigns

structure Source where
  run : Nat
  left : List Levels
  prior : Levels
  between : List Levels
  next : Levels
  right : List Levels

def list (d : Source) := d.left ++ d.prior :: (d.between ++ d.next :: d.right)

def batch (scan : Scan) (d : Source) : RefinementNotice.Batch :=
  ⟨d.run, d.left.map (note scan), note scan d.prior, d.between.map (note scan),
    note scan d.next, d.right.map (note scan)⟩

def valid (scan : Scan) (d : Source) :=
  d.run ≤ 32735 ∧ (list d).length ≤ 32 ∧ ¬ RefinementQuiet.quiet scan d.prior ∧
  (∀ q ∈ d.between, RefinementQuiet.quiet scan q) ∧ ¬ RefinementQuiet.quiet scan d.next

variable {scan : Scan} {d : Source}

theorem order (scan : Scan) (d : Source) :
    RefinementNotice.blocks (batch scan d) = (list d).map (note scan) := by
  simp [RefinementNotice.blocks, RefinementNotice.preceding, batch, list, List.append_assoc]

theorem proper (ac : ACBytes.later scan) (ok : valid scan d) :
    RefinementNotice.valid (batch scan d) := by
  obtain ⟨run, size, prior, middle, next⟩ := ok
  refine ⟨run, ?_, ?_, ?_, sequence.mpr middle, ?_⟩
  · rw [order, List.length_map]
    exact size
  · rw [order]
    intro b elem
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp elem
    exact small ac.1 ac.2.1 q
  · exact Nat.pos_of_ne_zero fun no => prior (zero.mp no)
  · exact Nat.pos_of_ne_zero fun no => next (zero.mp no)

theorem quietMiddle (ok : valid scan d) : quiet scan d.between :=
  sequence.mpr ok.2.2.2.1

theorem flag (order : ACTarget.band scan) (d : Source) :
    (batch scan d).prior.full = (ACTarget.layout scan d.prior 1).tail.isEmpty := by
  change (note scan d.prior).full = _
  apply Bool.eq_iff_iff.mpr
  rw [List.isEmpty_iff, RefinementFull.empty order]

theorem count (s : HeaderNames.Scan) (scan : Scan) (d : Source) :
    (RefinementPending.run s scan d.prior d.between).length = RefinementCases.span (batch scan d) := by
  rw [RefinementPending.length, RefinementCases.span, batch]
  simp only [List.length_map]
/-- info: 'Kotsubu.Spec.Jpeg.RefinementBatch.order' depends on axioms: [propext] -/
#guard_msgs in #print axioms order

/-- info: 'Kotsubu.Spec.Jpeg.RefinementBatch.proper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms proper

/-- info: 'Kotsubu.Spec.Jpeg.RefinementBatch.quietMiddle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms quietMiddle

/-- info: 'Kotsubu.Spec.Jpeg.RefinementBatch.flag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms flag

/-- info: 'Kotsubu.Spec.Jpeg.RefinementBatch.count' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms count

end Kotsubu.Spec.Jpeg.RefinementBatch
