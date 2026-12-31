import Spec.JpegRefinementBetween
import Spec.JpegRefinementCard
import Spec.JpegRefinementStream

/-! # Reading adjacent signed squares from their source batch

When the next sign follows immediately, the pending bits are
precisely the tail of the preceding plan, even when the last
position holds a sign. The record's mark selects the ordinary
or explicit form at that physical position. -/

namespace Kotsubu.Spec.Jpeg.RefinementPair
open RefinementBatch RefinementBetween RefinementSigns RefinementSlots RefinementStream

variable {s : HeaderNames.Scan} {scan : Scan} {d : Source}
  {v : ACRunUpdate.Cell} {b : RefinementInterval.Bits} {left right : List HeaderNames.Input}

theorem bits (order : ACTarget.band scan) (adjacent : d.between = []) :
    RefinementPending.string scan d.prior d.between =
      Refine.bits (ACTarget.layout scan d.prior 1).tail := by
  rw [adjacent, RefinementPending.string]
  split
  · rename_i full
    rw [(RefinementFull.empty order d.prior 1).mpr full]
    rfl
  · simp

theorem source (ac : ACBytes.later scan) (adjacent : d.between = [])
    (seen : observed scan d v b) :
    RefinementAdjacent.attached (batch scan d) v b (ACTarget.layout scan d.prior 1) := by
  refine ⟨proper ac seen.1, ?_, flag ac.1 d, ?_⟩
  · simp [batch, adjacent]
  · rw [← bits ac.1 adjacent]
    exact seen.2

attribute [local irreducible] returned RefinementNotice.output ACTarget.layout

theorem square (mode : s.mode = 2) (ac : ACBytes.later scan) (adjacent : d.between = [])
    (seen : observed scan d v b)
    (header : SquareBytes.Tables s (left ++ LaterBand.words s.mode (plan scan d.prior v.odd) ++ right))
    (before : Events.fits s.mode left) (after : Events.fits s.mode right) :
    ∃ ys : List Sign, ys.length = (note scan d.prior).signs ∧ (∀ y ∈ ys, RefinementRead.proper y) ∧
      ∀ raw, RefinementRead.Written ys raw →
        returned s scan d.prior v.odd left right
          (raw ++ RefinementNotice.output (batch scan d) v b) := by
  obtain ⟨ys, n, good, read⟩ := RefinementStream.square mode ac
    (source ac adjacent seen) header before after
  exact ⟨ys, n.trans (RefinementCard.total ac.1 d.prior), good, read⟩
/-- info: 'Kotsubu.Spec.Jpeg.RefinementPair.bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bits

/-- info: 'Kotsubu.Spec.Jpeg.RefinementPair.source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms source

/-- info: 'Kotsubu.Spec.Jpeg.RefinementPair.square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms square

end Kotsubu.Spec.Jpeg.RefinementPair
