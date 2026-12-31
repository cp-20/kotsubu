import Spec.JpegRefinementBatch

/-! # Decoding the interval between nonadjacent signed squares

The only information about the intervening squares is that
their input coefficients acquire no new sign. The physical
offsets, the outstanding correction string and the output
arrays follow from those coefficients and the previous square. -/

namespace Kotsubu.Spec.Jpeg.RefinementBetween
open RefinementBatch

variable {s : HeaderNames.Scan} {scan : Scan} {d : Source}
  {v : ACRunUpdate.Cell} {b : RefinementInterval.Bits} {left right : List HeaderNames.Input}

def observed (scan : Scan) (d : Source) (v : ACRunUpdate.Cell) (b : RefinementInterval.Bits) :=
  valid scan d ∧ RefinementNotice.checked (batch scan d) v b
    (RefinementPending.string scan d.prior d.between)

theorem middle (scan : Scan) (gap : d.between ≠ []) : (batch scan d).between ≠ [] := by
  simpa [batch] using gap

theorem positive (s : HeaderNames.Scan) (scan : Scan) (gap : d.between ≠ []) :
    0 < (RefinementPending.run s scan d.prior d.between).length := by
  rw [count]
  exact Nat.pos_of_ne_zero fun h => middle scan gap (RefinementCases.empty h).2

theorem sent (s : HeaderNames.Scan) (ac : ACBytes.later scan) (gap : d.between ≠ [])
    (seen : observed scan d v b) :
    RefinementRange.sent (batch scan d) v b (RefinementPending.run s scan d.prior d.between) := by
  refine ⟨proper ac seen.1, fun one => middle scan gap one.2.2, count s scan d, ?_⟩
  rw [RefinementPending.corrections s ac.1]
  exact seen.2

attribute [local irreducible] ACFinish.file ACManyBytes.received ACManyEnd.words
  RefinementNotice.output RefinementPending.run RefinementPending.output

theorem decoded (mode : s.mode = 2) (ac : ACBytes.later scan) (gap : d.between ≠ [])
    (seen : observed scan d v b)
    (header : SquareBytes.Tables s (left ++ ACManyEnd.words s.mode
      (RefinementPending.run s scan d.prior d.between) ++ right))
    (before : Events.fits s.mode left) (after : Events.fits s.mode right)
    (w : Writer.Buffer) (clean : w.held.Clean ∧ w.held.size < 8)
    (tail : List UInt8) (back : List Bool) :
    let pending := RefinementPending.run s scan d.prior d.between
    let raw := RefinementNotice.output (batch scan d) v b
    let data := ACFinish.file s left right raw w tail back
    let i := (w.bits .jpeg).length + (s.stream left).length
    let words := ACManyEnd.words s.mode pending
    (∀ j y, raw[j]? = some y → PhysicalWords.atWord s (left ++ words ++ right) (left.length + j) y) ∧
    ACManyBytes.received s scan data pending i =
      .ok (RefinementPending.output scan d.prior d.between, i + (s.stream words).length, 0) := by
  have size := positive s scan gap
  have placed := sent s ac gap seen
  have good := RefinementPending.valid s ac.1 (quietMiddle seen.1) d.prior
  dsimp only
  rw [← RefinementPending.updated s ac.1 (quietMiddle seen.1) d.prior]
  cases same : RefinementPending.run s scan d.prior d.between with
  | nil => rw [same] at size; contradiction
  | cons x xs =>
    rw [same] at placed good header
    exact RefinementRange.read mode ac placed (RefinementPending.start s ac.1 same)
      good header before after w clean tail back
/-- info: 'Kotsubu.Spec.Jpeg.RefinementBetween.middle' depends on axioms: [propext] -/
#guard_msgs in #print axioms middle

/-- info: 'Kotsubu.Spec.Jpeg.RefinementBetween.positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms positive

/-- info: 'Kotsubu.Spec.Jpeg.RefinementBetween.sent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sent

/-- info: 'Kotsubu.Spec.Jpeg.RefinementBetween.decoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms decoded

end Kotsubu.Spec.Jpeg.RefinementBetween
