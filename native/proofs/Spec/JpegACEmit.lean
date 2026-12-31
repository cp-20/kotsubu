import Spec.JpegACGap
import Spec.JpegRefineOp

/-! # The gap and the position which follows it

A full skip accounts for the sixteenth zero itself. A sign
belongs to the next frequency, with the corrections for the
older coefficients on its left. -/

namespace Kotsubu.Spec.Jpeg.ACEmit
open ACChange ACState ACGap Refine RefineOp

def fits (scan : Scan) (xs : Nat → Cell) (k : Nat) (op : Op) :=
  let j := k + op.path.length
  follows xs k op.path ∧
    match op.kind with
    | .skip => j < scan.last ∧ xs j = .blank ∧ zeros op.path = 15
    | .fresh p joined => j ≤ scan.last ∧ xs j = .first p ∧ zeros op.path < 16 ∧
        (joined = true → (bits op.path).length ≤ 13)

theorem target {scan xs k op} (fit : fits scan xs k op) :
    let j := k + op.path.length
    j ≤ scan.last ∧ before (xs j) = 0 ∧ after scan.low (xs j) = level scan op.kind := by
  have h := fit.2
  dsimp only
  cases e : op.kind <;> rw [e] at h
  · exact ⟨Nat.le_of_lt h.1, by rw [h.2.1]; rfl, by rw [h.2.1]; rfl⟩
  · exact ⟨h.1, by rw [h.2.1]; rfl, by rw [h.2.1]; rfl⟩

theorem accepted (s : HeaderNames.Scan) {scan : Scan} {xs c op}
    (legal : sound xs) (held : Through scan.low xs c) (fit : fits scan xs c.k op)
    (small : scan.last < 64) (scale : 1 + scan.low ≤ scan.bits + 2) :
    let out := advance s scan c op
    allowed scan c op ∧ Through scan.low xs out ∧ out.k = c.k + op.path.length + 1 := by
  obtain ⟨inside, zero, value⟩ := target fit
  obtain ⟨valid, moved⟩ := walkTo (scan := scan) legal held fit.1 small (by omega)
  have pos := (position scan c op.path).1
  have empty := ACState.current moved (by omega)
  rw [← pos] at zero
  rw [zero] at empty
  have now : Through scan.low xs
      (WalkBits.atBit (walk scan c op.path) (c.bit + (s.stream (words op)).length)) :=
    same moved rfl rfl
  refine ⟨⟨valid, empty, ?_⟩, put now ?_, congrArg Nat.succ pos⟩
  · rw [pos]
    have h := fit.2
    cases e : op.kind <;> rw [e] at h
    · exact ⟨h.1, h.2.2⟩
    · exact ⟨h.1, h.2.2.1, scale, h.2.2.2⟩
  · change level scan op.kind = after scan.low (xs (walk scan c op.path).k)
    rw [pos, value]

/-- info: 'Kotsubu.Spec.Jpeg.ACEmit.target' does not depend on any axioms -/
#guard_msgs in #print axioms target

/-- info: 'Kotsubu.Spec.Jpeg.ACEmit.accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms accepted

end Kotsubu.Spec.Jpeg.ACEmit
