import Spec.JpegACChoose

/-! # Remaining end count after an encoded AC square

A sign in the last position completes the square by itself.
Every other square with a new end consumes one of the announced
blocks. The number of sign and skip instructions is irrelevant. -/

namespace Kotsubu.Spec.Jpeg.ACRun
open ACChange ACChoose ACEnd ACLayout Refine LaterBand

def specified (blocks : Nat) (p : Plan) := p.endKind = kind p.tail blocks

theorem more {blocks p} (op : RefineOp.Op) (ok : specified blocks p) :
    specified blocks (prepend op p) := ok

theorem selected (xs : Nat → Cell) (blocks n k : Nat) (path : Path) (short : Bool) :
    specified blocks (write xs blocks n k path short) := by
  induction n generalizing k path short with
  | zero => rfl
  | succ n ih =>
    rw [write]
    dsimp only
    split
    · exact more _ (ih _ _ _)
    · exact ih _ _ _
    · split
      · exact more _ (ih _ _ _)
      · exact ih _ _ _

def pending (blocks : Nat) (p : Plan) := if p.tail.isEmpty then 0 else blocks - 1

theorem left {blocks p} {c : Cursor} (ok : specified blocks p) (active : c.ends = 0) :
    RefineEnd.ends c p.endKind - 1 = pending blocks p := by
  unfold specified at ok
  rw [ok]
  unfold kind pending
  split
  · rw [RefineEnd.ends, active]
  · split
    next short => rw [RefineEnd.ends, short.1]
    next => rfl

theorem square {s : HeaderNames.Scan} {scan : Scan} {c blocks p}
    (ok : specified blocks p) (valid : allowed s scan c p) (active : c.ends = 0) :
    let out := result s scan c p
    out.ends = pending blocks p ∧ out.k = scan.last + 1 ∧
      out.bit = c.bit + (s.stream (words s.mode p)).length := by
  obtain ⟨_, _, run, _⟩ := RefineProgram.limits valid.2.2.1 valid.1
  exact ⟨left ok (run.trans active), rfl, rfl⟩

theorem programLeft {s : HeaderNames.Scan} {scan : Scan} {c blocks xs}
    (valid : allowed s scan c (program scan xs blocks)) (active : c.ends = 0) :
    (result s scan c (program scan xs blocks)).ends = pending blocks (program scan xs blocks) := by
  have h := selected xs blocks (scan.last + 1 - scan.first) scan.first [] true
  unfold program at valid ⊢
  generalize plan : write xs blocks (scan.last + 1 - scan.first) scan.first [] true = p at valid ⊢
  simp only [plan] at h
  exact (square h valid active).1

/-- info: 'Kotsubu.Spec.Jpeg.ACRun.more' does not depend on any axioms -/
#guard_msgs in #print axioms more

/-- info: 'Kotsubu.Spec.Jpeg.ACRun.selected' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms selected

/-- info: 'Kotsubu.Spec.Jpeg.ACRun.left' does not depend on any axioms -/
#guard_msgs in #print axioms left

/-- info: 'Kotsubu.Spec.Jpeg.ACRun.square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms square

/-- info: 'Kotsubu.Spec.Jpeg.ACRun.programLeft' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms programLeft

end Kotsubu.Spec.Jpeg.ACRun
