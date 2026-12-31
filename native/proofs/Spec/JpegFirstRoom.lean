import Spec.JpegFirstBand

/-! # The number of words for an initial JPEG AC band

Even an amplitude split across two tokens takes no more than
two words per instruction. An end consumes the last instruction
in this square. Every other instruction advances the position. -/

namespace Kotsubu.Spec.Jpeg.FirstRoom
open Writer Coefficient BandStep BandProgram

theorem fragments (p kind table symbol : Nat) (w : Word) :
    (Fragments.put p kind table symbol w).length ≤ 2 := by
  unfold Fragments.put
  split <;> simp

theorem one (mode side : Nat) (op : Op) :
    (stream mode side op).length ≤ 2 := by
  cases op <;> exact fragments _ _ _ _ _

theorem list (mode side : Nat) (xs : List Op) :
    (inputs mode side xs).length ≤ 2 * xs.length := by
  induction xs with
  | nil => simp [inputs]
  | cons op xs ih =>
    rw [more, List.length_append, List.length_cons]
    have cost := one mode side op
    omega

theorem stopped {s scan side c xs} (ok : Valid s scan side c xs) (pending : 0 < c.ends) :
    xs = [] := by
  cases ok with
  | nil => rfl
  | cons _ empty _ _ => omega

theorem steps {s scan side c xs} (ok : Valid s scan side c xs) :
    xs.length ≤ scan.last + 1 - c.k := by
  induction ok with
  | nil => exact Nat.zero_le _
  | @cons c op xs room _ can rest ih =>
    have moving := BandStep.progress can
    rw [List.length_cons]
    rcases moving with ends | later
    · have done := stopped rest ends
      rw [done, List.length_nil]
      omega
    · simp only [advance] at ih
      omega

theorem limit {s scan side c xs} (h : Valid s scan side c xs) :
    (inputs s.mode side xs).length ≤ 2 * (scan.last + 1 - c.k) :=
  Nat.le_trans (list _ _ xs) (Nat.mul_le_mul_left _ (steps h))

theorem square {s : HeaderNames.Scan} {scan : Scan} {xs blocks}
    (mode : s.mode = 1) (first : FirstBand.Initial scan)
    (ok : Sparse.allows scan scan.first xs) (pos : 0 < blocks) (bound : blocks ≤ 32767) :
    (FirstBand.words s.mode blocks scan xs).length ≤ 126 := by
  have full := Trailing.complete (s := s) (blocks := blocks) (scan := scan) (side := 0)
    (c := ⟨0, 0, scan.first, blank⟩) (.inr ⟨mode, pos, bound⟩) rfl ok
  have small := limit full.1
  change (FirstBand.words s.mode blocks scan xs).length ≤ 2 * (scan.last + 1 - scan.first) at small
  have ac := first.ac
  have last := first.bound
  omega
/-- info: 'Kotsubu.Spec.Jpeg.FirstRoom.fragments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fragments

/-- info: 'Kotsubu.Spec.Jpeg.FirstRoom.one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms one

/-- info: 'Kotsubu.Spec.Jpeg.FirstRoom.list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms list

/-- info: 'Kotsubu.Spec.Jpeg.FirstRoom.stopped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stopped

/-- info: 'Kotsubu.Spec.Jpeg.FirstRoom.steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms steps

/-- info: 'Kotsubu.Spec.Jpeg.FirstRoom.limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms limit

/-- info: 'Kotsubu.Spec.Jpeg.FirstRoom.square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms square

end Kotsubu.Spec.Jpeg.FirstRoom
