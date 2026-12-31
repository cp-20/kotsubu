import Spec.JpegACLayout

/-! # Room for one JPEG refinement band

A complete skip or a new sign uses one word and at most one
additional word per traversed coefficient. A run, including a
run shared with other squares, needs at most one leading word. -/

namespace Kotsubu.Spec.Jpeg.ACRoom
open Refine ACLayout LaterBand

theorem raw (bs : List Bool) :
    (CorrectionString.tokens bs).length ≤ bs.length := by
  rw [CorrectionString.tokens, CorrectionString.count]
  omega

theorem path (xs : Path) :
    (CorrectionString.tokens (bits xs)).length ≤ xs.length := by
  have n := raw (bits xs)
  have pos := Refine.count xs
  omega

theorem step (op : RefineOp.Op) :
    (RefineOp.words op).length ≤ op.path.length + 1 := by
  obtain ⟨xs, kind⟩ := op
  have small := path xs
  have none : (CorrectionString.tokens []).length = 0 := rfl
  cases kind with
  | skip =>
    simp only [RefineOp.words, List.length_append, List.length_singleton]
    omega
  | fresh sign joined =>
    cases joined <;> simp [RefineOp.words, RefineOp.extra, none] <;> omega

theorem run (n : Nat) (positive : 0 < n) (bound : n ≤ 32767) :
    (Events.run 2 n).length = 1 := by
  have width := (Ends.category (n := 15) positive).mpr (by omega)
  have fits : (Ends.payload n).size ≤ 16 := by
    change Ends.size n ≤ 16
    omega
  unfold Events.run Fragments.put
  rw [ite_eq_right (show ¬ (if (2 : Nat) = 1 then 8 else 16) < (Ends.payload n).size from
    Nat.not_lt.mpr fits)]
  rfl

theorem suffix {last k pending e xs} (h : stops last k pending e xs) :
    (RefineEnd.words 2 e (bits xs)).length ≤ xs.length + 1 := by
  have small := path xs
  cases e with
  | covered => exact Nat.le.step small
  | packed => exact Nat.succ_le_succ (Nat.zero_le _)
  | run n =>
    have limits : 0 < n ∧ n ≤ 32767 := h.2.2
    rw [RefineEnd.words, List.length_append, run n limits.1 limits.2, Nat.add_comm]
    exact Nat.add_le_add_right small 1

theorem total {scan xs k pending p} (h : Fits scan xs k pending p) :
    k + (words 2 p).length ≤ scan.last + 2 := by
  induction h with
  | endAt _ stop kind =>
    have tail := suffix kind
    simp only [words, RefineProgram.inputs, List.flatMap_nil, List.nil_append]
    omega
  | @more k op p _ _ ih =>
    have next := step op
    simp only [words, prepend, RefineProgram.more, List.length_append] at ih ⊢
    omega

theorem square {scan xs k pending p} (h : Fits scan xs k pending p)
    (ac : 0 < k) (bound : scan.last < 64) :
    (words 2 p).length ≤ 64 := by
  have all := total h
  omega
/-- info: 'Kotsubu.Spec.Jpeg.ACRoom.raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms raw

/-- info: 'Kotsubu.Spec.Jpeg.ACRoom.path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms path

/-- info: 'Kotsubu.Spec.Jpeg.ACRoom.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms step

/-- info: 'Kotsubu.Spec.Jpeg.ACRoom.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms run

/-- info: 'Kotsubu.Spec.Jpeg.ACRoom.suffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms suffix

/-- info: 'Kotsubu.Spec.Jpeg.ACRoom.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms total

/-- info: 'Kotsubu.Spec.Jpeg.ACRoom.square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms square

end Kotsubu.Spec.Jpeg.ACRoom
