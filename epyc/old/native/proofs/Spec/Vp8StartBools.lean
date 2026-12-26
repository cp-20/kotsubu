import Spec.Vp8FirstPart

/-! # The initial state of a VP8 partition -/

namespace Kotsubu.Spec.Vp8.Places

open Jpeg.Places (bitsAt)

theorem Plain.shifts (data : File) (n : Nat) :
    (List.range n).foldl (fun d _ => Decoder.shift d) ⟨data, 0, 255, 0⟩ =
      ⟨data, n, 255, bitsAt data 0 n⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil]
    simp only [Decoder.shift, bitsAt, Nat.zero_add]

/-- The definition has the first byte already. C starts with only the
    marker, eight bits short of the position in the definition. -/
theorem start_bools : StartBools := by
  intro data d h
  simp only [Decoder.start, Plain.shifts, Decoder.complete, Plain.passed,
    decide_eq_true_eq, pure, Except.pure, Except.ok.injEq] at h
  obtain ⟨size, lt, rfl⟩ := h
  refine ⟨rfl, rfl, ⟨by change 128 ≤ 255; decide, Nat.le_refl _, lt⟩, by omega, ?_⟩
  have bound : bitsAt data 0 8 < 2 ^ 8 := by omega
  simp only [Short, coderOf, Nat.le_refl, Nat.mod_eq_of_lt bound,
    Nat.div_eq_of_lt bound, Nat.sub_self, Nat.mul_zero, Nat.zero_add, Nat.one_mul, true_and]

/-- info: 'Kotsubu.Spec.Vp8.Places.start_bools' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms start_bools

end Kotsubu.Spec.Vp8.Places
