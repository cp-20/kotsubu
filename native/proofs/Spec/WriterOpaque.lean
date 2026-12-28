import Spec.WriterWeighed

/-! # Whether a picture has alpha

The head of a lossless WebP file says whether there are pixels with an alpha below 255. count_rows() finds this out while it counts the
values: `opaque_is` says that its result is 255 exactly if all pixels are opaque. The words between two rows don't matter. -/

namespace Kotsubu.Spec.Writer.Followed

theorem both_full {a b : Nat} (ha : a ≤ 255) (hb : b ≤ 255) : a &&& b = 255 ↔ a = 255 ∧ b = 255 := by
  constructor
  · intro h
    have l : a &&& b ≤ a := Nat.and_le_left
    have r : a &&& b ≤ b := Nat.and_le_right
    omega
  · rintro ⟨rfl, rfl⟩; decide

namespace CountRow

theorem opaque_is {a : State} {at' w fuel : Nat} (width : a.w = w) (begin : a.«at» = at') (small : a.«opaque» 0 ≤ 255) (words : ∀ j, a.pixels j < 2 ^ 32) (enough : w ≤ fuel) :
    (run fuel a).«opaque» 0 ≤ 255 ∧ ((run fuel a).«opaque» 0 = 255 ↔ a.«opaque» 0 = 255 ∧ ∀ x < w, a.pixels (at' + x) >>> 24 = 255) := by
  have all := loop_keeps (more := more1) (step := step1 fuel)
    (fun s => s.w = w ∧ s.row = (⟨a.pixels, 0⟩ : View).move ((at' : Nat) : Int) ∧ ∃ x : Nat, s.x = x ∧ x ≤ w ∧ s.«opaque» 0 ≤ 255 ∧ (s.«opaque» 0 = 255 ↔ a.«opaque» 0 = 255 ∧ ∀ y < x, a.pixels (at' + y) >>> 24 = 255))
    (fun s => ((w : Int) - s.x).toNat) (by
    rintro s ⟨sw, row, x, now, low, few, is⟩ m
    simp only [more1, decide_eq_true_eq] at m
    have up : (step1 fuel s).x = s.x + 1 := rfl
    have new : (step1 fuel s).«opaque» 0 = s.«opaque» 0 &&& (s.row.get s.x >>> 24) := rfl
    have pixel : s.row.get s.x = a.pixels (at' + x) := by
      rw [row, now]; simp only [View.get, View.move]; congr 1; omega
    have high : a.pixels (at' + x) >>> 24 ≤ 255 := by have := words (at' + x); rw [Nat.shiftRight_eq_div_pow]; omega
    refine ⟨⟨sw, row, x + 1, by rw [up]; omega, by omega, ?_, ?_⟩, by rw [up]; omega⟩
    · rw [new]; exact Nat.le_trans Nat.and_le_left few
    · rw [new, pixel, both_full few high, is]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h1, fun y hy => ?_⟩
        by_cases e : y = x
        · rw [e]; exact h3
        · exact h2 y (by omega)
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, fun y hy => h2 y (by omega)⟩, h2 x (by omega)⟩) fuel
    { a with row := (⟨a.pixels, 0⟩ : View).move ((a.«at» : Nat) : Int), x := 0 }
    ⟨width, by rw [← begin], 0, rfl, Nat.zero_le _, small, ⟨fun h => ⟨h, fun y hy => absurd hy (Nat.not_lt_zero y)⟩, fun h => h.1⟩⟩ (by (try simp only); omega)
  simp only [run]
  generalize loop fuel more1 (step1 fuel) _ = d at all ⊢
  obtain ⟨⟨dw, -, x, now, low, few, is⟩, stop⟩ := all
  simp only [more1, decide_eq_false_iff_not] at stop
  obtain rfl : x = w := by omega
  exact ⟨few, is⟩

end CountRow

namespace CountRows

attribute [local irreducible] CountRow.run

theorem opaque_is {a : State} {stride w rows fuel : Nat} (width : a.w = w) (far : a.stride = stride) (reach : a.reach = (rows - 1) * stride + w)
    (sizes : 1 ≤ w ∧ w ≤ stride ∧ stride ≤ 8192 ∧ 1 ≤ rows ∧ rows ≤ 8192) (words : ∀ j, a.pixels j < 2 ^ 32) (enough : 10000 ≤ fuel) :
    (run fuel a).result = 255 ↔ ∀ r < rows, ∀ x < w, a.pixels (r * stride + x) >>> 24 = 255 := by
  obtain ⟨w1, ws, sm, r1, rm⟩ := sizes
  have wide : (rows - 1) * stride ≤ 8191 * 8192 := Nat.mul_le_mul (by omega) sm
  generalize top : (rows - 1) * stride = t at *
  have inside : ∀ {s : State}, s.reach = a.reach → s.w = a.w → (s.reach + (2 ^ 32 - (s.w % 2 ^ 32).toNat)) % 2 ^ 32 = t := by
    intro s e f; rw [e, f, reach, width]; omega
  have all := loop_keeps (more := more1) (step := step1 fuel)
    (fun s => s.pixels = a.pixels ∧ s.reach = a.reach ∧ s.stride = a.stride ∧ s.w = a.w ∧ ∃ r : Nat, s.«at» = r * stride ∧ r ≤ rows ∧ s.«opaque» ≤ 255 ∧
      (s.«opaque» = 255 ↔ ∀ q < r, ∀ x < w, a.pixels (q * stride + x) >>> 24 = 255)) (fun s => rows - s.«at» / stride) (by
    rintro s ⟨p, e, f, g, r, now, low, few, is⟩ m
    simp only [more1, decide_eq_true_eq, inside e g] at m
    have small : r ≤ rows - 1 := Nat.le_of_mul_le_mul_right (by rw [← now, top]; exact m) (show 0 < stride by omega)
    have div : s.«at» / stride = r := by rw [now]; exact Nat.mul_div_cancel _ (by omega)
    have next : (step1 fuel s).«at» = (r + 1) * stride := by
      show (s.«at» + (s.stride % 2 ^ 32).toNat) % 2 ^ 32 = _
      rw [f, far, Nat.succ_mul, ← now]; omega
    have div' : (step1 fuel s).«at» / stride = r + 1 := by rw [next]; exact Nat.mul_div_cancel _ (by omega)
    have row := CountRow.opaque_is (a := { s.countRow with pixels := s.pixels, «at» := s.«at», stride := s.stride, w := s.w, uses := s.uses, «opaque» := (fun _ => s.«opaque») })
      (at' := r * stride) (w := w) (fuel := fuel) (g.trans width) now few (by (try simp only); rw [p]; exact words) (by omega)
    have new : (step1 fuel s).«opaque» = (CountRow.run fuel { s.countRow with pixels := s.pixels, «at» := s.«at», stride := s.stride, w := s.w, uses := s.uses, «opaque» := (fun _ => s.«opaque») }).«opaque» 0 := rfl
    rw [← new] at row
    simp only [p] at row
    refine ⟨⟨p, e, f, g, r + 1, next, by omega, row.1, ?_⟩, by rw [div, div']; omega⟩
    rw [row.2, is]
    constructor
    · rintro ⟨h1, h2⟩ q hq x hx
      by_cases e : q = r
      · rw [e]; exact h2 x hx
      · exact h1 q (by omega) x hx
    · intro h
      exact ⟨fun q hq => h q (by omega), h r (by omega)⟩) fuel
    { a with «opaque» := 255, «at» := 0 }
    ⟨rfl, rfl, rfl, rfl, 0, by simp, Nat.zero_le _, Nat.le_refl _, ⟨fun _ q hq => absurd hq (Nat.not_lt_zero q), fun _ => rfl⟩⟩ (Nat.le_trans (Nat.sub_le _ _) (by omega))
  simp only [run]
  generalize loop fuel more1 (step1 fuel) _ = d at all ⊢
  obtain ⟨⟨p, e, f, g, r, now, low, few, is⟩, stop⟩ := all
  simp only [more1, decide_eq_false_iff_not, inside e g] at stop
  obtain rfl : r = rows := by
    rcases Nat.lt_or_ge r rows with l | l
    · exact absurd (by rw [now, ← top]; exact Nat.mul_le_mul_right _ (by omega)) stop
    · omega
  exact is

end CountRows

end Kotsubu.Spec.Writer.Followed
