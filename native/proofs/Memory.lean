import Exact

/- What the proofs of the claims about memory will need -/
namespace Kotsubu.Proofs
open Rules Claims Number

/-- A file that the readers accept, for a result that has at most `most` pixels -/
structure Accepted (n w h outW outH pixels most : Nat) : Prop where
  file : n ≤ mostFile
  width : 1 ≤ w ∧ w ≤ 8192
  height : 1 ≤ h ∧ h ≤ 8192
  area : w * h ≤ pixels
  outWidth : 1 ≤ outW ∧ outW ≤ w
  outHeight : 1 ≤ outH ∧ outH ≤ h
  result : outW * outH ≤ most
  /-- The result has the same proportions, up to a pixel. -/
  across : outW * h < outH * w + max w h
  down : outH * w < outW * h + max w h

theorem fit_proportions (w h x y : Nat) (hw : 1 ≤ w) (hh : 1 ≤ h) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    fitWidth w h x y * h < fitHeight w h x y * w + max w h ∧
    fitHeight w h x y * w < fitWidth w h x y * h + max w h := by
  show (if x * h ≤ y * w then x else max 1 (w * y / h)) * h <
      (if x * h ≤ y * w then max 1 (h * x / w) else y) * w + max w h ∧
    (if x * h ≤ y * w then max 1 (h * x / w) else y) * w <
      (if x * h ≤ y * w then x else max 1 (w * y / h)) * h + max w h
  have a := less_than_a_pixel (h * x) w (Nat.mul_pos hh hx) hw
  have b := less_than_a_pixel (w * y) h (Nat.mul_pos hw hy) hh
  rw [Nat.mul_comm h x, Nat.add_mul, Nat.one_mul] at a
  rw [Nat.mul_comm w y, Nat.add_mul, Nat.one_mul] at b
  rw [Nat.mul_comm h x, Nat.mul_comm w y]
  split <;> omega

/-- This is all that is needed of what the checks let through. -/
theorem accepted {r : Request} (ok : r.Accepted pixels) :
    Accepted r.bytes r.w r.h r.outW r.outH pixels mostResult := by
  have sides := (acceptable_iff _ _ _).mp ok.picture
  have a := bounded_le r.w r.x sides.1
  have b := bounded_le r.h r.y sides.2.2.1
  have fit := fits r sides.1 sides.2.2.1
  have same := fit_proportions r.w r.h _ _ sides.1 sides.2.2.1 a.1 b.1
  exact ⟨ok.file, ⟨sides.1, sides.2.1⟩, ⟨sides.2.2.1, sides.2.2.2.1⟩, sides.2.2.2.2, by omega, by omega, ok.result,
    same.1, same.2⟩

/-- The result has no more pixels than the source. -/
theorem Accepted.smaller (a : Accepted n w h outW outH pixels most) :
    Accepted n w h outW outH pixels (min most pixels) :=
  { a with result := Nat.le_min.mpr ⟨a.result, Nat.le_trans (Nat.mul_le_mul a.outWidth.2 a.outHeight.2) a.area⟩ }

theorem Accepted.turned (a : Accepted n w h outW outH pixels most) : Accepted n h w outH outW pixels most where
  file := a.file
  width := a.height
  height := a.width
  area := Nat.mul_comm w h ▸ a.area
  outWidth := a.outHeight
  outHeight := a.outWidth
  result := Nat.mul_comm outW outH ▸ a.result
  across := Nat.max_comm w h ▸ a.down
  down := Nat.max_comm w h ▸ a.across

/- The numbers in the rules are natural numbers. The parentheses keep simp from
   leaving these steps to the kernel, which would count up to large numbers. -/
theorem literal (n : Nat) : (@OfNat.ofNat Nat n ⟨num n⟩) = @OfNat.ofNat Nat n (instOfNatNat n) := (rfl)
theorem number (n : Nat) : (num n : Nat) = n := (rfl)
theorem maximum (a b : Nat) : larger a b = max a b := (rfl)
theorem choice (a b x y : Nat) : pick a b x y = if a ≤ b then x else y := (rfl)

end Kotsubu.Proofs
