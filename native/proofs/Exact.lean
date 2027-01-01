import Sizes

/- Proofs that C calculates the values which the claims are about -/
namespace Kotsubu.Proofs
open Rules Claims Number

namespace Checked
variable (a b x y : Checked) (l : List (Checked × Checked)) (n : Nat)
theorem value_num : (no_index (OfNat.ofNat n) : Checked).value = (OfNat.ofNat n : Nat) := rfl
theorem ok_num : (no_index (OfNat.ofNat n) : Checked).ok = ((OfNat.ofNat n : Nat) < 2 ^ 31) := rfl
theorem value_int : (int n).value = n := rfl
theorem ok_int : (int n).ok = (n < 2 ^ 31) := rfl
theorem value_add : (a + b).value = a.value + b.value := rfl
theorem ok_add : (a + b).ok = (a.ok ∧ b.ok ∧ a.value + b.value < 2 ^ 31) := rfl
theorem value_sub : (a - b).value = a.value - b.value := rfl
theorem ok_sub : (a - b).ok = (a.ok ∧ b.ok ∧ b.value ≤ a.value) := rfl
theorem value_mul : (a * b).value = a.value * b.value := rfl
theorem ok_mul : (a * b).ok = (a.ok ∧ b.ok ∧ a.value * b.value < 2 ^ 31) := rfl
theorem value_div : (a / b).value = a.value / b.value := rfl
theorem ok_div : (a / b).ok = (a.ok ∧ b.ok ∧ 1 ≤ b.value) := rfl
theorem value_larger : (larger a b).value = max a.value b.value := rfl
theorem ok_larger : (larger a b).ok = (a.ok ∧ b.ok) := rfl
theorem value_pick : (pick a b x y).value = if a.value ≤ b.value then x.value else y.value := rfl
theorem ok_pick : (pick a b x y).ok =
    (a.ok ∧ b.ok ∧ (a.value ≤ b.value → x.ok) ∧ (b.value < a.value → y.ok)) := rfl
theorem ok_none : (all [] : Checked).ok = True := rfl
theorem ok_all : (all ((a, b) :: l)).ok =
    (a.ok ∧ b.ok ∧ (a.value ≤ b.value → (all l).ok)) := rfl
end Checked

/-- Turn the claim that a rule does not overflow into arithmetic. -/
macro "steps" rule:ident : tactic => `(tactic| simp only [$rule:ident, Checked.value_num, Checked.ok_num,
  Checked.value_int, Checked.ok_int, Checked.value_add, Checked.ok_add, Checked.value_sub, Checked.ok_sub,
  Checked.value_mul, Checked.ok_mul, Checked.value_div, Checked.ok_div, Checked.value_larger, Checked.ok_larger,
  Checked.value_pick, Checked.ok_pick, Checked.ok_none, Checked.ok_all, implies_true, and_true])

theorem product (a b : Nat) (ha : a ≤ 16384) (hb : b ≤ 16384) : a * b ≤ 16384 * 16384 := Nat.mul_le_mul ha hb

/- This one is for whatever a file claims. -/
theorem acceptable_ok (w h pixels : Nat) (hw : w < 2 ^ 31) (hh : h < 2 ^ 31) (hp : pixels < 2 ^ 31) :
    (acceptable (int w) (int h) (int pixels)).ok := by
  have := product w h
  steps acceptable
  omega

theorem acceptable_large_ok (w h pixels : Nat) (hw : w < 2 ^ 31) (hh : h < 2 ^ 31) (hp : pixels < 2 ^ 31) :
    (acceptableLarge (int w) (int h) (int pixels)).ok := by
  have := product w h
  steps acceptableLarge
  omega

theorem add_ok (sum canvas part most : Nat) (hs : sum ≤ most + 1) (hc : canvas ≤ 2 ^ 26) (hp : part ≤ canvas) (hm : most ≤ 2 ^ 29) :
    (addFrame (int sum) (int canvas) (int part) (int most)).ok := by
  steps addFrame
  by_cases h : canvas ≤ part + canvas / 16 <;>
    simp only [h, ite_true, ite_false, true_implies, false_implies, true_and] <;> omega

theorem frames_ok (frames pixels results : Nat) (hf : frames < 2 ^ 31) (hp : pixels < 2 ^ 31) (hr : results < 2 ^ 31) :
    (acceptableFrames (int frames) (int pixels) (int results)).ok := by
  steps acceptableFrames
  simp only [num, mostFrames, mostFramePixels, mostFrameResults]
  omega

theorem pictures_ok (frames w h outW outH : Nat) (hf : frames < 2 ^ 31) (hw : 1 ≤ w ∧ w ≤ 16384) (hh : 1 ≤ h ∧ h ≤ 16384)
    (hx : 1 ≤ outW ∧ outW ≤ 16384) (hy : 1 ≤ outH ∧ outH ≤ 16384) :
    (acceptablePictures (int frames) (int w) (int h) (int outW) (int outH)).ok := by
  have a := product w h hw.2 hh.2
  have b := product outW outH hx.2 hy.2
  have c := Nat.mul_pos hw.1 hh.1
  have d := Nat.mul_pos hx.1 hy.1
  steps acceptablePictures
  simp only [num, mostFrames, mostPicturePixels, mostFrameResults]
  omega

theorem bounded_ok (side bound : Nat) (hs : side < 2 ^ 31) (hb : bound < 2 ^ 31) :
    (bounded (int side) (int bound)).ok := by
  steps bounded
  omega

theorem fit_ok (w h x y : Nat) (hw : 1 ≤ w ∧ w ≤ 16384) (hh : 1 ≤ h ∧ h ≤ 16384) (hx : x ≤ 16384) (hy : y ≤ 16384) :
    (fitWidth (int w) (int h) (int x) (int y)).ok ∧ (fitHeight (int w) (int h) (int x) (int y)).ok := by
  have a := product x h hx hh.2
  have b := product y w hy hw.2
  have c := product w y hw.2 hy
  have d := product h x hh.2 hx
  constructor
  · steps fitWidth
    omega
  · steps fitHeight
    omega

theorem part_ok (w h x y : Nat) (hw : 1 ≤ w ∧ w ≤ 16384) (hh : 1 ≤ h ∧ h ≤ 16384) (hx : 1 ≤ x ∧ x ≤ 8192) (hy : 1 ≤ y ∧ y ≤ 8192) :
    (partSide (int w) (int h) (int x) (int y)).ok := by
  have a : w * y ≤ 16384 * 8192 := Nat.mul_le_mul hw.2 hy.2
  have b : h * x ≤ 16384 * 8192 := Nat.mul_le_mul hh.2 hx.2
  have c : 2 * h * x ≤ 2 * 16384 * 8192 := Nat.mul_le_mul (by omega) hx.2
  steps partSide
  omega

theorem begins_ok (side part place : Nat) (hs : 1 ≤ side ∧ side ≤ 16384) (hp : part ≤ side) (most : place ≤ 65536) :
    (partBegins (int side) (int part) (int place)).ok := by
  have a : (side - part) * place ≤ 16384 * 65536 := Nat.mul_le_mul (by omega) most
  steps partBegins
  omega

/-- The kernel would count up to 32768 for `rfl` alone. -/
theorem begins_same (side part place : Nat) :
    (partBegins (int side) (int part) (int place)).value = partBegins side part place := by
  rw [begins_is]
  show ((side - part) * place + (num 32768 : Checked).value) / (num 65536 : Checked).value = _
  simp only [num]

theorem samples_ok (w h outW outH : Nat) (hw : 1 ≤ w ∧ w ≤ 16384) (hh : 1 ≤ h ∧ h ≤ 16384)
    (across : 1 ≤ outW ∧ outW ≤ 16384) (down : 1 ≤ outH ∧ outH ≤ 16384) :
    (leastSamples (int w) (int h) (int outW) (int outH)).ok := by
  have a := Nat.div_le_self (8 * outW - 1) w
  have b := Nat.div_le_self (8 * outH - 1) h
  steps leastSamples
  omega

theorem next_ok (least : Nat) (small : least < 2 ^ 31) : (nextSamples (int least)).ok := by
  steps nextSamples
  omega

theorem reduced_ok (side samples : Nat) (hs : side ≤ 16384) (small : samples ≤ 8) :
    (reduced (int side) (int samples)).ok ∧ (padding (int side) (int samples)).ok := by
  have a := product side samples hs (by omega)
  constructor
  · steps reduced
    omega
  · steps padding
    steps reduced
    omega

theorem resizable_ok (w h outW outH orientation padX padY : Nat) (hw : w < 2 ^ 31) (hh : h < 2 ^ 31)
    (hx : outW < 2 ^ 31) (hy : outH < 2 ^ 31) (ho : orientation < 2 ^ 31) (px : padX < 2 ^ 31) (py : padY < 2 ^ 31) :
    (resizable (int w) (int h) (int outW) (int outH) (int orientation) (int padX) (int padY)).ok := by
  steps resizable
  omega

theorem largest_ok (w h : Nat) (hw : w ≤ 16384) (hh : h ≤ 16384) : (largestFrame (int w) (int h)).ok := by
  have pixels : 4 * w * h ≤ 4 * 16384 * 16384 := Nat.mul_le_mul (by omega) hh
  steps largestFrame
  omega

/- The values are the same by definition. -/
theorem exact : Exact where
  acceptable w h pixels hw hh hp := ⟨acceptable_ok w h pixels hw hh hp, rfl⟩
  acceptableLarge w h pixels hw hh hp := ⟨acceptable_large_ok w h pixels hw hh hp, rfl⟩
  addFrame s c p m hs hc hp hm := ⟨add_ok s c p m hs hc hp hm, rfl⟩
  acceptableFrames f p r hf hp hr := ⟨frames_ok f p r hf hp hr, rfl⟩
  acceptablePictures f w h x y hf hw hh hx hy := ⟨pictures_ok f w h x y hf hw hh hx hy, rfl⟩
  bounded side bound hs hb := ⟨bounded_ok side bound hs hb, rfl⟩
  fitWidth w h x y hw hh hx hy := ⟨(fit_ok w h x y hw hh hx.2 hy.2).1, rfl⟩
  fitHeight w h x y hw hh hx hy := ⟨(fit_ok w h x y hw hh hx.2 hy.2).2, rfl⟩
  partSide w h x y hw hh hx hy := ⟨part_ok w h x y hw hh hx hy, rfl⟩
  partBegins side part place hs hp most := ⟨begins_ok side part place hs hp most, begins_same side part place⟩
  leastSamples w h x y hw hh hx hy := ⟨samples_ok w h x y hw hh hx hy, rfl⟩
  nextSamples least h := ⟨next_ok least h, rfl⟩
  reduced side samples hs small := ⟨(reduced_ok side samples hs.2 small).1, rfl⟩
  padding side samples hs small := ⟨(reduced_ok side samples hs.2 small).2, rfl⟩
  resizable w h x y o px py hw hh hx hy ho ha hb := ⟨resizable_ok w h x y o px py hw hh hx hy ho ha hb, rfl⟩
  largestFrame w h hw hh := ⟨largest_ok w h hw.2 hh.2, rfl⟩

end Kotsubu.Proofs
