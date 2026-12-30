import Spec.AnimationMix

/-! # The reciprocal used by over.h

Over nonnegative normal inputs the adjacent binary64 values have a
common spacing and the lower one is at least 2^52 spacings from zero.
Either choice of neighbor works, even if both operations round in the
same direction. This keeps the result strictly inside the interval of
integers which truncate to the desired byte. -/

namespace Kotsubu.Spec.AnimationMix

/-- The interval between successive positive normal values. Requiring the
    spacing to be a power of two and selecting the closer endpoint can
    only restrict this relation. -/
def Rounded (x y : Rat) : Prop :=
  ∃ (k : Nat) (unit : Rat), 4503599627370496 ≤ k ∧ 0 ≤ unit ∧
    k * unit ≤ x ∧ x ≤ (k + 1 : Rat) * unit ∧
    (y = k * unit ∨ y = (k + 1 : Rat) * unit)

theorem Rounded.close {x y : Rat} (round : Rounded x y) :
    1099511627775 * x ≤ 1099511627776 * y ∧
    1099511627776 * y ≤ 1099511627777 * x := by
  obtain ⟨k, u, many, positive, lo, hi, near⟩ := round
  have large := Rat.natCast_le_natCast.mpr many
  rw [Rat.natCast_ofNat] at large
  have step := Rat.mul_le_mul_of_nonneg_right large positive
  rcases near with rfl | rfl <;> grind

/-- At most two 32-bit words plus one half are multiplied by a
    reciprocal. Error after scaling back by the divisor is less than
    a half, even for the largest words. -/
theorem inside_half {d num one result : Rat} (pos : 0 < d)
    (low : 0 ≤ num) (fit : num ≤ 8589934592)
    (reciprocal : Rounded (1 / d) one) (multiply : Rounded (num * one) result) :
    num - 1 / 2 < result * d ∧ result * d < num + 1 / 2 := by
  have nonneg := Rat.le_of_lt pos
  have div : 1 / d * d = 1 := Rat.div_mul_cancel (by grind)
  have a := Rat.mul_le_mul_of_nonneg_right reciprocal.close.1 nonneg
  have b := Rat.mul_le_mul_of_nonneg_right reciprocal.close.2 nonneg
  have c := Rat.mul_le_mul_of_nonneg_right a low
  have e := Rat.mul_le_mul_of_nonneg_right b low
  have f := Rat.mul_le_mul_of_nonneg_right multiply.close.1 nonneg
  have g := Rat.mul_le_mul_of_nonneg_right multiply.close.2 nonneg
  have cancel := congrArg (· * num) div
  grind

/-- The unsigned result of truncating the rounded product. The addition
    of the two integers and 0.5 is exact since the doubled numerator
    uses at most 34 bits. -/
theorem biased (n h d : Nat) (hn : n < 2^32) (hh : h < 2^32) (pos : 0 < d)
    {one result : Rat} (reciprocal : Rounded (1 / (d : Rat)) one)
    (multiply : Rounded (((n : Rat) + h + 1 / 2) * one) result) :
    result.floor.toNat = (n + h) / d := by
  let q := (n + h) / d
  have low : q * d ≤ n + h := Nat.div_mul_le_self ..
  have high : n + h + 1 ≤ (q + 1) * d := by
    rw [Nat.mul_comm (q + 1)]
    exact Nat.lt_mul_div_succ _ pos
  have nd := Rat.natCast_pos.mpr pos
  have lower := Rat.natCast_le_natCast.mpr low
  have upper := Rat.natCast_le_natCast.mpr high
  have room := Rat.natCast_le_natCast.mpr (show n + h ≤ 8589934590 by omega)
  simp only [Rat.natCast_mul, Rat.natCast_add, Rat.natCast_ofNat] at lower upper room
  have nn := Rat.natCast_nonneg (a := n)
  have nh := Rat.natCast_nonneg (a := h)
  obtain ⟨a, b⟩ := inside_half nd (by grind) (by grind) reciprocal multiply
  have left : (q : Int) ≤ result.floor := by
    rw [Rat.le_floor_iff, Rat.intCast_natCast]
    exact Rat.le_of_mul_le_mul_right (by grind) nd
  have right : result.floor < (q : Int) + 1 := by
    rw [Rat.floor_lt_iff, Rat.intCast_add, Rat.intCast_natCast, Rat.intCast_one]
    exact Rat.lt_of_mul_lt_mul_right (by grind) (Rat.le_of_lt nd)
  have eq : result.floor = (q : Int) := by omega
  rw [eq, Int.toNat_natCast]

/-- A channel with a nonzero foreground alpha. The upper bound for
    the integer sum also rules out saturation on conversion to i32. -/
theorem on_translucent {a b x y : Nat} (pos : 0 < a) (ha : a ≤ 255)
    (hb : b ≤ 255) (hx : x ≤ 255) (hy : y ≤ 255)
    {one result : Rat} (reciprocal : Rounded (1 / (weight a b : Rat)) one)
    (multiply : Rounded (((amount a b x y : Rat) + (↑(weight a b / 2) : Rat) + 1 / 2) * one) result) :
    result.floor.toNat ≤ 255 ∧ result.floor.toNat.toUInt8 = level a b x y := by
  have ⟨low, high⟩ := weight_bounds pos ha hb
  have bound := amount_bound a b hx hy
  rw [biased _ _ _ (by omega) (by omega) low reciprocal multiply]
  refine ⟨?_, rfl⟩
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul low).mpr (by omega))

/-- With an opaque background the byte computation with two shifts is
    exact, including the transition at each rounded level. -/
theorem on_opaque {a x y : Nat} (ha : a ≤ 255) (hx : x ≤ 255) (hy : y ≤ 255) :
    let shifted := x * a + y * (255 - a) + 128
    ((shifted + shifted / 256) / 256).toUInt8 = level a 255 x y := by
  have all : weight a 255 = 65025 := by unfold weight rest; omega
  have times : amount a 255 x y = 255 * (x * a + y * (255 - a)) := by
    unfold amount rest
    grind
  have bound := amount_bound a 255 hx hy
  rw [all, times] at bound
  dsimp only [level]
  rw [all, times]
  congr 1
  omega

/-- info: 'Kotsubu.Spec.AnimationMix.on_translucent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms on_translucent

end Kotsubu.Spec.AnimationMix
