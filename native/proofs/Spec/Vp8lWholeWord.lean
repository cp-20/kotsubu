import Spec.Vp8lRows

/-! # Colors in the uncached four-byte loop

The loop writes components in the order green, red, blue, alpha.
WHOLE_COLOR converts the watched word back to the number compared
by the walk. COLOR_SHIFT does the reverse for an individual byte. -/

namespace Kotsubu.Spec.Vp8l.WholeWord
open Cache Kotsubu.Spec.Vp8l.Steps

def restore (v : Nat) :=
  ((v &&& 0xffff) <<< 8) ||| ((v >>> 16) &&& 255) ||| (v &&& 0xff000000)

def source (lane : Nat) := if lane = 3 then lane else if lane = 2 then 0 else lane + 1

theorem alpha (v : Nat) : v &&& 0xff000000 = channel v 3 <<< 24 := by
  change v &&& ((2 ^ 8 - 1) <<< 24) = ((v >>> 24) % 2 ^ 8) <<< 24
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft,
    Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases low : i < 24
  · simp [show ¬24 ≤ i by omega]
  · simp [show 24 ≤ i by omega, show 24 + (i - 24) = i by omega, Bool.and_comm]

theorem number (v : Nat) :
    restore v = channel v 3 * 2 ^ 24 + v % 65536 * 256 + channel v 2 := by
  have low : v &&& 0xffff = v % 65536 := Nat.and_two_pow_sub_one_eq_mod v 16
  have blue : (v >>> 16) &&& 255 = channel v 2 :=
    Nat.and_two_pow_sub_one_eq_mod (v >>> 16) 8
  have bound : channel v 2 < 256 := Nat.mod_lt _ (by decide : 0 < 256)
  rw [restore, low, blue, alpha, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
    or_add _ _ 8 bound (Nat.mul_mod_left _ _), Nat.or_comm,
    or_add _ _ 24 (by omega) (Nat.mul_mod_left _ _)]
  omega

theorem byte (v lane : Nat) (inside : lane < 4) :
    channel v lane = channel (restore v) (source lane) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show channel v lane = (v >>> (8 * lane)) % 2 ^ 8 from rfl,
    show channel (restore v) (source lane) =
      (restore v >>> (8 * source lane)) % 2 ^ 8 from rfl,
    Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases part : i < 8
  · simp only [part, decide_true, Bool.true_and, Nat.testBit_shiftRight]
    have low : v &&& 0xffff = v % 2 ^ 16 := Nat.and_two_pow_sub_one_eq_mod v 16
    have blue : (v >>> 16) &&& 255 = (v >>> 16) % 2 ^ 8 :=
      Nat.and_two_pow_sub_one_eq_mod (v >>> 16) 8
    rw [restore, low, blue, alpha, show channel v 3 = (v >>> 24) % 2 ^ 8 from rfl]
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight]
    have which : lane = 0 ∨ lane = 1 ∨ lane = 2 ∨ lane = 3 := by omega
    rcases which with rfl | rfl | rfl | rfl
    · simp [source, show i < 16 by omega, show ¬8 + i < 8 by omega,
        show ¬24 ≤ 8 + i by omega]
    · simp [source, show 8 ≤ 16 + i by omega, show 16 + i - 8 = 8 + i by omega,
        show 8 + i < 16 by omega, show ¬16 + i < 8 by omega,
        show ¬24 ≤ 16 + i by omega]
    · simp [source, part, show ¬8 ≤ i by omega, show ¬24 ≤ i by omega]
    · simp [source, show 8 ≤ 24 + i by omega, show ¬24 + i - 8 < 16 by omega,
        show ¬24 + i < 8 by omega, show 24 ≤ 24 + i by omega, part]
  · simp [part]

def stored (c : Color) :=
  ((c.a.toNat * 256 + c.b.toNat) * 256 + c.r.toNat) * 256 + c.g.toNat

theorem color (c : Color) : restore (stored c) = argb c := by
  have := c.a.toNat_lt
  have := c.b.toNat_lt
  have := c.r.toNat_lt
  have := c.g.toNat_lt
  rw [number]
  simp only [channel, Nat.shiftRight_eq_div_pow, stored, argb]
  omega
/-- info: 'Kotsubu.Spec.Vp8l.WholeWord.alpha' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms alpha

/-- info: 'Kotsubu.Spec.Vp8l.WholeWord.number' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms number

/-- info: 'Kotsubu.Spec.Vp8l.WholeWord.byte' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms byte

/-- info: 'Kotsubu.Spec.Vp8l.WholeWord.color' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms color

end Kotsubu.Spec.Vp8l.WholeWord
