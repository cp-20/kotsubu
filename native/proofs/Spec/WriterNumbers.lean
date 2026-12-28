import Spec.WriterEntries
import Spec.WriterItemsFollowed
import Spec.WriterPlainRead

/-! # A length or a distance code comes back from its items

add_number() in native/vp8l-any.c splits a number into a prefix and pieces of at most six bits. CBMC proves that these are the items of
native/proofs/memory/vp8l-items.h, and `ItemsFollowed` is the translation of that file. Here is that the pieces together are the
additional bits, and that a reader gets the same number from the prefix and these bits. -/

namespace Kotsubu.Spec.Writer.Followed

open Vp8l (Code readValue)
open ItemsFollowed (itemsSayCount itemsSayNumber)

/-- How many bits follow the prefix of the number y + 1 -/
def followBits (y : Nat) : Nat := if y < 2 then 0 else Nat.log2 y - 1

def prefixOf (y : Nat) : Nat := if y < 2 then y else 2 * followBits y + y / 2 ^ followBits y

/-- The bits themselves -/
def restBits (y : Nat) : Nat := y % 2 ^ followBits y

/-- How many of them piece k has. The first piece is number 1. -/
def pieceLong (y k : Nat) : Nat := min (followBits y - 6 * (k - 1)) 6

/-- From 2 on, a number has its two highest bits in the prefix. -/
theorem highest {y : Nat} (h : 2 ≤ y) (small : y < 2 ^ 20) : followBits y ≤ 18 ∧ 2 * 2 ^ followBits y ≤ y ∧ y < 4 * 2 ^ followBits y := by
  have some : y ≠ 0 := by omega
  have low : 2 ^ Nat.log2 y ≤ y := Nat.log2_self_le some
  have high : y < 2 ^ (Nat.log2 y + 1) := Nat.lt_log2_self
  have few : Nat.log2 y < 20 := (Nat.log2_lt some).mpr small
  have one : 1 ≤ Nat.log2 y := by
    rcases Nat.eq_zero_or_pos (Nat.log2 y) with z | p
    · rw [z] at high; omega
    · exact p
  unfold followBits
  rw [if_neg (by omega)]
  obtain ⟨b, e⟩ : ∃ b, Nat.log2 y = b + 1 := ⟨Nat.log2 y - 1, by omega⟩
  rw [e] at low high ⊢
  rw [Nat.pow_succ] at low high
  rw [Nat.pow_succ] at high
  rw [show b + 1 - 1 = b by omega]
  exact ⟨by omega, by omega, by omega⟩

/-- **A reader gets the number from the prefix and these bits.** -/
theorem value_back {f : File} {i y : Nat} (small : y < 2 ^ 20) (bits : lowBits f i (followBits y) = .ok (restBits y)) : readValue (prefixOf y) f i = .ok (y + 1, i + followBits y) := by
  by_cases tiny : y < 2
  · have b : followBits y = 0 := if_pos tiny
    rw [show prefixOf y = y from if_pos tiny, b]
    unfold readValue
    simp only [show y < 4 by omega, if_true]; rfl
  · obtain ⟨few, low, high⟩ := highest (by omega) small
    have p : prefixOf y = 2 * followBits y + y / 2 ^ followBits y := if_neg tiny
    have two := Nat.two_pow_pos (followBits y)
    have q1 : 2 ≤ y / 2 ^ followBits y := (Nat.le_div_iff_mul_le two).mpr (by omega)
    have q2 : y / 2 ^ followBits y < 4 := (Nat.div_lt_iff_lt_mul two).mpr (by omega)
    have whole := Nat.div_add_mod y (2 ^ followBits y)
    unfold readValue
    by_cases none : followBits y = 0
    · have same : prefixOf y = y := by rw [p, none, Nat.pow_zero, Nat.div_one, Nat.mul_zero, Nat.zero_add]
      have four : y < 4 := by rw [none, Nat.pow_zero, Nat.mul_one] at high; exact high
      rw [same, none]
      simp only [four, if_true]; rfl
    · have big : ¬ prefixOf y < 4 := by omega
      have half : (prefixOf y - 2) / 2 = followBits y := by omega
      have odd : 2 + prefixOf y % 2 = y / 2 ^ followBits y := by omega
      have sum : (2 + prefixOf y % 2) * 2 ^ followBits y + restBits y + 1 = y + 1 := by rw [odd, Nat.mul_comm]; unfold restBits; omega
      simp only [big, if_false, half, Vp8l.readBits, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, bits]
      rw [sum]

theorem prefix_small {y : Nat} (small : y < 2 ^ 20) : prefixOf y < 40 := by
  by_cases tiny : y < 2
  · rw [show prefixOf y = y from if_pos tiny]; omega
  · obtain ⟨few, low, high⟩ := highest (by omega) small
    have q2 : y / 2 ^ followBits y < 4 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by omega)
    rw [show prefixOf y = _ from if_neg tiny]; omega

/-- A length has one of the first 24 prefixes. -/
theorem prefix_length {y : Nat} (small : y < 4096) : prefixOf y < 24 := by
  by_cases tiny : y < 2
  · rw [show prefixOf y = y from if_pos tiny]; omega
  · obtain ⟨few, low, high⟩ := highest (show 2 ≤ y by omega) (show y < 2 ^ 20 by omega)
    have q2 : y / 2 ^ followBits y < 4 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by omega)
    have b : followBits y ≤ 10 := by
      have : 2 ^ followBits y < 2 ^ 11 := by omega
      have := (Nat.pow_lt_pow_iff_right (show 1 < 2 by decide)).mp this
      omega
    rw [show prefixOf y = _ from if_neg tiny]; omega

/-! ## The items -/

section
variable (any : ItemsFollowed.Any) (s : ItemsFollowed.State)

theorem below_is {y : Nat} (small : y < 2 ^ 20) : (y + 1 + (2 ^ 32 - 1)) % 2 ^ 32 = y := by omega

/-- The number of bits, as the C code has it -/
theorem bits_is {y : Nat} (small : y < 2 ^ 20) : ((if (decide (y < 2)) then 0 else (30 - (31 - Nat.log2 y : Int))) : Int) = (followBits y : Int) := by
  unfold followBits
  by_cases tiny : y < 2
  · simp only [tiny, decide_true, if_true]; rfl
  · have one : 1 ≤ Nat.log2 y := by
      have high : y < 2 ^ (Nat.log2 y + 1) := Nat.lt_log2_self
      rcases Nat.eq_zero_or_pos (Nat.log2 y) with z | p
      · rw [z] at high; omega
      · exact p
    simp only [tiny, decide_false, if_false, Bool.false_eq_true]; omega

theorem count_is {y : Nat} (small : y < 2 ^ 20) : itemsSayCount any s (y + 1) = 1 + (followBits y + 5) / 6 := by
  have few : followBits y ≤ 18 := by
    by_cases tiny : y < 2
    · rw [show followBits y = 0 from if_pos tiny]; omega
    · exact (highest (by omega) small).1
  unfold itemsSayCount
  rw [below_is small, bits_is small, Int.tdiv_eq_ediv_of_nonneg (by omega)]
  omega

theorem first_is {y first : Nat} (small : y < 2 ^ 20) (low : first < 2 ^ 16) : itemsSayNumber any s (y + 1) first 0 = first + prefixOf y := by
  have p := prefix_small small
  unfold itemsSayNumber
  simp only [below_is small, bits_is small, Int.toNat_natCast, Nat.shiftRight_eq_div_pow, beq_self_eq_true, if_true]
  by_cases tiny : y < 2
  · simp only [tiny, decide_true, if_true]
    rw [show prefixOf y = y from if_pos tiny]; omega
  · have few := (highest (by omega) small).1
    simp only [tiny, decide_false, if_false, Bool.false_eq_true]
    rw [show prefixOf y = _ from if_neg tiny] at p ⊢
    have : (2 * (followBits y : Int) % 2 ^ 32).toNat = 2 * followBits y := by omega
    rw [this]
    generalize y / 2 ^ followBits y = q at p ⊢
    omega

/-- Piece k has the next bits. -/
theorem piece_is {y first k : Nat} (small : y < 2 ^ 20) (one : 1 ≤ k) (there : 6 * (k - 1) < followBits y) :
    itemsSayNumber any s (y + 1) first k = 2112 + (2 ^ pieceLong y k + restBits y / 2 ^ (6 * (k - 1)) % 2 ^ pieceLong y k) := by
  have few : followBits y ≤ 18 := by
    by_cases tiny : y < 2
    · rw [show followBits y = 0 from if_pos tiny]; omega
    · exact (highest (by omega) small).1
  have k' : Int.bmod ((k : Nat) : Int) (2 ^ 32) = k := by
    rw [Int.bmod_eq_of_le (by omega) (by omega)]
  have long : ((if (decide (((followBits y : Int) - (6 * ((k : Int) - 1))) < 6)) then ((followBits y : Int) - (6 * ((k : Int) - 1))) else 6) : Int) = (pieceLong y k : Int) := by
    unfold pieceLong
    by_cases l : ((followBits y : Int) - (6 * ((k : Int) - 1))) < 6
    · simp only [l, decide_true, if_true]; omega
    · simp only [l, decide_false, if_false, Bool.false_eq_true]; omega
  have begin : (6 * ((k : Int) - 1)).toNat = 6 * (k - 1) := by omega
  have most : pieceLong y k ≤ 6 := Nat.min_le_right _ _
  have p : ∀ b ≤ 18, ((1 <<< b) % 2 ^ 32 + (2 ^ 32 - 1)) % 2 ^ 32 = 2 ^ b - 1 := by decide
  have p' : ∀ b ≤ 6, (2112 + (1 <<< b) % 2 ^ 32) % 2 ^ 32 = 2112 + 2 ^ b ∧ 2 ^ b ≤ 64 := by decide
  have zero : (k == 0) = false := by simp; omega
  unfold itemsSayNumber
  simp only [below_is small, bits_is small, k', long, begin, Int.toNat_natCast, zero, Bool.false_eq_true, if_false, p _ few, p _ (Nat.le_trans most (by decide)), (p' _ most).1, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow]
  have low := Nat.mod_lt (y % 2 ^ followBits y / 2 ^ (6 * (k - 1))) (Nat.two_pow_pos (pieceLong y k))
  have := (p' _ most).2
  unfold restBits
  omega
end

/-- The bits of all pieces, one behind the other, are the additional bits. -/
theorem piece_bits {y k j : Nat} (hj : j < pieceLong y k) : (restBits y / 2 ^ (6 * (k - 1)) % 2 ^ pieceLong y k).testBit j = (restBits y).testBit (6 * (k - 1) + j) := by
  rw [Nat.testBit_mod_two_pow, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
  simp only [hj, decide_true, Bool.true_and]

end Kotsubu.Spec.Writer.Followed
