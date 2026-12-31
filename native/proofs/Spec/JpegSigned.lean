import Spec.JpegTokens

/-! # JPEG signed amplitudes

The width is the bit length of the absolute coefficient or of a
difference of means. Match put_level's low bits of a signed C
expression, including the zero-width case. Recover the signed
value with the same extension as the JPEG reader. -/

namespace Kotsubu.Spec.Jpeg.Signed
open Writer

def width (v : Int) := if v = 0 then 0 else v.natAbs.log2 + 1

def adjusted (v : Int) : Int := v - (if v < 0 then 1 else 0)

def payload (v : Int) := (adjusted v % (2 ^ width v : Nat)).toNat

def masked (v : Int) := (adjusted v % (2 ^ 32 : Nat)).toNat &&& (2 ^ width v - 1)

theorem fits (v : Int) : v.natAbs < 2 ^ width v := by
  by_cases zero : v = 0
  · simp [zero, width]
  rw [width, ite_eq_right zero]
  exact Nat.lt_log2_self

theorem category (v : Int) (n : Nat) : width v ≤ n ↔ v.natAbs < 2 ^ n := by
  by_cases zero : v = 0
  · simp [width, zero, Nat.two_pow_pos]
  rw [width, ite_eq_right zero, Nat.succ_le_iff, Nat.log2_lt (by omega)]

theorem c_bits {v : Int} (bound : v.natAbs < 2 ^ 31) : masked v = payload v := by
  have w := (category v 31).mpr bound
  have div : ((2 ^ width v : Nat) : Int) ∣ ((2 ^ 32 : Nat) : Int) := by
    obtain ⟨x, hx⟩ := Nat.pow_dvd_pow 2 (show width v ≤ 32 by omega)
    exact ⟨x, by rw [hx, Int.natCast_mul]⟩
  have pos : (0 : Int) < ((2 ^ width v : Nat) : Int) :=
    Int.ofNat_lt.mpr (Nat.two_pow_pos _)
  unfold masked payload
  rw [Nat.and_two_pow_sub_one_eq_mod, ← Int.ofNat_inj, Int.natCast_emod,
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide : ((2 ^ 32 : Nat) : Int) ≠ 0)),
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega : ((2 ^ width v : Nat) : Int) ≠ 0)),
    Int.emod_emod_of_dvd _ div]

/-- For a negative value, subtracting one and taking the low bits
    adds the mask. The same addition appears in mean_kinds. -/
theorem corrected (v : Int) :
    (payload v : Int) = v + (if v < 0 then ((2 ^ width v : Nat) : Int) - 1 else 0) := by
  have h := fits v
  unfold payload adjusted
  by_cases neg : v < 0
  · rw [ite_eq_left neg, ite_eq_left neg]
    have plus : ∀ a n : Int, a % n = (a + n) % n := by
      intro a n
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, show a - (a + n) = -n by omega]
      exact Int.emod_eq_zero_of_dvd ⟨-1, by simp⟩
    rw [plus, Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  · rw [ite_eq_right neg, ite_eq_right neg, Int.emod_eq_of_lt (by omega) (by omega)]
    omega

theorem clean (v : Int) : payload v < 2 ^ width v := by
  have sign := corrected v
  have := fits v
  split at sign <;> omega

theorem restored (v : Int) : extend (payload v) (width v) = v := by
  by_cases zero : v = 0
  · subst v
    decide
  have sign := corrected v
  have high := Nat.log2_self_le (show v.natAbs ≠ 0 by omega)
  have cast : (2 : Int) ^ width v = ((2 ^ width v : Nat) : Int) := by simp
  unfold extend
  rw [cast]
  rw [width, ite_eq_right zero, Nat.pow_succ] at sign ⊢
  simp only [Nat.add_sub_cancel]
  split at sign <;> split <;> omega

theorem read (v : Int) (bound : v.natAbs < 2 ^ 31) :
    let w : Word := ⟨width v, masked v⟩
    w.Clean ∧ extend ((w.bits .jpeg).foldl Writer.extend 0) w.size = v := by
  rw [c_bits bound]
  refine ⟨clean v, ?_⟩
  change extend ((high (width v) (payload v)).foldl Writer.extend 0) (width v) = v
  rw [high_value (clean v), restored]
/-- info: 'Kotsubu.Spec.Jpeg.Signed.fits' depends on axioms: [propext] -/
#guard_msgs in #print axioms fits

/-- info: 'Kotsubu.Spec.Jpeg.Signed.category' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms category

/-- info: 'Kotsubu.Spec.Jpeg.Signed.c_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms c_bits

/-- info: 'Kotsubu.Spec.Jpeg.Signed.corrected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms corrected

/-- info: 'Kotsubu.Spec.Jpeg.Signed.clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms clean

/-- info: 'Kotsubu.Spec.Jpeg.Signed.restored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms restored

/-- info: 'Kotsubu.Spec.Jpeg.Signed.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms read

end Kotsubu.Spec.Jpeg.Signed
