import Spec.JpegTokens
import Spec.JpegSigned

/-! # Uniqueness of a JPEG amplitude in the writer's token list

The check on the C output gives a bound and a signed reading of
the payload. It does not assume the category chosen by the writer.
Recover that category, then both parts of the payload. -/

namespace Kotsubu.Spec.Jpeg.Amplitude
open TokensFollowed

theorem range {n x : Nat} {v : Int} (pos : 0 < n) (small : x < 2 ^ n)
    (same : extend x n = v) :
    2 ^ (n - 1) ≤ v.natAbs ∧ v.natAbs < 2 ^ n := by
  have twice : 2 ^ n = 2 ^ (n - 1) * 2 := by
    rw [← Nat.pow_succ, show (n - 1).succ = n by omega]
  have cast : (2 : Int) ^ n = ((2 ^ n : Nat) : Int) := by simp
  unfold extend at same
  rw [cast] at same
  split at same <;> omega

theorem category {n x : Nat} {v : Int} (pos : 0 < n) (small : x < 2 ^ n)
    (same : extend x n = v) : Signed.width v = n := by
  have bounds := range pos small same
  have upper := (Signed.category v n).mpr bounds.2
  have lower : ¬ Signed.width v ≤ n - 1 := fun h =>
    Nat.not_lt_of_ge bounds.1 ((Signed.category v (n - 1)).mp h)
  omega

theorem canonical {n x : Nat} {v : Int} (pos : 0 < n) (small : x < 2 ^ n)
    (same : extend x n = v) : Signed.payload v = x := by
  have sign := Signed.corrected v
  rw [category pos small same] at sign
  have cast : (2 : Int) ^ n = ((2 ^ n : Nat) : Int) := by simp
  have twice : 2 ^ n = 2 ^ (n - 1) * 2 := by
    rw [← Nat.pow_succ, show (n - 1).succ = n by omega]
  unfold extend at same
  rw [cast] at same
  split at same <;> split at sign <;> omega

theorem splitField {a b extra : Nat} (small : b < 2 ^ extra) :
    (a * 2 ^ extra + b) / 2 ^ extra = a ∧ (a * 2 ^ extra + b) % 2 ^ extra = b := by
  rw [Nat.mul_comm a, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt small, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt small]
  exact ⟨rfl, rfl⟩

theorem unique {n a b extra : Nat} {v : Int} (pos : 0 < n)
    (last : b < 2 ^ extra) (small : a * 2 ^ extra + b < 2 ^ n)
    (same : jpegTokenSign {} {} (jpegTokenField {} {} a (2 ^ extra : Nat) b) (2 ^ n : Nat) = v) :
    Signed.width v = n ∧ Signed.payload v / 2 ^ extra = a ∧ Signed.payload v % 2 ^ extra = b := by
  have join : jpegTokenField {} {} a (2 ^ extra : Nat) b = ((a * 2 ^ extra + b : Nat) : Int) := by
    simp [jpegTokenField]
  rw [join, Tokens.sign _ _ pos] at same
  exact ⟨category pos small same, by rw [canonical pos small same]; exact splitField last⟩
/-- info: 'Kotsubu.Spec.Jpeg.Amplitude.range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms range

/-- info: 'Kotsubu.Spec.Jpeg.Amplitude.category' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms category

/-- info: 'Kotsubu.Spec.Jpeg.Amplitude.canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms canonical

/-- info: 'Kotsubu.Spec.Jpeg.Amplitude.splitField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms splitField

/-- info: 'Kotsubu.Spec.Jpeg.Amplitude.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms unique

end Kotsubu.Spec.Jpeg.Amplitude
