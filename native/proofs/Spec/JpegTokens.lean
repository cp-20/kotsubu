import Spec.JpegTokensFollowed
import Spec.JpegCodes
import Spec.WriterAppend

/-! # Long runs and large levels in the JPEG writer

A symbol token carries the high bits of a level. A raw token, if
needed, supplies its low bits. Show what the reader gets from the
two words in file order, including the case of an empty second word. -/

namespace Kotsubu.Spec.Jpeg.Tokens
open TokensFollowed

/-- Each complete run of zeros stands for sixteen places. -/
theorem zeros (z : Nat) :
    jpegTokenZeros {} {} (z / 16 : Nat) (z % 16 : Nat) = z := by
  unfold jpegTokenZeros
  omega

theorem more (initial value n : Nat) (small : value < 2 ^ n) :
    (Writer.high n value).foldl Writer.extend initial = initial * 2 ^ n + value := by
  induction n generalizing value with
  | zero =>
    have zero : value = 0 := by simpa using small
    subst value
    simp [Writer.high, Writer.Word.bits]
  | succ n ih =>
    rw [Nat.pow_succ] at small
    rw [Writer.high_succ, List.foldl_append, ih _ (by omega)]
    simp only [List.foldl_cons, List.foldl_nil, Writer.extend, Writer.testBit_zero_value,
      Nat.pow_succ, ← Nat.mul_assoc]
    omega

theorem field (x y : Writer.Word) (a : x.Clean) (b : y.Clean) :
    ((((x.join .jpeg y).bits .jpeg).foldl Writer.extend 0 : Nat) : Int) =
      jpegTokenField {} {} x.value (2 ^ y.size : Nat) y.value := by
  rw [Writer.Word.join_bits .jpeg a b, List.foldl_append]
  change (((Writer.high y.size y.value).foldl Writer.extend
    ((Writer.high x.size x.value).foldl Writer.extend 0) : Nat) : Int) = _
  rw [Writer.high_value a, more _ _ _ b]
  simp [jpegTokenField]

theorem sign (value n : Nat) (positive : 0 < n) :
    jpegTokenSign {} {} value (2 ^ n : Nat) = extend value n := by
  have twice : 2 ^ n = (2 ^ (n - 1) : Nat) * 2 := by
    rw [← Nat.pow_succ, show (n - 1).succ = n by omega]
  have cast : (2 : Int) ^ n = ((2 ^ n : Nat) : Int) := by simp
  unfold jpegTokenSign extend
  simp only [decide_eq_true_eq, cast]
  split <;> split <;> omega

/-- The bound on the combined field ensures that
    even the first token contributes no bits above its declared width. -/
theorem first (x y : Writer.Word)
    (fits : jpegTokenField {} {} x.value (2 ^ y.size : Nat) y.value < ((2 ^ (x.size + y.size) : Nat) : Int)) :
    x.Clean := by
  have bound : x.value * 2 ^ y.size + y.value < 2 ^ (x.size + y.size) := by
    apply Int.ofNat_lt.mp
    simpa [jpegTokenField] using fits
  rw [Nat.pow_add] at bound
  apply Nat.lt_of_not_ge
  intro bad
  have h := Nat.mul_le_mul_right (2 ^ y.size) bad
  omega

/-- The combined payload is clean and the JPEG reader gets the signed
    coefficient checked against the original levels in the C proof. -/
theorem read (x y : Writer.Word) (level : Int) (positive : 0 < x.size + y.size)
    (tail : y.Clean)
    (fits : jpegTokenField {} {} x.value (2 ^ y.size : Nat) y.value < ((2 ^ (x.size + y.size) : Nat) : Int))
    (exact : jpegTokenSign {} {} (jpegTokenField {} {} x.value (2 ^ y.size : Nat) y.value)
      (2 ^ (x.size + y.size) : Nat) = level) :
    (x.join .jpeg y).Clean ∧
      extend (((x.join .jpeg y).bits .jpeg).foldl Writer.extend 0) (x.size + y.size) = level := by
  have head := first x y fits
  refine ⟨Writer.Word.join_clean .jpeg head tail, ?_⟩
  rw [← sign _ _ positive, field x y head tail, exact]

/-- info: 'Kotsubu.Spec.Jpeg.Tokens.zeros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms zeros

/-- info: 'Kotsubu.Spec.Jpeg.Tokens.more' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms more

/-- info: 'Kotsubu.Spec.Jpeg.Tokens.field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms field

/-- info: 'Kotsubu.Spec.Jpeg.Tokens.sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sign

/-- info: 'Kotsubu.Spec.Jpeg.Tokens.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms first

/-- info: 'Kotsubu.Spec.Jpeg.Tokens.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms read

end Kotsubu.Spec.Jpeg.Tokens
