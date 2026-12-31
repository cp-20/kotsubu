import Spec.JpegSequentialDC
import Spec.JpegMeans

/-! # Reading the three fields of a progressive JPEG DC word

The high bit selects the component table. The next four bits
count the amplitude bits, which fit in the remaining eleven.
A zero-sized difference still occupies exactly one token. -/

namespace Kotsubu.Spec.Jpeg.MeanField
open TokensFollowed ObservedAC SequentialBlock

def category (a : Nat) := kind 11 a % 16

structure Says (side a : Nat) (change : Int) : Prop where
  table : kind 11 a / 16 = side
  width : category a ≤ 11
  clean : low 11 a < 2 ^ category a
  signed : jpegTokenSign {} {} (jpegTokenField {} {} (low 11 a) 1 0) (2 ^ category a : Nat) = change

variable {a side : Nat} {v previous value : Int}

theorem zero (h : Says side a v) (none : category a = 0) : low 11 a = 0 ∧ v = 0 := by
  have fits := h.clean
  rw [none, Nat.pow_zero] at fits
  have small : low 11 a = 0 := by omega
  have signed := h.signed
  rw [small, none] at signed
  exact ⟨small, signed.symm⟩

theorem payload (h : Says side a v) :
    Signed.width v = category a ∧ Signed.payload v = low 11 a := by
  by_cases none : category a = 0
  · obtain ⟨bits, empty⟩ := zero h none
    rw [bits, empty, none]
    decide
  have read := Amplitude.unique (n := category a) (a := low 11 a) (b := 0) (extra := 0) (v := v)
    (Nat.pos_of_ne_zero none) (by decide) (by simpa using h.clean) h.signed
  exact ⟨read.1, by simpa using read.2.1⟩

theorem bound (h : Says side a v) : v.natAbs < 2 ^ 11 := by
  apply (Signed.category v 11).mp
  rw [(payload h).1]
  exact h.width

theorem word (h : Says side a v) : Means.word side v = a := by
  obtain ⟨size, bits⟩ := payload h
  have small : v.natAbs < 2 ^ 31 :=
    Nat.lt_of_lt_of_le (bound h) (by decide)
  rw [Means.word, size, Signed.c_bits small, bits, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  have table := h.table
  unfold category kind low at *
  omega

theorem one (old : range previous) (now : range value) (h : Says side a (value - previous)) :
    (Means.words side previous value).map (TokenBuffer.value 0) = [a] := by
  rw [Means.one old now, word h]

theorem unique (old : range previous) (now : range value) {other : Int}
    (first : Says side a (value - previous)) (second : Says side a (other - previous)) :
    other = value ∧ (Means.words side previous other).map (TokenBuffer.value 0) = [a] := by
  have eq := first.signed.symm.trans second.signed
  have same : other = value := by omega
  exact ⟨same, one old (same.symm ▸ now) second⟩
/-- info: 'Kotsubu.Spec.Jpeg.MeanField.zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms zero

/-- info: 'Kotsubu.Spec.Jpeg.MeanField.payload' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms payload

/-- info: 'Kotsubu.Spec.Jpeg.MeanField.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bound

/-- info: 'Kotsubu.Spec.Jpeg.MeanField.word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms word

/-- info: 'Kotsubu.Spec.Jpeg.MeanField.one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms one

/-- info: 'Kotsubu.Spec.Jpeg.MeanField.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms unique

end Kotsubu.Spec.Jpeg.MeanField
