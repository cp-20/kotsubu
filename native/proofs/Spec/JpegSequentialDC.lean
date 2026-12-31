import Spec.JpegCheckedAC

/-! # The first token of a sequential JPEG square

The category of a DC difference is in the other half of the symbol
from the AC category. A zero difference has category zero, with no
amplitude bits. The largest differences have eleven bits. -/

namespace Kotsubu.Spec.Jpeg.SequentialDC
open TokensFollowed ObservedAC

def category (a : Nat) := kind 7 a / 16 % 16
def more (a : Nat) := category a - 7

structure Says (side a b : Nat) (v : Int) : Prop where
  tag : kind 7 a % 16 = 11
  table : kind 7 a / 256 = side
  bound : category a ≤ 11
  rest : if more a = 0 then b = 0
    else kind 7 b = 15 + 16 * (more a - 1) ∧ low 7 b < 2 ^ more a
  clean : low 7 a * 2 ^ more a + low 7 b < 2 ^ category a
  signed : jpegTokenSign {} {} (jpegTokenField {} {} (low 7 a) (2 ^ more a : Nat) (low 7 b))
    (2 ^ category a : Nat) = v

variable {side a b : Nat} {v : Int}

theorem zero (h : Says side a b v) (none : category a = 0) :
    low 7 a = 0 ∧ b = 0 ∧ v = 0 := by
  have tail := h.rest
  have endAt : more a = 0 := by rw [more, none]
  rw [ite_eq_left endAt] at tail
  have clean := h.clean
  rw [none, endAt, Nat.pow_zero, Nat.mul_one] at clean
  have high : low 7 a = 0 := by omega
  have read := h.signed
  rw [high, tail, endAt, none] at read
  exact ⟨high, tail, read.symm⟩

theorem split (h : Says side a b v) :
    Signed.width v = category a ∧ Signed.payload v / 2 ^ more a = low 7 a ∧
      Signed.payload v % 2 ^ more a = low 7 b := by
  by_cases none : category a = 0
  · obtain ⟨high, tail, same⟩ := zero h none
    rw [high, tail, same, more, none]
    decide
  have last := h.rest
  have fit : low 7 b < 2 ^ more a := by
    split at last
    · rw [last, low, Nat.zero_mod]
      exact Nat.two_pow_pos _
    · exact last.2
  exact Amplitude.unique (Nat.pos_of_ne_zero none) fit h.clean h.signed

theorem symbol (h : Says side a b v) :
    Kinds.token side (Signed.width v) 11 = kind 7 a := by
  have tag := h.tag
  have table := h.table
  rw [Kinds.token, (split h).1, category]
  omega

theorem fields (h : Says side a b v) :
    (Fragments.first 7 (Events.amplitude v)).value = low 7 a ∧
    (Fragments.last 7 (Events.amplitude v)).value = low 7 b := by
  obtain ⟨w, first, last⟩ := split h
  have bits : v.natAbs < 2 ^ 31 := (Signed.category v 31).mp
    (Nat.le_trans (Nat.le_of_eq w) (Nat.le_trans h.bound (by decide)))
  simp only [Fragments.first, Fragments.last, Events.amplitude, Signed.c_bits bits, w,
    Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]
  exact ⟨first, last⟩

theorem suffix (h : Says side a b v) (extra : more a ≠ 0) :
    TokenBuffer.value 3 (Fragments.raw (Fragments.last 7 (Events.amplitude v))) = b := by
  have rest := h.rest
  rw [ite_eq_right extra] at rest
  have raw : (Fragments.raw (Fragments.last 7 (Events.amplitude v))).kind = kind 7 b := by
    simp only [Fragments.raw, Fragments.last, Events.amplitude, Kinds.token, (split h).1,
      rest.1, more, Nat.zero_mul, Nat.zero_add]
    omega
  rw [TokenBuffer.value, raw]
  change kind 7 b * 2 ^ 7 + (Fragments.last 7 (Events.amplitude v)).value = b
  rw [(fields h).2, joined]

def words (a b : Nat) := if more a = 0 then [a] else [a, b]

theorem exactWords (h : Says side a b v) :
    (Events.dc 3 side v).map (TokenBuffer.value 3) = words a b := by
  have first : TokenBuffer.value 3 (Fragments.head 7 (Kinds.token side (Signed.width v) 11)
      side (Signed.width v) (Events.amplitude v)) = a := by
    simp only [TokenBuffer.value, Fragments.head, symbol h, (fields h).1]
    exact joined 7 a
  rw [Events.dc, ite_eq_right (by decide : (3 : Nat) ≠ 0), Fragments.put, List.map_cons, first, words]
  have size : (Events.amplitude v).size = category a := (split h).1
  rw [size]
  by_cases none : more a = 0
  · rw [ite_eq_left none, ite_eq_right (show ¬ 7 < category a by unfold more at none; omega)]
    rfl
  · rw [ite_eq_right none, ite_eq_left (show 7 < category a by unfold more at none; omega),
      List.map_cons, suffix h none]
    rfl
/-- info: 'Kotsubu.Spec.Jpeg.SequentialDC.zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms zero

/-- info: 'Kotsubu.Spec.Jpeg.SequentialDC.split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms split

/-- info: 'Kotsubu.Spec.Jpeg.SequentialDC.symbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms symbol

/-- info: 'Kotsubu.Spec.Jpeg.SequentialDC.fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fields

/-- info: 'Kotsubu.Spec.Jpeg.SequentialDC.suffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms suffix

/-- info: 'Kotsubu.Spec.Jpeg.SequentialDC.exactWords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exactWords

end Kotsubu.Spec.Jpeg.SequentialDC
