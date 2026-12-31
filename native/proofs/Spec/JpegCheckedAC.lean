import Spec.JpegObservedAC

/-! # A checked JPEG AC interval is exactly the expected word list

Read up to three full skips at the front of the interval. The
remaining symbol, with at most one raw word, comes from the same
gap and coefficient. Both sequential and initial scans use this
layout, with different payload widths. -/

namespace Kotsubu.Spec.Jpeg.CheckedAC
open ObservedAC

def skip (p side : Nat) := (side * 256 + 240) * 2 ^ p

def rest (p a b : Nat) := if extra p a = 0 then [a] else [a, b]

structure Interval (p side gap a b : Nat) (v : Int) (xs : List Nat) : Prop where
  short : gap < 64
  one : 16 ≤ gap → xs[0]? = some (skip p side)
  two : 32 ≤ gap → xs[1]? = some (skip p side)
  three : 48 ≤ gap → xs[2]? = some (skip p side)
  symbol : xs[gap / 16]? = some a
  raw : extra p a ≠ 0 → xs[gap / 16 + 1]? = some b
  size : xs.length = gap / 16 + 1 + (if extra p a = 0 then 0 else 1)
  fields : Says p side gap a b v

variable {p side gap a b mode : Nat} {v : Int} {xs : List Nat}

theorem skips (h : Interval p side gap a b v xs) :
    xs.take (gap / 16) = List.replicate (gap / 16) (skip p side) := by
  have few := h.short
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_take]
  by_cases inside : j < gap / 16
  · rw [ite_eq_left inside, List.getElem?_eq_getElem (by
      rw [List.length_replicate]; exact inside : j < (List.replicate (gap / 16) (skip p side)).length),
      List.getElem_replicate]
    have which : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases which with rfl | rfl | rfl
    · exact h.one (by omega)
    · exact h.two (by omega)
    · exact h.three (by omega)
  · rw [ite_eq_right inside, List.getElem?_eq_none (by rw [List.length_replicate]; omega)]

theorem suffix (h : Interval p side gap a b v xs) : xs.drop (gap / 16) = rest p a b := by
  have size := h.size
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_drop, rest]
  by_cases none : extra p a = 0
  · rw [ite_eq_left none] at size ⊢
    by_cases first : j = 0
    · subst j
      exact h.symbol
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
  · rw [ite_eq_right none] at size ⊢
    by_cases first : j = 0
    · subst j
      exact h.symbol
    by_cases second : j = 1
    · subst j
      exact h.raw none
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]

theorem payload (h : Says p side gap a b v)
    (type : mode = 1 ∨ mode = 3) (shift : Passes.shift mode = p) :
    (Events.ac mode side (gap % 16) v).map (TokenBuffer.value mode) = rest p a b := by
  have size : (if mode = 1 then 8 else 7) = p := by
    rw [← shift]
    rcases type with rfl | rfl <;> rfl
  have length : (Events.amplitude v).size = width p a := (ObservedAC.split h).1
  rw [Events.ac, size, Fragments.put, List.map_cons, ObservedAC.symbol h shift, rest, length]
  by_cases done : extra p a = 0
  · rw [ite_eq_left done, ite_eq_right (show ¬ p < width p a by unfold extra at done; omega)]
    rfl
  · have long := Nat.pos_of_ne_zero done
    rw [ite_eq_right done, ite_eq_left (show p < width p a by unfold extra at long; omega),
      List.map_cons, ObservedAC.continuation h shift long]
    rfl

theorem exactWords (h : Interval p side gap a b v xs)
    (type : mode = 1 ∨ mode = 3) (shift : Passes.shift mode = p) :
    (BandProgram.inputs mode side (Gaps.coding gap v)).map (TokenBuffer.value mode) = xs := by
  rw [Gaps.tokens, List.map_append, payload h.fields type shift, List.map_replicate]
  have zeros : TokenBuffer.value mode (Gaps.zeroToken side) = skip p side := by
    simp [TokenBuffer.value, Gaps.zeroToken, shift, skip]
  rw [zeros, ← skips h, ← suffix h, List.take_append_drop]
/-- info: 'Kotsubu.Spec.Jpeg.CheckedAC.skips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms skips

/-- info: 'Kotsubu.Spec.Jpeg.CheckedAC.suffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms suffix

/-- info: 'Kotsubu.Spec.Jpeg.CheckedAC.payload' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms payload

/-- info: 'Kotsubu.Spec.Jpeg.CheckedAC.exactWords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exactWords

end Kotsubu.Spec.Jpeg.CheckedAC
