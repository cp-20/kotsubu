import Spec.JpegRefinementSource

/-! # Correction bits from the original coefficient magnitudes

An old nonzero level contributes its next magnitude bit. A
zero or a new sign contributes no correction bit. The order
of bits follows the order of coefficients in each band and
then the order of the squares. -/

namespace Kotsubu.Spec.Jpeg.RefinementDigits
open ACSource ACChange RefinementQuiet RefinementSource Refine

def digit (low : Nat) (v : Int) : Option Bool :=
  let n := v.natAbs / 2 ^ low
  if 1 < n then some (decide (n % 2 = 1)) else none

def digits (scan : Scan) (q : Nat → Int) : Nat → Nat → List Bool
  | _, 0 => []
  | i, n + 1 => (digit scan.low (q i)).toList ++ digits scan q (i + 1) n

def square (scan : Scan) (q : Nat → Int) := digits scan q scan.first (length scan)

variable {scan : Scan} {q : Nat → Int} {i n : Nat}

theorem value (low : Nat) (v : Int) : mark (entry low v) = digit low v := by
  rw [entry, choose, digit]
  dsimp only
  generalize v.natAbs / 2 ^ low = m
  split
  · rename_i zero
    rw [ite_eq_right (by omega)]
    rfl
  · split
    · rw [ite_eq_right (by omega)]
      rfl
    · rw [ite_eq_left (by omega)]
      rfl

theorem pathBits (left : scan.first ≤ i) (right : i + n ≤ scan.last + 1) (q : Nat → Int) :
    bits (path (cells scan q) i n) = digits scan q i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have head : mark (cells scan q i) = digit scan.low (q i) := by
      rw [cells, ite_eq_left ⟨left, by omega⟩, value]
    have tail := ih (i := i + 1) (by omega) (by omega)
    rw [path, head, digits]
    cases h : digit scan.low (q i) with
    | none => exact tail
    | some b => exact congrArg (b :: ·) tail

theorem one (order : ACTarget.band scan) (q : Nat → Int) :
    bits (block scan q).path = square scan q := by
  have h := order.1
  exact pathBits (Nat.le_refl _) (n := length scan) (by rw [length]; omega) q

theorem many (order : ACTarget.band scan) (qs : List (Nat → Int)) :
    ACMany.corrections (qs.map (block scan)) = qs.flatMap (square scan) := by
  unfold ACMany.corrections
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, ih, one order]
/-- info: 'Kotsubu.Spec.Jpeg.RefinementDigits.value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms value

/-- info: 'Kotsubu.Spec.Jpeg.RefinementDigits.pathBits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pathBits

/-- info: 'Kotsubu.Spec.Jpeg.RefinementDigits.one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms one

/-- info: 'Kotsubu.Spec.Jpeg.RefinementDigits.many' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms many

end Kotsubu.Spec.Jpeg.RefinementDigits
