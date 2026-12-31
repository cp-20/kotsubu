import Spec.JpegRefinementFold
import Spec.JpegRefinementCard

/-! # The compact list of AC levels in a band

Leave out every zero level, retaining signs and old levels
in their original order. Exactly the signs occupy token slots.
A subsequent sign makes corrections before it irrelevant to
the string that remains at the end of the band. -/

namespace Kotsubu.Spec.Jpeg.RefinementKept
open ACChange ACEnd RefinementFold ACRank

def retain : Cell → List Cell
  | .blank => []
  | c => [c]

def collect (xs : Nat → Cell) : Nat → Nat → List Cell
  | _, 0 => []
  | i, n + 1 => retain (xs i) ++ collect xs (i + 1) n

variable {xs : Nat → Cell} {i n : Nat}

theorem size (xs : Nat → Cell) (i n : Nat) : (collect xs i n).length ≤ n := by
  induction n generalizing i with
  | zero => simp [collect]
  | succ n ih =>
    have tail := ih (i + 1)
    rw [collect, List.length_append]
    cases xs i <;> simp only [retain, List.length_nil, List.length_cons] <;> omega

theorem count (xs : Nat → Cell) (i n : Nat) :
    owned (collect xs i n) = RefinementOrder.count xs i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [collect, RefinementOrder.count]
    cases xs i <;> simp [retain, ← ih, owned, List.filter_cons, token, Nat.add_comm 1]

theorem resets (later : upcoming xs i n = true) (a b : List Bool) :
    pending (collect xs i n) a = pending (collect xs i n) b := by
  induction n generalizing i a b with
  | zero => simp [upcoming] at later
  | succ n ih =>
    rw [upcoming] at later
    rw [collect]
    cases h : xs i with
    | blank => exact ih (i := i + 1) (by simpa [h] using later) a b
    | first p => rfl
    | old v x =>
      exact ih (i := i + 1) (by simpa [h] using later) (push a (.old v x)) (push b (.old v x))

theorem beforeSign (early later : List Cell) (bs : List Bool) (p : Bool) :
    pending (early ++ .first p :: later) bs = pending later [] := by
  simp [pending, push, token]

theorem correction (v : Int) (b : Bool) (later : List Cell) (bs : List Bool) :
    pending (.old v b :: later) bs = pending later (bs ++ [b]) := rfl
/-- info: 'Kotsubu.Spec.Jpeg.RefinementKept.size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms size

/-- info: 'Kotsubu.Spec.Jpeg.RefinementKept.count' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms count

/-- info: 'Kotsubu.Spec.Jpeg.RefinementKept.resets' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms resets

/-- info: 'Kotsubu.Spec.Jpeg.RefinementKept.beforeSign' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms beforeSign

/-- info: 'Kotsubu.Spec.Jpeg.RefinementKept.correction' does not depend on any axioms -/
#guard_msgs in #print axioms correction

end Kotsubu.Spec.Jpeg.RefinementKept
