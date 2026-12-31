import Spec.JpegSequentialBlock

/-! # A whole zigzag array from its nonzero entries

Drop exactly the zeros in positions 1 through 63. At a position
already visited by the encoder, the corresponding output equals
the source. Every position still ahead is blank. -/

namespace Kotsubu.Spec.Jpeg.Dense
open Sparse SequentialBlock

def collect (q : Nat → Int) : Nat → Nat → Levels
  | _, 0 => []
  | k, n + 1 =>
    let rest := collect q (k + 1) n
    if q k = 0 then rest else (k, q k) :: rest

def valid (q : Nat → Int) : Prop :=
  range (q 0) ∧ ∀ i, 1 ≤ i → i < 64 → (q i).natAbs < 1024

theorem earlier {scan k i xs} (ok : allows scan k xs) (le : i ≤ k) :
    allows scan i xs := by
  cases xs with
  | nil => trivial
  | cons iv xs =>
    obtain ⟨j, v⟩ := iv
    exact ⟨Nat.le_trans le ok.1, ok.2⟩

theorem allowed (p : Part) {q : Nat → Int} (ok : valid q) (k n : Nat)
    (pos : 1 ≤ k) (room : k + n ≤ 64) :
    allows (Places.sequential [p]) k (collect q k n) := by
  induction n generalizing k with
  | zero => trivial
  | succ n ih =>
    have more := ih (k + 1) (by omega) (by omega)
    have small := ok.2 k pos (by omega)
    rw [collect]
    dsimp only
    split
    · exact earlier more (by omega)
    next nz =>
      exact ⟨Nat.le_refl _, (show k ≤ 63 by omega), nz, small, (Signed.category _ 10).mpr small, more⟩

def through (q : Nat → Int) (k : Nat) (a : Array Int) :=
  a.size = 64 ∧ ∀ i, i < 64 → a[i]? = some (if i < k then q i else 0)

theorem put {q : Nat → Int} {k : Nat} {a : Array Int} (h : through q k a) :
    through q (k + 1) (a.setIfInBounds k (q k)) := by
  refine ⟨by rw [Array.size_setIfInBounds, h.1], ?_⟩
  intro i hi
  rw [Array.getElem?_setIfInBounds]
  by_cases same : i = k
  · subst k
    simp [h.1, hi]
  · simp [Ne.symm same, h.2 i hi, show i < k + 1 ↔ i < k by omega]

theorem zeros {q : Nat → Int} {k : Nat} {a : Array Int} (h : through q k a) (zero : q k = 0) :
    through q (k + 1) a := by
  refine ⟨h.1, ?_⟩
  intro i hi
  rw [h.2 i hi]
  by_cases same : i = k
  · simp [same, zero]
  · simp only [show i < k + 1 ↔ i < k by omega]

theorem copied (p : Part) (q : Nat → Int) (k n : Nat) (a : Array Int) (h : through q k a) :
    through q (k + n) (write (Places.sequential [p]) a (collect q k n)) := by
  induction n generalizing k a with
  | zero => exact h
  | succ n ih =>
    rw [collect, show k + (n + 1) = k + 1 + n by omega]
    dsimp only
    split
    next empty => exact ih (k + 1) a (zeros h empty)
    next =>
      rw [write]
      have low : (Places.sequential [p]).low = 0 := rfl
      rw [low, show (2 : Int) ^ (0 : Nat) = 1 by rfl, Int.mul_one]
      exact ih _ _ (put h)

def array (q : Nat → Int) := Array.ofFn (fun i : Fin 64 => q i.val)

theorem restored (p : Part) (q : Nat → Int) :
    levels p (q 0) (collect q 1 63) = array q := by
  have start : through q 0 blank := by
    exact ⟨by simp [blank], by intro i hi; simp [blank, hi]⟩
  have all : through q 64 (levels p (q 0) (collect q 1 63)) :=
    copied p q 1 63 _ (put start)
  apply Array.ext
  · simp [all.1, array]
  · intro i hi other
    have inside : i < 64 := by rw [all.1] at hi; exact hi
    have cell := all.2 i inside
    rw [Array.getElem?_eq_getElem hi, ite_eq_left inside] at cell
    simpa [array] using Option.some.inj cell

/-- info: 'Kotsubu.Spec.Jpeg.Dense.earlier' does not depend on any axioms -/
#guard_msgs in #print axioms earlier

/-- info: 'Kotsubu.Spec.Jpeg.Dense.allowed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms allowed

/-- info: 'Kotsubu.Spec.Jpeg.Dense.put' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms put

/-- info: 'Kotsubu.Spec.Jpeg.Dense.zeros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms zeros

/-- info: 'Kotsubu.Spec.Jpeg.Dense.copied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms copied

/-- info: 'Kotsubu.Spec.Jpeg.Dense.restored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms restored

end Kotsubu.Spec.Jpeg.Dense
