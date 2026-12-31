import Spec.JpegRefineStep

/-! # Which AC entries have their own sign in a later scan

The current magnitude is the integer part of the original
magnitude in units of this scan. The preceding scan had units
twice as large. A zero in both needs no bits. A first nonzero
value has its own sign. An older value gets just the low bit. -/

namespace Kotsubu.Spec.Jpeg.ACChange
open Refine RefineStep

inductive Cell where
  | blank
  | first (positive : Bool)
  | old (level : Int) (bit : Bool)

def before : Cell → Int
  | .blank | .first _ => 0
  | .old v _ => v

def after (low : Nat) : Cell → Int
  | .blank => 0
  | .first p => value p low
  | .old v b => update low v b

def good : Cell → Prop
  | .old v _ => v ≠ 0
  | _ => True

def scaled (positive : Bool) (low n : Nat) := (n : Int) * value positive low

def choose (positive : Bool) (low n : Nat) : Cell :=
  if n = 0 then .blank
  else if n = 1 then .first positive
  else .old (scaled positive (low + 1) (n / 2)) (decide (n % 2 = 1))

def entry (low : Nat) (v : Int) := choose (decide (0 ≤ v)) low (v.natAbs / 2 ^ low)

def approx (low : Nat) (v : Int) := scaled (decide (0 ≤ v)) low (v.natAbs / 2 ^ low)

theorem digit (n : Nat) : n = 2 * (n / 2) + (decide (n % 2 = 1)).toNat := by
  by_cases one : n % 2 = 1 <;> simp [one] <;> omega

theorem previous (p : Bool) (low n : Nat) :
    before (choose p low n) = scaled p (low + 1) (n / 2) := by
  unfold choose
  split
  · subst n; simp [before, scaled]
  split
  · subst n; simp [before, scaled]
  · rfl

theorem old (p : Bool) (low n : Nat) (many : 1 < n) :
    let a := scaled p (low + 1) (n / 2)
    a ≠ 0 ∧ update low a (decide (n % 2 = 1)) = scaled p low n := by
  have pwr : 0 < (2 : Int) ^ (low + 1) := by
    have h : 0 < (2 : Nat) ^ (low + 1) := Nat.pow_pos (by decide)
    simpa using Int.ofNat_lt.mpr h
  have positive : 0 < ((n / 2 : Nat) : Int) * 2 ^ (low + 1) :=
    Int.mul_pos (by omega) pwr
  have negative : -(((n / 2 : Nat) : Int) * 2 ^ (low + 1)) < 0 := by omega
  have parts : (n : Int) * 2 ^ low =
      ((n / 2 : Nat) : Int) * 2 ^ (low + 1) + ((decide (n % 2 = 1)).toNat : Int) * 2 ^ low := by
    have h : (n : Int) = 2 * ((n / 2 : Nat) : Int) + ((decide (n % 2 = 1)).toNat : Int) := by
      have := digit n
      omega
    conv => lhs; lhs; rw [h]
    rw [Int.add_mul, Int.pow_succ', ← Int.mul_assoc, Int.mul_comm (2 : Int)]
  cases p
  · simp only [scaled, value, Bool.false_eq_true, ↓reduceIte, Int.mul_neg, update,
      Int.sign_eq_neg_one_of_neg negative, Int.neg_mul, Int.one_mul]
    constructor <;> omega
  · simp only [scaled, value, ↓reduceIte, update, Int.sign_eq_one_of_pos positive, Int.one_mul]
    constructor <;> omega

theorem current (p : Bool) (low n : Nat) :
    good (choose p low n) ∧ after low (choose p low n) = scaled p low n := by
  unfold choose
  split
  · subst n; simp [good, after, scaled]
  split
  · subst n; simp [good, after, scaled]
  · exact old p low n (by omega)

theorem measured (low : Nat) (v : Int) :
    good (entry low v) ∧ before (entry low v) = approx (low + 1) v ∧
      after low (entry low v) = approx low v := by
  unfold entry approx
  have ok := current (decide (0 ≤ v)) low (v.natAbs / 2 ^ low)
  exact ⟨ok.1, by rw [previous, Nat.div_div_eq_div_mul, Nat.pow_succ], ok.2⟩

theorem exactLevel (v : Int) : approx 0 v = v := by
  by_cases sign : 0 ≤ v <;> simp [approx, scaled, value, sign] <;> omega

/-- info: 'Kotsubu.Spec.Jpeg.ACChange.digit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms digit

/-- info: 'Kotsubu.Spec.Jpeg.ACChange.previous' depends on axioms: [propext] -/
#guard_msgs in #print axioms previous

/-- info: 'Kotsubu.Spec.Jpeg.ACChange.old' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms old

/-- info: 'Kotsubu.Spec.Jpeg.ACChange.current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms current

/-- info: 'Kotsubu.Spec.Jpeg.ACChange.measured' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms measured

/-- info: 'Kotsubu.Spec.Jpeg.ACChange.exactLevel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exactLevel

end Kotsubu.Spec.Jpeg.ACChange
