import Spec.JpegInitialList

/-! # JPEG initial scans of the first eight AC places

A nonempty square gets a slot for its leading end only if a run
is pending. An end of one block is implicit. Longer runs need a
record at the position just before their levels are appended. -/

namespace Kotsubu.Spec.Jpeg.ShortNotes
open ACNotes

def front (s : State) (b : Block) := 0 < b.signs ∧ 0 < s.pending

def extra (s : State) (b : Block) := 0 < b.signs ∧ 1 < s.pending

instance (s : State) (b : Block) : Decidable (front s b) := by unfold front; infer_instance
instance (s : State) (b : Block) : Decidable (extra s b) := by unfold extra; infer_instance

def advance (s : State) (b : Block) : State :=
  let n := if b.signs = 0 then s.pending + 1 else if b.full then 0 else 1
  ⟨s.index + (if front s b then 1 else 0) + b.signs, n, decide (n = 1)⟩

def finish (s : State) : List Block → State
  | [] => s
  | b :: bs => finish (advance s b) bs

def records (s : State) : List Block → List Nat
  | [] => []
  | b :: bs =>
    if extra s b then ACRecord.word s :: records (advance s b) bs
    else records (advance s b) bs

def short (xs : List Block) := ∀ b ∈ xs, b.signs ≤ 8

theorem width (s : State) (b : Block) (small : b.signs ≤ 8) :
    (advance s b).index ≤ s.index + 9 ∧ (advance s b).pending ≤ s.pending + 1 := by
  by_cases has : front s b <;> by_cases empty : b.signs = 0 <;> cases last : b.full <;>
    simp only [advance, has, empty, last, ↓reduceIte, Bool.false_eq_true] <;> omega

theorem later (s : State) (b : Block) : s.index ≤ (advance s b).index := by
  simp only [advance]
  omega

theorem occupied {s : State} {b : Block} (pos : 0 < b.signs) : s.index < (advance s b).index := by
  simp only [advance]
  omega

theorem ordered (s : State) (xs : List Block) : s.index ≤ (finish s xs).index := by
  induction xs generalizing s with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.le_trans (later s x) (ih _)

theorem size (s : State) (xs : List Block) (ok : short xs) :
    (finish s xs).index ≤ s.index + 9 * xs.length ∧
    (finish s xs).pending ≤ s.pending + xs.length ∧
    (records s xs).length ≤ xs.length := by
  induction xs generalizing s with
  | nil => simp [finish, records]
  | cons b bs ih =>
    have first := width s b (ok b (by simp))
    have rest := ih (advance s b) (fun x hx => ok x (by simp [hx]))
    rw [finish, List.length_cons, records]
    split
    · rw [List.length_cons]
      omega
    · omega

theorem append (s : State) (left right : List Block) :
    finish s (left ++ right) = finish (finish s left) right := by
  induction left generalizing s with
  | nil => rfl
  | cons b bs ih => rw [List.cons_append, finish, finish, ih]

theorem room {run : Nat} {left right : List Block} {b : Block}
    (few : (left ++ b :: right).length ≤ 32) (ok : short (left ++ b :: right))
    (fits : run ≤ 32735) :
    let s := finish (beginAt run) left
    s.index < 2048 ∧ s.pending ≤ 32767 ∧ (finish s (b :: right)).index ≤ 2048 := by
  have small := size (beginAt run) _ ok
  rw [append] at small
  have previous := ordered (finish (beginAt run) left) (b :: right)
  have earlier := size (beginAt run) left (fun x hx => ok x (by simp [hx]))
  have smallLeft : left.length ≤ 32 := by rw [List.length_append] at few; omega
  simp only [beginAt] at small previous earlier ⊢
  omega
/-- info: 'Kotsubu.Spec.Jpeg.ShortNotes.width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms width

/-- info: 'Kotsubu.Spec.Jpeg.ShortNotes.later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms later

/-- info: 'Kotsubu.Spec.Jpeg.ShortNotes.occupied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms occupied

/-- info: 'Kotsubu.Spec.Jpeg.ShortNotes.ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ordered

/-- info: 'Kotsubu.Spec.Jpeg.ShortNotes.size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms size

/-- info: 'Kotsubu.Spec.Jpeg.ShortNotes.append' does not depend on any axioms -/
#guard_msgs in #print axioms append

/-- info: 'Kotsubu.Spec.Jpeg.ShortNotes.room' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms room

end Kotsubu.Spec.Jpeg.ShortNotes
