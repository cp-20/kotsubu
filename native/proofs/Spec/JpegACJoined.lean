import Spec.JpegJoinRoom
import Spec.JpegACEndSlot
import Spec.JpegACRebuild

/-! # Initial and refinement replacements in one JPEG list

An ordinary word and a replacement for a level each have a
first word. Either kind of end may contribute no word. Test
this on the actual end operations and at every split of a list. -/

namespace Kotsubu.Spec.Jpeg.ACJoined
open ACRecord JoinRoom

inductive Slot where
  | plain (token : Nat)
  | level (head : Nat) (tail : List Nat)
  | initial (marked : Bool)
  | refinement (cell : ACRunUpdate.Cell) (raw : List Nat)

def write (ws : List Nat) (k : Nat) : Slot → List Nat
  | .plain t => [t]
  | .level t extra => t :: extra
  | .initial odd => ACEndSlot.write 1 odd k ws
  | .refinement cell raw => ACRebuild.rebuilt cell k ws raw

theorem initial {k ws marked} (zero : ACEndSlot.write 1 marked k ws = []) :
    (query k ws).1 = 0 := by
  by_cases pos : (query k ws).1 = 0
  · exact pos
  simp only [ACEndSlot.write, ACEndSlot.output] at zero
  split at zero <;> simp [ACEndSlot.portion, pos, Events.run, Fragments.put] at zero

theorem refinement {k ws cell raw} (zero : ACRebuild.rebuilt cell k ws raw = []) :
    (query k ws).1 = 0 ∧ raw = [] := by
  simp only [ACRebuild.rebuilt, ACCorrections.emitted] at zero
  split at zero
  · by_cases empty : (query k ws).1 = 0
    · rw [ACCorrections.join, ite_eq_left empty] at zero
      exact ⟨empty, zero⟩
    · simp [ACCorrections.join, empty] at zero
  · contradiction

theorem silent {k ws x} (zero : write ws k x = []) : (query k ws).1 = 0 := by
  cases x with
  | plain t => simp [write] at zero
  | level t extra => simp [write] at zero
  | initial marked => exact initial zero
  | refinement cell raw => exact (refinement zero).1

def expand (ws : List Nat) : Nat → List Slot → List (List Nat)
  | _, [] => []
  | k, x :: xs => write ws k x :: expand ws (k + 1) xs

theorem slots (ws : List Nat) (k : Nat) (xs : List Slot) :
    (expand ws k xs).length = xs.length := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih => rw [expand, List.length_cons, ih, List.length_cons]

theorem splitAt (ws : List Nat) (k : Nat) (left right : List Slot) :
    expand ws k (left ++ right) = expand ws k left ++ expand ws (k + left.length) right := by
  induction left generalizing k with
  | nil => simp [expand]
  | cons x xs ih =>
    rw [List.cons_append, expand, expand, List.cons_append, ih, List.length_cons]
    rw [show k + 1 + xs.length = k + (xs.length + 1) by omega]

theorem applies (ws : List Nat) (k : Nat) (xs : List Slot) :
    covered ws k (expand ws k xs) := by
  induction xs generalizing k with
  | nil => trivial
  | cons x xs ih =>
    rw [expand, covered]
    exact ⟨fun h => silent h, ih _⟩

theorem atSplit (ws : List Nat) (left right : List Slot) :
    (expand ws 0 left).flatten.length + right.length ≤
      (expand ws 0 (left ++ right)).flatten.length + ws.length := by
  rw [splitAt, Nat.zero_add]
  have tail : covered ws (expand ws 0 left).length (expand ws left.length right) := by
    rw [slots]
    exact applies _ _ _
  have bound := joined (expand ws 0 left) (expand ws left.length right) tail
  rw [slots ws left.length right] at bound
  exact bound
/-- info: 'Kotsubu.Spec.Jpeg.ACJoined.initial' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms initial

/-- info: 'Kotsubu.Spec.Jpeg.ACJoined.refinement' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms refinement

/-- info: 'Kotsubu.Spec.Jpeg.ACJoined.silent' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms silent

/-- info: 'Kotsubu.Spec.Jpeg.ACJoined.slots' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms slots

/-- info: 'Kotsubu.Spec.Jpeg.ACJoined.splitAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms splitAt

/-- info: 'Kotsubu.Spec.Jpeg.ACJoined.applies' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms applies

/-- info: 'Kotsubu.Spec.Jpeg.ACJoined.atSplit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms atSplit

end Kotsubu.Spec.Jpeg.ACJoined
