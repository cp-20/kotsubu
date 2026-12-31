import Spec.JpegRefinementSlots

/-! # Physical refinement slots and the remaining corrections

Each nonempty square uses one end slot and one slot per sign.
Corrections after its last sign wait for the next occupied square
or the final flush. Empty squares extend that same list. -/

namespace Kotsubu.Spec.Jpeg.RefinementList
open ACJoined ACNotes RefinementSlots

structure Square where
  signs : List Sign
  tail : Refine.Path
  cell : ACRunUpdate.Cell

def describe (x : Square) : Block := ⟨x.signs.length, x.tail.isEmpty⟩

def live (scan : Scan) (x : Square) :=
  ∃ source k pending e, 0 < k ∧ ACLayout.Fits scan source k pending ⟨x.signs.flatMap ops, e, x.tail⟩

def carry (bs : List Bool) (x : Square) :=
  if x.signs.length = 0 then bs ++ Refine.bits x.tail else Refine.bits x.tail

def one (bs : List Bool) (x : Square) : List Slot :=
  if x.signs.length = 0 then []
  else .refinement x.cell (ACCorrections.raw bs) :: x.signs.map slot

def slots : List Bool → List Square → List Slot
  | _, [] => []
  | bs, x :: xs => one bs x ++ slots (carry bs x) xs

def remaining : List Bool → List Square → List Bool
  | bs, [] => bs
  | bs, x :: xs => remaining (carry bs x) xs

theorem enough {scan : Scan} {x : Square} (ok : live scan x) (bound : scan.last < 64) :
    size (x.signs.flatMap ops) + (Refine.bits x.tail).length ≤ 63 := by
  obtain ⟨xs, k, pending, e, ac, fit⟩ := ok
  have n := area fit
  have count := Refine.count x.tail
  dsimp only at n
  omega

theorem number {scan : Scan} {x : Square} (ok : live scan x) (bound : scan.last < 64) :
    (describe x).signs ≤ 63 := by
  have n := enough ok bound
  have m := RefinementSlots.count x.signs
  change x.signs.length ≤ 63
  omega

theorem issuedSlots (bs : List Bool) (x : Square) :
    (one bs x).length = issued (describe x) := by
  by_cases empty : x.signs.length = 0 <;> simp [one, describe, issued, empty, Nat.add_comm]

theorem index (bs : List Bool) (xs : List Square) :
    (slots bs xs).length = ACNotes.count (xs.map describe) := by
  induction xs generalizing bs with
  | nil => rfl
  | cons x xs ih =>
    rw [slots, List.length_append, issuedSlots, ih, List.map_cons, ACNotes.count]

theorem endCost (v : ACRunUpdate.Cell) (atSlot : Nat) (ws : List Nat) (bs : List Bool) :
    (ACRebuild.rebuilt v atSlot ws (ACCorrections.raw bs)).length ≤ 1 + bs.length := by
  have small : (ACCorrections.raw bs).length ≤ bs.length := by
    rw [ACCorrections.raw, List.length_map]
    exact ACRoom.raw bs
  simp only [ACRebuild.rebuilt, ACCorrections.emitted, ACCorrections.join]
  split
  · split
    · omega
    · rw [List.length_cons]
      omega
  · simp

theorem cost {scan : Scan} {x : Square} (ok : live scan x) (bound : scan.last < 64)
    (bs : List Bool) (ws : List Nat) (atSlot : Nat) :
    (expand ws atSlot (one bs x)).flatten.length + (carry bs x).length ≤ bs.length + 64 := by
  have small := enough ok bound
  by_cases empty : x.signs.length = 0
  · simp only [one, carry, empty, ↓reduceIte, expand, List.flatten_nil, List.length_nil, List.length_append]
    omega
  · have sign := width (x.signs.flatMap ops)
    have last := endCost x.cell atSlot ws bs
    rw [one, ite_eq_right empty, carry, ite_eq_right empty, expand, List.flatten_cons, ACJoined.write, RefinementSlots.all,
      List.length_append, List.length_map]
    omega

theorem total {scan : Scan} {xs : List Square}
    (ok : ∀ x ∈ xs, live scan x) (bound : scan.last < 64)
    (bs : List Bool) (ws : List Nat) (atSlot : Nat) :
    (expand ws atSlot (slots bs xs)).flatten.length + (remaining bs xs).length ≤
      bs.length + 64 * xs.length := by
  induction xs generalizing bs atSlot with
  | nil => simp [slots, expand, remaining]
  | cons x xs ih =>
    have first := cost (ok x (by simp)) bound bs ws atSlot
    have later := ih (fun b hb => ok b (by simp [hb])) (carry bs x) (atSlot + (one bs x).length)
    rw [slots, splitAt, List.flatten_append, List.length_append, remaining, List.length_cons]
    omega
/-- info: 'Kotsubu.Spec.Jpeg.RefinementList.enough' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms enough

/-- info: 'Kotsubu.Spec.Jpeg.RefinementList.number' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms number

/-- info: 'Kotsubu.Spec.Jpeg.RefinementList.issuedSlots' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms issuedSlots

/-- info: 'Kotsubu.Spec.Jpeg.RefinementList.index' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms index

/-- info: 'Kotsubu.Spec.Jpeg.RefinementList.endCost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms endCost

/-- info: 'Kotsubu.Spec.Jpeg.RefinementList.cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cost

/-- info: 'Kotsubu.Spec.Jpeg.RefinementList.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms total

end Kotsubu.Spec.Jpeg.RefinementList
