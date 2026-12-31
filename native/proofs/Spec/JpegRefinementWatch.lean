import Spec.JpegRefinementFile

/-! # An end slot at its actual level index

Immediately before an end slot, all cells following the
previous owner are correction bits. The preceding owner may
be absent. The gap can cross several words or wrap the
eight-bit distance. The long-gap flag is checked against the
number of mask words for the complete compacted list. -/

namespace Kotsubu.Spec.Jpeg.RefinementWatch
open RefinementFold ACWindow

def words (n : Nat) := (n + 15) / 16

def held (xs : Nat → ACChange.Cell) (n stop : Nat) (v : ACRunUpdate.Cell) :=
  let first := ACTail.first (flags xs) stop
  ACReadEnd.held xs first (stop - first) (words n) v

variable {xs : Nat → ACChange.Cell} {n stop : Nat} {v : ACRunUpdate.Cell}
  {left right : List ACChange.Cell}

theorem room (within : stop < n) : stop < 16 * words n := by
  unfold words
  omega

theorem earlier (seen : placed xs (left ++ right)) : placed xs left := by
  intro i c here
  have inside := (List.getElem?_eq_some_iff.mp here).1
  exact seen i c (by rw [List.getElem?_append_left inside, here])

attribute [local irreducible] ACWrap.odd ACSlot.packed ACTail.first ACWindow.raw
  RefinementFold.pending ACRank.rank ACCorrections.consistent

theorem short (small : n ≤ 2048) (within : stop < n) (slot : held xs n stop v) :
    ACCorrections.consistent v (ACTailWords.corrections xs stop) := by
  let first := ACTail.first (flags xs) stop
  have endAt : first + (stop - first) = stop :=
    Nat.add_sub_of_le (ACTail.last (own := flags xs) (by omega : stop ≤ 2048)).1
  have same : ACRank.rank (flags xs) first = ACRank.rank (flags xs) (first + (stop - first)) := by
    rw [endAt]
    exact (ACTail.last (by omega : stop ≤ 2048)).2.1
  have fits : first + (stop - first) < 16 * words n := by rw [endAt]; exact room within
  rw [ACTailWords.corrections, ACWindow.exactBits same]
  exact ACCorrections.short v same fits (fun clean => (slot clean).1) (fun clean => (slot clean).2)

theorem values (seen : placed xs (left ++ right)) (small : n ≤ 2048) (within : left.length < n)
    (slot : held xs n left.length v) : ACCorrections.consistent v (pending left []) := by
  rw [← (RefinementFold.values (earlier seen) (by omega)).2]
  exact short small within slot
/-- info: 'Kotsubu.Spec.Jpeg.RefinementWatch.room' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms room

/-- info: 'Kotsubu.Spec.Jpeg.RefinementWatch.earlier' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms earlier

/-- info: 'Kotsubu.Spec.Jpeg.RefinementWatch.short' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms short

/-- info: 'Kotsubu.Spec.Jpeg.RefinementWatch.values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms values

end Kotsubu.Spec.Jpeg.RefinementWatch
