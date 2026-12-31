import Spec.JpegRefinementPairs

/-! # The observed level array and its token slots

Observe only the entries in the compacted array and their
count. Up to 32 squares need at most 2048 entries. The rank,
the count of physical slots, the final correction bits and
the pending run are all determined by the same input list. -/

namespace Kotsubu.Spec.Jpeg.RefinementPlaced
open RefinementMatch RefinementPairs RefinementList ACNotes

def stored (scan : Scan) (src : List Source) (xs : Nat → ACChange.Cell) (n : Nat) :=
  src.length ≤ 32 ∧ n = (levels scan src).length ∧ RefinementFold.placed xs (levels scan src)

def state (scan : Scan) (src : List Source) (run : Nat) :=
  walk (beginAt run) (notes scan src)

variable {scan : Scan} {src : List Source} {dst : List Square}
  {xs : Nat → ACChange.Cell} {n : Nat}

theorem bound (ac : ACBytes.later scan) (seen : stored scan src xs n) : n ≤ 2048 := by
  have size := capacity ac src
  obtain ⟨few, same, _⟩ := seen
  omega

theorem slotCount (ac : ACBytes.later scan) (seen : stored scan src xs n)
    (same : Pairs scan src dst) (bs : List Bool) :
    ACRank.rank (ACWindow.flags xs) n = (RefinementList.slots bs dst).length := by
  have size := bound ac seen
  rw [seen.2.1] at size ⊢
  rw [(RefinementFold.values seen.2.2 size).1, RefinementPairs.count ac.1, RefinementList.index,
    described ac.1 same]

theorem suffix (ac : ACBytes.later scan) (seen : stored scan src xs n) (same : Pairs scan src dst) :
    ACTailWords.corrections xs n = remaining [] dst := by
  have size := bound ac seen
  rw [seen.2.1] at size ⊢
  rw [(RefinementFold.values seen.2.2 size).2, tail same]

theorem endAt (ac : ACBytes.later scan) (same : Pairs scan src dst) (run : Nat) :
    (state scan src run).pending = RefinementChunk.ends run dst := by
  rw [state, RefinementChunk.ends, described ac.1 same]

theorem cursor (ac : ACBytes.later scan) (seen : stored scan src xs n) (run : Nat) :
    (state scan src run).index = ACRank.rank (ACWindow.flags xs) n := by
  obtain ⟨dst, same⟩ := existsList ac src
  rw [state, position, slotCount ac seen same [], RefinementList.index, described ac.1 same]
  exact Nat.zero_add _

theorem records (ac : ACBytes.later scan) (same : Pairs scan src dst) (run : Nat) :
    ACRecord.notes (beginAt run) (notes scan src) = RefinementChunk.records run dst := by
  rw [RefinementChunk.records, described ac.1 same]

theorem room (ac : ACBytes.later scan) (seen : stored scan src xs n)
    (same : Pairs scan src dst) (run : Nat) {left right : List ACJoined.Slot}
    (split : left ++ right = RefinementList.slots [] dst) :
    ACReserve.check (ACRecord.notes (beginAt run) (notes scan src)) left right ≤ 2392 - 2 * 140 := by
  rw [records ac same]
  exact RefinementChunk.guard split (by rw [size same]; exact seen.1) ac.1.2.1 (active ac same) run
/-- info: 'Kotsubu.Spec.Jpeg.RefinementPlaced.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bound

/-- info: 'Kotsubu.Spec.Jpeg.RefinementPlaced.slotCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms slotCount

/-- info: 'Kotsubu.Spec.Jpeg.RefinementPlaced.suffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms suffix

/-- info: 'Kotsubu.Spec.Jpeg.RefinementPlaced.endAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms endAt

/-- info: 'Kotsubu.Spec.Jpeg.RefinementPlaced.cursor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cursor

/-- info: 'Kotsubu.Spec.Jpeg.RefinementPlaced.records' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms records

/-- info: 'Kotsubu.Spec.Jpeg.RefinementPlaced.room' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms room

end Kotsubu.Spec.Jpeg.RefinementPlaced
