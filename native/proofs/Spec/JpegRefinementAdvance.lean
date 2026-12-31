import Spec.JpegRefinementRow

/-! # Advancing through the actual compacted level array

Consuming a square advances the level position by the
compacted length, and advances the token index by the
number of owned entries. The correction prefix at that
point is the one used for the next row of the slot list. -/

namespace Kotsubu.Spec.Jpeg.RefinementAdvance
open RefinementMatch RefinementPairs RefinementRow RefinementList

def stop (scan : Scan) (left : List Source) := (levels scan left).length

def prior (scan : Scan) (left : List Source) := RefinementFold.pending (levels scan left) []

variable {scan : Scan} {o : RefinementDrain.Output} {left right : List Source}
  {a : Source} {x : Square}

theorem initial (scan : Scan) (o : RefinementDrain.Output) :
    stop scan [] = 0 ∧ prior scan [] = [] ∧ index o (stop scan []) = 0 :=
  ⟨rfl, rfl, rfl⟩

theorem next (scan : Scan) (left : List Source) (a : Source) :
    levels scan (left ++ [a]) = levels scan left ++ RefinementSuffix.entries scan a.q := by
  simp [levels]

theorem step (scan : Scan) (left : List Source) (a : Source) :
    stop scan (left ++ [a]) = stop scan left + (RefinementSuffix.entries scan a.q).length := by
  rw [stop, next, List.length_append, stop]

theorem measured (ac : ACBytes.later scan)
    (seen : RefinementPlaced.stored scan (left ++ right) o.cells o.count) :
    index o (stop scan left) = RefinementFold.owned (levels scan left) := by
  have small := RefinementPlaced.bound ac seen
  have len : o.count = stop scan left + stop scan right := by
    simpa only [stop, levels, List.flatMap_append, List.length_append] using seen.2.1
  have put : RefinementFold.placed o.cells (levels scan left ++ levels scan right) := by
    simpa only [levels, List.flatMap_append] using seen.2.2
  have room : stop scan left ≤ 2048 := by omega
  exact (RefinementFold.values (RefinementWatch.earlier put) room).1

attribute [local irreducible] RefinementFold.pending RefinementSuffix.entries RefinementList.carry

theorem bits (same : matchesSquare scan a x) (left : List Source) :
    prior scan (left ++ [a]) = RefinementList.carry (prior scan left) x := by
  rw [prior, next, RefinementFold.pending, List.foldl_append]
  simpa only [prior, RefinementFold.pending] using RefinementMatch.bits same (prior scan left)

theorem count (ac : ACBytes.later scan) (same : matchesSquare scan a x)
    (seen : RefinementPlaced.stored scan (left ++ a :: right) o.cells o.count) (bs : List Bool) :
    index o (stop scan (left ++ [a])) = index o (stop scan left) + (one bs x).length := by
  have later : RefinementPlaced.stored scan ((left ++ [a]) ++ right) o.cells o.count := by
    simpa using seen
  rw [measured ac later, measured ac seen, next, ← RefinementMatch.slots ac.1 same]
  simp [RefinementFold.owned, List.filter_append]
/-- info: 'Kotsubu.Spec.Jpeg.RefinementAdvance.initial' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms initial

/-- info: 'Kotsubu.Spec.Jpeg.RefinementAdvance.next' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms next

/-- info: 'Kotsubu.Spec.Jpeg.RefinementAdvance.step' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms step

/-- info: 'Kotsubu.Spec.Jpeg.RefinementAdvance.measured' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms measured

/-- info: 'Kotsubu.Spec.Jpeg.RefinementAdvance.bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bits

/-- info: 'Kotsubu.Spec.Jpeg.RefinementAdvance.count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms count

end Kotsubu.Spec.Jpeg.RefinementAdvance
