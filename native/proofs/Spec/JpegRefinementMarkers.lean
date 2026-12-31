import Spec.JpegRefinementWatch

/-! # Observed end markers imply all internal correction checks

A signed square starts with its extra end marker. Its true
index in the compacted list is the number of levels stored
for the prefix of source squares. Observe just the wrap flag
and packed short result at such indices, and the mask values
for the entire list. -/

namespace Kotsubu.Spec.Jpeg.RefinementMarkers
open RefinementMatch (Source)
open RefinementPairs RefinementPiece RefinementInside

def watched (scan : Scan) (src : List Source) (xs : Nat → ACChange.Cell) (n : Nat) :=
  ∀ left a right, src = left ++ a :: right → 0 < (RefinementSigns.note scan a.q).signs →
    RefinementWatch.held xs n (levels scan left).length a.cell

variable {scan : Scan} {a : Source} {src left right : List Source}
  {xs : Nat → ACChange.Cell} {n : Nat} {bs : List Bool}

theorem index (has : 0 < (RefinementSigns.note scan a.q).signs) :
    (levels scan left).length < (levels scan (left ++ a :: right)).length := by
  simp [levels, RefinementSuffix.entries, Nat.ne_of_gt has]

section
attribute [local irreducible] RefinementFold.pending ACCorrections.consistent
  RefinementWatch.held RefinementSuffix.entries

theorem here (ac : ACBytes.later scan)
    (seen : RefinementPlaced.stored scan (left ++ a :: right) xs n)
    (slot : watched scan (left ++ a :: right) xs n) :
    accepted scan (RefinementFold.pending (levels scan left) []) a := by
  intro has
  have within := index (left := left) (right := right) has
  rw [← seen.2.1] at within
  have put : RefinementFold.placed xs (levels scan left ++ levels scan (a :: right)) := by
    simpa only [levels, List.flatMap_append] using seen.2.2
  exact RefinementWatch.values put (RefinementPlaced.bound ac seen) within
    (slot left a right rfl has)

end

theorem gather (all : ∀ before a after, src = before ++ a :: after →
    accepted scan (RefinementFold.pending (levels scan before) bs) a) :
    checked scan bs src := by
  induction src generalizing bs with
  | nil => trivial
  | cons x src ih =>
    refine ⟨all [] x src rfl, ih ?_⟩
    intro before a after eq
    have got := all (x :: before) a after (by rw [eq]; rfl)
    simpa only [levels, List.flatMap_cons, RefinementFold.pending, List.foldl_append, carry] using got

theorem correct (ac : ACBytes.later scan) (seen : RefinementPlaced.stored scan src xs n)
    (slots : watched scan src xs n) : checked scan [] src := by
  apply gather
  intro before x after eq
  subst src
  exact here ac seen slots
/-- info: 'Kotsubu.Spec.Jpeg.RefinementMarkers.index' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms index

/-- info: 'Kotsubu.Spec.Jpeg.RefinementMarkers.here' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms here

/-- info: 'Kotsubu.Spec.Jpeg.RefinementMarkers.gather' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gather

/-- info: 'Kotsubu.Spec.Jpeg.RefinementMarkers.correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms correct

end Kotsubu.Spec.Jpeg.RefinementMarkers
