import Spec.JpegRefinementLast

/-! # The last signed square of a refinement chunk

Once a sign is present the incoming run has been consumed.
The final span starts at the remaining suffix of the last
signed square, if present, and includes all following quiet
squares. Its length and correction digits are independent
of both the preceding squares and the incoming run. -/

namespace Kotsubu.Spec.Jpeg.RefinementRemainder
open RefinementMatch (Source)
open RefinementFlush RefinementPairs RefinementLast RefinementSigns

variable {scan : Scan} {a : Source} {src : List Source}

def signed (scan : Scan) (a : Source) := ¬ RefinementQuiet.quiet scan a.q

theorem sign (has : signed scan a) : 0 < (note scan a.q).signs :=
  Nat.pos_of_ne_zero fun h => has (zero.mp h)

theorem count (s : HeaderNames.Scan) (has : signed scan a) (no : quiet scan src)
    (left : List Source) (before : Nat) :
    run scan (left ++ a :: src) before =
      (RefinementPending.run s scan a.q (targets src)).length := by
  rw [run, RefinementPlaced.state, RefinementPending.length]
  have rest := (RefinementOwner.span (RefinementPlaced.state scan left before) (sign has)
    (notesQuiet no)).2.1
  rw [notes, List.map_append, List.map_cons, ACNotes.after]
  simpa only [RefinementPlaced.state, notes, targets, List.length_map] using rest

theorem beginning (order : ACTarget.band scan) (q : Nat → Int) (qs : List (Nat → Int)) :
    RefinementPending.string scan q qs =
      Refine.bits (ACTarget.layout scan q 1).tail ++ qs.flatMap (RefinementDigits.square scan) := by
  unfold RefinementPending.string
  split
  · rename_i full
    rw [(RefinementFull.empty order q 1).mpr full]
    rfl
  · rfl

theorem pending (order : ACTarget.band scan) (has : signed scan a) (no : quiet scan src)
    (left : List Source) :
    bits scan (left ++ a :: src) = RefinementPending.string scan a.q (targets src) := by
  have concat : levels scan (left ++ a :: src) =
      levels scan left ++ (RefinementSuffix.entries scan a.q ++ levels scan src) := by
    simp [levels]
  rw [bits, concat, beginning order]
  have append (l r : List ACChange.Cell) (bs : List Bool) :
      RefinementFold.pending (l ++ r) bs = RefinementFold.pending r (RefinementFold.pending l bs) := by
    simp [RefinementFold.pending]
  rw [append, append, RefinementSuffix.carry, ite_eq_right (Nat.ne_of_gt (sign has)), List.nil_append]
  exact suffix order no _

theorem corrections (s : HeaderNames.Scan) (order : ACTarget.band scan)
    (has : signed scan a) (no : quiet scan src) (left : List Source) :
    bits scan (left ++ a :: src) =
      ACMany.corrections (RefinementPending.run s scan a.q (targets src)) := by
  rw [pending order has no, RefinementPending.corrections s order]
/-- info: 'Kotsubu.Spec.Jpeg.RefinementRemainder.sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sign

/-- info: 'Kotsubu.Spec.Jpeg.RefinementRemainder.count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms count

/-- info: 'Kotsubu.Spec.Jpeg.RefinementRemainder.beginning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms beginning

/-- info: 'Kotsubu.Spec.Jpeg.RefinementRemainder.pending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pending

/-- info: 'Kotsubu.Spec.Jpeg.RefinementRemainder.corrections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms corrections

end Kotsubu.Spec.Jpeg.RefinementRemainder
