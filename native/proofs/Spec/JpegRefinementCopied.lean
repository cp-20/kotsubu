import Spec.JpegRefinementMarkers

/-! # Reconstructing an internal end from the stored last-bit words

The mark that matters is the one left after all run records
have been visited. A direct word ignores the replacement area.
For a marked word, only the interval between the previous owner
and this slot must have been copied from the last-bit string. -/

namespace Kotsubu.Spec.Jpeg.RefinementCopied
open ACWindow ACChange ACJoined

def after (ws : List Nat) (i : Nat) (v : ACRunUpdate.Cell) :=
  ACUpdates.visit (ACRunUpdate.change 2) i v ws

def chunk (xs : Nat → Cell) (t : Nat → Nat) (stop : Nat) :=
  ACRebuild.physical t (ACTail.first (flags xs) stop) stop

def copied (xs : Nat → Cell) (string t : Nat → Nat) (stop : Nat)
    (ws : List Nat) (i : Nat) (v : ACRunUpdate.Cell) :=
  (after ws i v).odd = true → ACTailWords.saved xs string t stop

def emit (xs : Nat → Cell) (t : Nat → Nat) (stop : Nat) (ws : List Nat) (i : Nat)
    (v : ACRunUpdate.Cell) :=
  let updated := after ws i v
  if updated.odd then ACCorrections.join (ACRecord.query i ws).1 (chunk xs t stop)
  else [updated.token]

variable {xs : Nat → Cell} {string t : Nat → Nat} {stop i : Nat} {ws : List Nat}
  {v : ACRunUpdate.Cell} {left right : List Cell}

theorem direct (xs : Nat → Cell) (t : Nat → Nat) (stop : Nat) (no : (after ws i v).odd = false) :
    emit xs t stop ws i v = [(after ws i v).token] := by
  simp only [emit, no, Bool.false_eq_true, ↓reduceIte]

theorem marked (small : stop ≤ 2048) (got : copied xs string t stop ws i v)
    (yes : (after ws i v).odd = true) :
    chunk xs t stop = ACCorrections.raw (ACTailWords.corrections xs stop) :=
  ACTailWords.payload small (got yes)

attribute [local irreducible] ACUpdates.visit ACTail.first ACRebuild.physical
  ACCorrections.raw ACTailWords.corrections RefinementFold.pending

theorem written (small : stop ≤ 2048) (got : copied xs string t stop ws i v) :
    emit xs t stop ws i v =
      ACJoined.write ws i (.refinement v (ACCorrections.raw (ACTailWords.corrections xs stop))) := by
  rw [emit, ACJoined.write, ACRebuild.rebuilt]
  change (if (after ws i v).odd then _ else _) =
    ACCorrections.emitted (after ws i v) (ACRecord.query i ws).1 _
  unfold ACCorrections.emitted
  split
  · rename_i yes
    rw [marked small got yes]
  · rfl

theorem earlier (seen : RefinementFold.placed xs (left ++ right)) (small : left.length ≤ 2048)
    (got : copied xs string t left.length ws i v) :
    emit xs t left.length ws i v =
      ACJoined.write ws i (.refinement v (ACCorrections.raw (RefinementFold.pending left []))) := by
  rw [written small got, (RefinementFold.values (RefinementWatch.earlier seen) small).2]
/-- info: 'Kotsubu.Spec.Jpeg.RefinementCopied.direct' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms direct

/-- info: 'Kotsubu.Spec.Jpeg.RefinementCopied.marked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms marked

/-- info: 'Kotsubu.Spec.Jpeg.RefinementCopied.written' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms written

/-- info: 'Kotsubu.Spec.Jpeg.RefinementCopied.earlier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms earlier

end Kotsubu.Spec.Jpeg.RefinementCopied
