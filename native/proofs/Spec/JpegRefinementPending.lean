import Spec.JpegRefinementFull
import Spec.JpegRefinementSquares
import Spec.JpegRefinementRange

/-! # The pending blocks between two signed squares

A sign in the final position leaves nothing of its own square
pending. Otherwise the run starts with the actual suffix of
that square. In either case the subsequent quiet blocks start
at the beginning of their respective bands. -/

namespace Kotsubu.Spec.Jpeg.RefinementPending
open RefinementSquares RefinementSigns

attribute [local irreducible] ACSource.array ACMany.updated ACMany.valid ACTarget.layout RefinementTail.remaining

def first (s : HeaderNames.Scan) (scan : Scan) (q : Levels) :=
  RefinementTail.remaining s scan q 1

def run (s : HeaderNames.Scan) (scan : Scan) (q : Levels) (qs : List Levels) :=
  if (note scan q).full then blocks scan qs else first s scan q :: blocks scan qs

def output (scan : Scan) (q : Levels) (qs : List Levels) :=
  if (note scan q).full then result scan qs else ACSource.array scan q scan.low :: result scan qs

def string (scan : Scan) (q : Levels) (qs : List Levels) :=
  let later := qs.flatMap (RefinementDigits.square scan)
  if (note scan q).full then later else Refine.bits (ACTarget.layout scan q 1).tail ++ later

variable {scan : Scan} {q : Levels} {qs : List Levels}

theorem length (s : HeaderNames.Scan) (scan : Scan) (q : Levels) (qs : List Levels) :
    (run s scan q qs).length = RefinementOwner.length (note scan q).full qs.length := by
  unfold run RefinementOwner.length
  split <;> simp [count]

theorem start (s : HeaderNames.Scan) (order : ACTarget.band scan)
    {a : ACMany.Block} {rest : List ACMany.Block} (same : run s scan q qs = a :: rest) :
    a.first ≤ scan.last := by
  unfold run at same
  split at same
  · cases qs with
    | nil => contradiction
    | cons x xs =>
      have h : RefinementSource.block scan x = a := (List.cons.inj same).1
      rw [← h]
      exact order.1
  · rename_i tail
    have h := (List.cons.inj same).1
    rw [← h]
    exact (RefinementFull.pending s order q (n := 1) (by decide)).mpr (Bool.eq_false_iff.mpr tail)

theorem valid (s : HeaderNames.Scan) (order : ACTarget.band scan) (no : quiet scan qs) (q : Levels) :
    ∀ a ∈ run s scan q qs, ACMany.valid scan a := by
  intro a member
  unfold run at member
  split at member
  · exact RefinementSquares.valid order no _ member
  · rcases List.mem_cons.mp member with rfl | later
    · exact RefinementTail.ready s q order (n := 1) (by decide)
    · exact RefinementSquares.valid order no _ later

theorem corrections (s : HeaderNames.Scan) (order : ACTarget.band scan) (q : Levels) (qs : List Levels) :
    ACMany.corrections (run s scan q qs) = string scan q qs := by
  unfold run string
  split
  · exact RefinementSquares.corrections order qs
  · unfold first RefinementTail.remaining
    exact congrArg (Refine.bits (ACTarget.layout scan q 1).tail ++ ·)
      (RefinementSquares.corrections order qs)

theorem updated (s : HeaderNames.Scan) (order : ACTarget.band scan) (no : quiet scan qs) (q : Levels) :
    (run s scan q qs).map (ACMany.updated scan) = output scan q qs := by
  unfold run output
  split
  · exact RefinementSquares.updated order no
  · rw [List.map_cons, first, RefinementTail.restored s q order (by decide),
      RefinementSquares.updated order no]
/-- info: 'Kotsubu.Spec.Jpeg.RefinementPending.length' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms length

/-- info: 'Kotsubu.Spec.Jpeg.RefinementPending.start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms start

/-- info: 'Kotsubu.Spec.Jpeg.RefinementPending.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms valid

/-- info: 'Kotsubu.Spec.Jpeg.RefinementPending.corrections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms corrections

/-- info: 'Kotsubu.Spec.Jpeg.RefinementPending.updated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms updated

end Kotsubu.Spec.Jpeg.RefinementPending
