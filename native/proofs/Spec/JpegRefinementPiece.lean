import Spec.JpegRefinementEndField

/-! # Expanding one square at its true refinement index

A square with no sign has no slots. Otherwise its first slot
terminates the incoming run. Its other slots carry the skips,
new signs and corrections of the source layout. A record for
another square cannot change any of these sign words. -/

namespace Kotsubu.Spec.Jpeg.RefinementPiece
open RefinementMatch RefinementSigns RefinementEndField ACNotes

def accepted (scan : Scan) (bs : List Bool) (a : Source) :=
  0 < (note scan a.q).signs → ACCorrections.consistent a.cell bs

def words (scan : Scan) (s : State) (bs : List Bool) (a : Source) :=
  if (note scan a.q).signs = 0 then []
  else field s a.cell bs ++ RefineProgram.inputs (ACTarget.layout scan a.q 1).ops

variable {scan : Scan} {a : Source} {x : RefinementList.Square} {bs : List Bool}
  {run : Nat} {left right : List Block} {s : State}

theorem signWords (same : matchesSquare scan a x) (ws : List Nat) (k : Nat) :
    (ACJoined.expand ws k (x.signs.map RefinementSlots.slot)).flatten =
      (RefineProgram.inputs (ACTarget.layout scan a.q 1).ops).map (TokenBuffer.value 2) := by
  rw [RefinementSlots.all, same.2.1]

theorem width (order : ACTarget.band scan) (same : matchesSquare scan a x) (bs : List Bool)
    (s : State) :
    s.index + (RefinementList.one bs x).length = (step s (note scan a.q)).index := by
  rw [RefinementList.issuedSlots, block order same, index]

theorem fit (header : HeaderNames.Scan) (ac : ACBytes.later scan) (valid : ACNotes.ok s)
    (bound : s.pending ≤ 32767) (ok : accepted scan bs a) :
    Events.fits 2 (words scan s bs a) := by
  unfold words
  split
  · simp [Events.fits]
  · rename_i pos
    exact Events.append (encoded valid bound (ok (Nat.pos_of_ne_zero pos)))
      (RefineProgram.encoded (ACTarget.valid header a.q 0 ac.1 (blocks := 1) (by decide)).1.2.2.1)

attribute [local irreducible] ACJoined.write RefineProgram.inputs field ACTarget.layout

theorem expand (start : run ≤ 32735) (same : matchesSquare scan a x)
    (few : (left ++ note scan a.q :: right).length ≤ 32)
    (small : ∀ b ∈ left ++ note scan a.q :: right, b.signs ≤ 63)
    (ok : accepted scan bs a) :
    let t := walk (beginAt run) left
    let ws := records run (left ++ note scan a.q :: right)
    (ACJoined.expand ws t.index (RefinementList.one bs x)).flatten =
      (words scan t bs a).map (TokenBuffer.value 2) := by
  dsimp only
  rw [RefinementList.one, same.2.2.1, words]
  split
  · rfl
  · rename_i sign
    have has := Nat.pos_of_ne_zero sign
    rw [ACJoined.expand, List.flatten_cons, same.1, value start has few small (ok has),
      signWords same, List.map_append]
/-- info: 'Kotsubu.Spec.Jpeg.RefinementPiece.signWords' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms signWords

/-- info: 'Kotsubu.Spec.Jpeg.RefinementPiece.width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms width

/-- info: 'Kotsubu.Spec.Jpeg.RefinementPiece.fit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fit

/-- info: 'Kotsubu.Spec.Jpeg.RefinementPiece.expand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms expand

end Kotsubu.Spec.Jpeg.RefinementPiece
