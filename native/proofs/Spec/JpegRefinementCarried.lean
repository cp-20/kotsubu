import Spec.JpegRefinementFinal

/-! # Extending a carried run with an entirely quiet batch

An unfinished run can cross a batch boundary only when it
has no outstanding digits. Appending a quiet batch preserves
its earlier squares in order, extends its count, and adds
exactly the digits that belong to the new source squares. -/

namespace Kotsubu.Spec.Jpeg.RefinementCarried
open RefinementMatch (Source)
open RefinementFinal RefinementLast RefinementDrain RefinementFlush

def carried (scan : Scan) (old : List ACMany.Block) :=
  ready scan old ∧ ACMany.corrections old = []

def more (scan : Scan) (old : List ACMany.Block) (src : List Source) :=
  old ++ RefinementSquares.blocks scan (targets src)

variable {scan : Scan} {old : List ACMany.Block} {src : List Source}
  {s : HeaderNames.Scan} {o : Output} {left right : List HeaderNames.Input}

theorem initial (scan : Scan) : carried scan [] := by
  refine ⟨⟨?_, ?_⟩, rfl⟩ <;> simp

theorem valid (order : ACTarget.band scan) (held : carried scan old) (no : quiet scan src) :
    ready scan (more scan old src) := by
  constructor
  · intro b bs eq
    cases old with
    | nil =>
      cases src with
      | nil => contradiction
      | cons a src =>
        have same : RefinementSource.block scan a.q = b := (List.cons.inj eq).1
        rw [← same]
        exact order.1
    | cons x xs =>
      have same : x = b := (List.cons.inj eq).1
      rw [← same]
      exact held.1.1 x xs rfl
  · intro b member
    exact (List.mem_append.mp member).elim (held.1.2 b)
      (RefinementSquares.valid order (list no) b)

theorem appended (order : ACTarget.band scan) (held : carried scan old) (no : quiet scan src) :
    identifies scan src old.length (more scan old src) := by
  obtain ⟨n, same⟩ := incoming order no old.length
  refine ⟨?_, ?_⟩
  · rw [n, more, List.length_append, RefinementSquares.count, targets, List.length_map]
  · have add : ACMany.corrections (more scan old src) = ACMany.corrections old ++
        ACMany.corrections (RefinementSquares.blocks scan (targets src)) := by
      simp [more, ACMany.corrections]
    rw [same, add, held.2, List.nil_append, RefinementSquares.corrections order]
    rfl

attribute [local irreducible] returns ACMany.updated RefinementSquares.result

theorem read (mode : s.mode = 2) (ac : ACBytes.later scan) (held : carried scan old)
    (no : quiet scan src) (seen : observed scan src old.length o)
    (header : SquareBytes.Tables s (left ++ ACManyEnd.words s.mode (more scan old src) ++ right))
    (early : Events.fits s.mode left) (late : Events.fits s.mode right) :
    returns s scan src old.length o (more scan old src)
      (old.map (ACMany.updated scan) ++ RefinementSquares.result scan (targets src)) left right := by
  have got := RefinementFinal.read mode ac seen (appended ac.1 held no) (valid ac.1 held no)
    header early late
  have same : (more scan old src).map (ACMany.updated scan) =
      old.map (ACMany.updated scan) ++ RefinementSquares.result scan (targets src) := by
    rw [more, List.map_append, RefinementSquares.updated ac.1 (list no)]
  rwa [same] at got
/-- info: 'Kotsubu.Spec.Jpeg.RefinementCarried.initial' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms initial

/-- info: 'Kotsubu.Spec.Jpeg.RefinementCarried.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms valid

/-- info: 'Kotsubu.Spec.Jpeg.RefinementCarried.appended' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms appended

/-- info: 'Kotsubu.Spec.Jpeg.RefinementCarried.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms read

end Kotsubu.Spec.Jpeg.RefinementCarried
