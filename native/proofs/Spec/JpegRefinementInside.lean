import Spec.JpegRefinementPiece

/-! # Internal JPEG refinement words from the input squares

Only a new sign can give the next slot an end field. Require
a correct packed end there when the odd flag is clear. The
input levels alone update the correction string. The notes
advance the position and the outstanding block count. -/

namespace Kotsubu.Spec.Jpeg.RefinementInside
open RefinementMatch (Source)
open RefinementPiece RefinementSigns ACNotes

def carry (scan : Scan) (bs : List Bool) (a : Source) :=
  RefinementFold.pending (RefinementSuffix.entries scan a.q) bs

def checked (scan : Scan) : List Bool → List Source → Prop
  | _, [] => True
  | bs, a :: src => accepted scan bs a ∧ checked scan (carry scan bs a) src

def inputs (scan : Scan) : State → List Bool → List Source → List HeaderNames.Input
  | _, _, [] => []
  | s, bs, a :: src =>
    words scan s bs a ++ inputs scan (step s (note scan a.q)) (carry scan bs a) src

variable {scan : Scan} {s : State} {bs : List Bool} {src : List Source}

theorem next (s : State) (b : Block) : (step s b).pending ≤ s.pending + 1 := by
  unfold step
  split
  · exact Nat.le_refl _
  · cases b.full <;> simp

theorem fits (header : HeaderNames.Scan) (ac : ACBytes.later scan)
    (valid : ok s) (room : s.pending + src.length ≤ 32767)
    (seen : checked scan bs src) : Events.fits 2 (inputs scan s bs src) := by
  induction src generalizing s bs with
  | nil => simp [inputs, Events.fits]
  | cons a src ih =>
    rw [List.length_cons] at room
    have limit := next s (note scan a.q)
    rw [inputs]
    exact Events.append (fit header ac valid (by omega) seen.1)
      (ih (ACNotes.valid _ _) (by omega) seen.2)

theorem split (scan : Scan) (s : State) (bs : List Bool) (left right : List Source) :
    inputs scan s bs (left ++ right) =
      inputs scan s bs left ++
        inputs scan (walk s (RefinementPairs.notes scan left))
          (RefinementFold.pending (RefinementPairs.levels scan left) bs) right := by
  induction left generalizing s bs with
  | nil => rfl
  | cons a left ih =>
    rw [List.cons_append, inputs, inputs, ih, List.append_assoc]
    simp [RefinementPairs.notes, RefinementPairs.levels, walk, carry, RefinementFold.pending]

theorem test (scan : Scan) (bs : List Bool) (left right : List Source) :
    checked scan bs (left ++ right) ↔ checked scan bs left ∧
      checked scan (RefinementFold.pending (RefinementPairs.levels scan left) bs) right := by
  induction left generalizing bs with
  | nil => simp [checked, RefinementPairs.levels, RefinementFold.pending]
  | cons a left ih =>
    rw [List.cons_append, checked, checked, ih]
    simp [RefinementPairs.levels, carry, RefinementFold.pending, and_assoc]

theorem silent (scan : Scan) (s : State) (bs : List Bool) (a : Source) (src : List Source)
    (no : RefinementQuiet.quiet scan a.q) :
    inputs scan s bs (a :: src) =
      inputs scan (step s (note scan a.q)) (carry scan bs a) src := by
  rw [inputs, words, ite_eq_left (zero.mpr no), List.nil_append]
/-- info: 'Kotsubu.Spec.Jpeg.RefinementInside.next' depends on axioms: [propext] -/
#guard_msgs in #print axioms next

/-- info: 'Kotsubu.Spec.Jpeg.RefinementInside.fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fits

/-- info: 'Kotsubu.Spec.Jpeg.RefinementInside.split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms split

/-- info: 'Kotsubu.Spec.Jpeg.RefinementInside.test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms test

/-- info: 'Kotsubu.Spec.Jpeg.RefinementInside.silent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms silent

end Kotsubu.Spec.Jpeg.RefinementInside
