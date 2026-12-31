import Spec.JpegRefinementFirst

/-! # A first-sign prefix of any length

With no outstanding blocks the emitted prefix is empty. The
same reader then returns no arrays, keeps its bit offset and
has no run. In all other cases it returns the refined arrays
in the order of the carried blocks and the new quiet prefix. -/

namespace Kotsubu.Spec.Jpeg.RefinementBeginning
open RefinementFirst

def words (s : HeaderNames.Scan) (scan : Scan) (d : Source) (v : ACRunUpdate.Cell) :=
  RefinementLeadRead.inputs s.mode (record scan d) v (RefinementSquares.blocks scan (waiting d))

variable {s : HeaderNames.Scan} {scan : Scan} {d : Source} {v : ACRunUpdate.Cell}
  {b : RefinementInterval.Bits} {before after : List HeaderNames.Input}

theorem empty (s : HeaderNames.Scan) (scan : Scan) (v : ACRunUpdate.Cell)
    (first : waiting d = []) : words s scan d v = [] := by
  rw [words, RefinementLeadRead.inputs, RefinementFirst.count, first, RefinementSquares.blocks, List.map_nil]
  rfl

attribute [local irreducible] ACFinish.file ACMany.read ACManyBytes.received words
  RefinementLead.output RefinementSquares.result RefinementSquares.blocks

theorem read (mode : s.mode = 2) (ac : ACBytes.later scan) (seen : observed scan d v b)
    (header : SquareBytes.Tables s (before ++ words s scan d v ++ after))
    (early : Events.fits s.mode before) (late : Events.fits s.mode after)
    (w : Writer.Buffer) (clean : w.held.Clean ∧ w.held.size < 8)
    (tail : List UInt8) (back : List Bool) :
    let raw := RefinementLead.output (record scan d) v b
    let data := ACFinish.file s before after raw w tail back
    let bit := (w.bits .jpeg).length + (s.stream before).length
    let ws := words s scan d v
    (∀ j z, raw[j]? = some z → PhysicalWords.atWord s (before ++ ws ++ after) (before.length + j) z) ∧
    ACManyBytes.received s scan data (RefinementSquares.blocks scan (waiting d)) bit =
      .ok (RefinementSquares.result scan (waiting d), bit + (s.stream ws).length, 0) := by
  by_cases first : waiting d = []
  · dsimp only
    rw [empty s scan v first] at header ⊢
    rw [immediate ac seen first, first]
    have fits : Events.fits s.mode [] := by simp [Events.fits]
    obtain ⟨_, _, got, _⟩ := SquareBytes.bits header (Events.append (Events.append early fits) late)
      w clean tail back
    refine ⟨by simp, ?_⟩
    have none : ([] : List HeaderNames.Input).map (TokenBuffer.value s.mode) = [] := rfl
    rw [ACManyBytes.received, ACFinish.same none before after w tail back, got, Writer.read_bind,
      RefinementSquares.blocks, RefinementSquares.result, List.map_nil, List.map_nil, ACMany.read]
    rfl
  · dsimp only
    unfold words at header ⊢
    exact RefinementPrefix.read mode ac (checked ac seen) first header early late w clean tail back
/-- info: 'Kotsubu.Spec.Jpeg.RefinementBeginning.empty' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms empty

/-- info: 'Kotsubu.Spec.Jpeg.RefinementBeginning.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms read

end Kotsubu.Spec.Jpeg.RefinementBeginning
