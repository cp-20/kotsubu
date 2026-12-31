import Spec.JpegRefinementSquares
import Spec.JpegRefinementLeadRead

/-! # Reading a run of source blocks before the first sign

Compute the leading notes from the actual levels of this
batch. A nonempty run can begin with quiet blocks inherited
from the preceding batch. Its correction string is checked
against their digits followed by the current prefix's digits.
Reading the resulting bytes restores both lists in order. -/

namespace Kotsubu.Spec.Jpeg.RefinementPrefix
open RefinementSquares RefinementSource RefinementSigns

def start (scan : Scan) (old left : List Levels) (next : Levels) (right : List Levels) :
    RefinementLead.Start :=
  ⟨old.length, left.map (note scan), note scan next, right.map (note scan)⟩

def seen (scan : Scan) (old left : List Levels) (next : Levels) (right : List Levels)
    (v : ACRunUpdate.Cell) (b : RefinementInterval.Bits) :=
  let d := start scan old left next right
  RefinementLead.valid d ∧ quiet scan old ∧
    RefinementLead.checked d v b ((old ++ left).flatMap (RefinementDigits.square scan))

variable {scan : Scan} {old left right : List Levels} {next : Levels}
  {v : ACRunUpdate.Cell} {b : RefinementInterval.Bits} {s : HeaderNames.Scan}
  {before after : List HeaderNames.Input}

theorem pending (h : seen scan old left next right v b) : quiet scan (old ++ left) := by
  obtain ⟨valid, prev, _⟩ := h
  have first : quiet scan left := valid.2.2.2.1
  rw [quiet, List.map_append]
  intro x member
  exact (List.mem_append.mp member).elim (prev x) (first x)

theorem observed (order : ACTarget.band scan) (h : seen scan old left next right v b) :
    RefinementLeadRead.observed (start scan old left next right) v b (blocks scan (old ++ left)) := by
  refine ⟨h.1, ?_, ?_⟩
  · rw [count, List.length_append, RefinementLead.span, start, List.length_map]
  · rw [corrections order]
    exact h.2.2

attribute [local irreducible] ACManyBytes.received RefinementLeadRead.inputs ACFinish.file result

theorem read (mode : s.mode = 2) (ac : ACBytes.later scan)
    (h : seen scan old left next right v b) (nonempty : old ++ left ≠ [])
    (header : SquareBytes.Tables s (before ++ RefinementLeadRead.inputs s.mode
      (start scan old left next right) v (blocks scan (old ++ left)) ++ after))
    (early : Events.fits s.mode before) (late : Events.fits s.mode after)
    (w : Writer.Buffer) (clean : w.held.Clean ∧ w.held.size < 8)
    (tail : List UInt8) (back : List Bool) :
    let d := start scan old left next right
    let raw := RefinementLead.output d v b
    let bs := blocks scan (old ++ left)
    let ws := RefinementLeadRead.inputs s.mode d v bs
    let data := ACFinish.file s before after raw w tail back
    let bit := (w.bits .jpeg).length + (s.stream before).length
    (∀ j z, raw[j]? = some z → PhysicalWords.atWord s (before ++ ws ++ after) (before.length + j) z) ∧
    ACManyBytes.received s scan data bs bit =
      .ok (result scan (old ++ left), bit + (s.stream ws).length, 0) := by
  have checked := observed ac.1 h
  have all := valid ac.1 (pending h)
  dsimp only
  rw [← updated ac.1 (pending h)]
  cases target : old ++ left with
  | nil => exact (nonempty target).elim
  | cons q qs =>
    rw [target] at checked all header
    exact RefinementLeadRead.read mode ac checked ac.1.1 all header early late w clean tail back
/-- info: 'Kotsubu.Spec.Jpeg.RefinementPrefix.pending' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms pending

/-- info: 'Kotsubu.Spec.Jpeg.RefinementPrefix.observed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms observed

/-- info: 'Kotsubu.Spec.Jpeg.RefinementPrefix.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms read

end Kotsubu.Spec.Jpeg.RefinementPrefix
