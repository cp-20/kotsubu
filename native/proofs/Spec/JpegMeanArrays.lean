import Spec.JpegMeanWrites
import Spec.JpegMeanFile

/-! # All observers of a progressive DC scan

Start at the zero predictors. Reading each row leaves exactly
the state passed to the next row, and that state remains in
range. The recorded arrays at successive returns may differ
even when they came from the same storage. -/

namespace Kotsubu.Spec.Jpeg.MeanArrays
open SequentialPredict SequentialStrip MeanList

abbrev Rows := Nat → MeanWrites.Buffers

def color (r : Source) (per w h : Nat) (words : Rows) :=
  ∀ y, y < h → MeanWrites.color (last MeanFile.initial (MeanRows.color r per w y)) r per w y (words y)

def gray (r : Source) (w h : Nat) (words : Rows) :=
  ∀ y, y < h → MeanWrites.gray (last MeanFile.initial (SequentialFile.plain r w y)) r w y (words y)

variable {r : Source} {per w h : Nat} {words : Rows} {s : HeaderNames.Scan}

attribute [local irreducible] MeanRows.color SequentialFile.plain last stream
  MeanWrites.color MeanWrites.gray MeanChunk.all MeanGray.all

theorem groups (size : per = 1 ∨ per = 2) (seen : color r per w h words) :
    MeanRows.colored MeanFile.initial r per w h := by
  induction h with
  | zero => intro y no; omega
  | succ h ih =>
    have earlier := ih (fun y inside => seen y (by omega))
    intro y inside
    by_cases prev : y < h
    · exact earlier y prev
    · obtain rfl : y = h := by omega
      have old := MeanList.final SequentialPredict.zero (MeanRows.checkColor size earlier)
      exact (MeanWrites.groups size old (seen _ inside)).1

theorem squares (seen : gray r w h words) :
    MeanRows.plain MeanFile.initial r w h := by
  induction h with
  | zero => intro y no; omega
  | succ h ih =>
    have earlier := ih (fun y inside => seen y (by omega))
    intro y inside
    by_cases prev : y < h
    · exact earlier y prev
    · obtain rfl : y = h := by omega
      have old := MeanList.final SequentialPredict.zero (MeanRows.checkGray earlier)
      exact (MeanWrites.squares old (seen _ inside)).1

theorem sentColor (mode : s.mode = 0) (size : per = 1 ∨ per = 2) (seen : color r per w h words)
    (header : SquareBytes.Tables s (stream MeanFile.initial (MeanRows.color r per w h))) :
    MeanBytes.Sent s MeanFile.initial (MeanRows.color r per w h) :=
  ⟨mode, SequentialPredict.zero, MeanRows.checkColor size (groups size seen), header⟩

theorem sentGray (mode : s.mode = 0) (seen : gray r w h words)
    (header : SquareBytes.Tables s (stream MeanFile.initial (SequentialFile.plain r w h))) :
    MeanBytes.Sent s MeanFile.initial (SequentialFile.plain r w h) :=
  ⟨mode, SequentialPredict.zero, MeanRows.checkGray (squares seen), header⟩
/-- info: 'Kotsubu.Spec.Jpeg.MeanArrays.groups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms groups

/-- info: 'Kotsubu.Spec.Jpeg.MeanArrays.squares' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms squares

/-- info: 'Kotsubu.Spec.Jpeg.MeanArrays.sentColor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sentColor

/-- info: 'Kotsubu.Spec.Jpeg.MeanArrays.sentGray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sentGray

end Kotsubu.Spec.Jpeg.MeanArrays
