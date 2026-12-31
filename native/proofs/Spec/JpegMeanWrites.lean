import Spec.JpegMeanBounds

/-! # From the physical buffers of the calls to the row

The token array can be reused between calls. Keep the version
at each return, with no requirement on spare space or on the
contents that the preceding call left there. -/

namespace Kotsubu.Spec.Jpeg.MeanWrites
open SequentialPredict SequentialStrip

abbrev Buffers := Nat → List Nat

def color (p : State) (r : Source) (per w y : Nat) (words : Buffers) :=
  MeanObserved.bounded r per w 0 y w ∧
  ∀ k, MeanPartition.start 512 k < w →
    let x := MeanPartition.start 512 k
    let q := last p (MeanChunk.row r per w 0 y x)
    MeanObserved.wrote q r per w x y (MeanPartition.count 512 w k) (words k)

def gray (p : State) (r : Source) (w y : Nat) (words : Buffers) :=
  MeanPlain.bounded r 0 y w ∧
  ∀ k, MeanPartition.start 1024 k < w →
    let x := MeanPartition.start 1024 k
    let q := last p (MeanGray.row r 0 y x)
    MeanPlain.wrote q r x y (MeanPartition.count 1024 w k) (words k)

variable {p : State} {r : Source} {per w y : Nat} {words : Buffers}

theorem groups (size : per = 1 ∨ per = 2) (old : within p) (seen : color p r per w y words) :
    MeanChunk.all p r per w 0 y w ∧
    ∀ k, MeanPartition.start 512 k < w →
      let x := MeanPartition.start 512 k
      let n := MeanPartition.count 512 w k
      n * (per * per + 2) ≤ (words k).length ∧
      (words k).take (n * (per * per + 2)) = (MeanChunk.row r per w x y n).flatMap Block.raw := by
  constructor
  · apply MeanCalls.whole size
    intro k active
    exact MeanObserved.all size (MeanBounds.color old seen.1 (Nat.le_of_lt active))
      (MeanBounds.groups seen.1 active) (seen.2 k active)
  · intro k active
    exact MeanBuffer.physical size (MeanBounds.color old seen.1 (Nat.le_of_lt active))
      (MeanBounds.groups seen.1 active) (seen.2 k active)

theorem squares (old : within p) (seen : gray p r w y words) :
    MeanGray.all p r 0 y w ∧
    ∀ k, MeanPartition.start 1024 k < w →
      let x := MeanPartition.start 1024 k
      let n := MeanPartition.count 1024 w k
      n ≤ (words k).length ∧ (words k).take n = (MeanGray.row r x y n).flatMap Block.raw := by
  constructor
  · apply MeanCalls.alone
    intro k active
    exact MeanPlain.all (MeanBounds.gray old seen.1 (Nat.le_of_lt active))
      (MeanBounds.squares seen.1 active) (seen.2 k active)
  · intro k active
    exact MeanPlain.physical (seen.2 k active)
/-- info: 'Kotsubu.Spec.Jpeg.MeanWrites.groups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms groups

/-- info: 'Kotsubu.Spec.Jpeg.MeanWrites.squares' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms squares

end Kotsubu.Spec.Jpeg.MeanWrites
