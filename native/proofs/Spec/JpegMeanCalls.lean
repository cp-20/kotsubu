import Spec.JpegMeanPartition
import Spec.JpegMeanRows

/-! # Joining the successive calls of a DC row

The arrays given to the writer need only satisfy the relation
for each call separately. Pass the saved component values to
the next call and recover the relation for the complete row.
Both the nonzero start and the partial last call are included. -/

namespace Kotsubu.Spec.Jpeg.MeanCalls
open SequentialPredict SequentialOrder SequentialStrip MeanOrder MeanPartition

def color (p : State) (r : Source) (per w y : Nat) :=
  ∀ k, MeanPartition.start 512 k < w →
    let x := MeanPartition.start 512 k
    MeanChunk.all (last p (MeanChunk.row r per w 0 y x)) r per w x y (count 512 w k)

def gray (p : State) (r : Source) (w y : Nat) :=
  ∀ k, MeanPartition.start 1024 k < w →
    let x := MeanPartition.start 1024 k
    MeanGray.all (last p (MeanGray.row r 0 y x)) r x y (count 1024 w k)

variable {p : State} {r : Source} {per w x y j i c : Nat}

theorem before (p : State) (r : Source) (size : per = 1 ∨ per = 2)
    (w x y j : Nat) (part : c < 3) :
    let saved := last p (MeanChunk.row r per w 0 y x)
    MeanChunk.before saved r per w x y j c = MeanChunk.before p r per w 0 y (x + j) c := by
  cases j with
  | zero => exact MeanChunk.carried p r size w 0 y x part
  | succ j => simp [MeanChunk.before]

theorem previous (p : State) (r : Source) (size : per = 1 ∨ per = 2)
    (w x y j : Nat) (inside : i < per * per + 2) :
    let saved := last p (MeanChunk.row r per w 0 y x)
    prior (MeanChunk.before saved r per w x y j) r per w (x + j) y i =
      prior (MeanChunk.before p r per w 0 y (x + j)) r per w (x + j) y i := by
  have part : channel per i < 3 := by unfold channel; split <;> omega
  dsimp only [prior]
  rw [before p r size w x y j part]

theorem whole (size : per = 1 ∨ per = 2) (seen : color p r per w y) :
    MeanChunk.all p r per w 0 y w := by
  intro z inside i valid
  obtain ⟨⟨call, localIndex⟩, same⟩ := MeanPartition.color inside
  have item := seen (z / 512) call (z % 512) localIndex i valid
  dsimp only [field] at item ⊢
  rw [previous p r size w _ y _ valid, same] at item
  rw [Nat.zero_add]
  exact item

theorem priorGray (p : State) (r : Source) (x y j : Nat) :
    let saved := last p (MeanGray.row r 0 y x)
    MeanGray.prior saved r x y j = MeanGray.prior p r 0 y (x + j) := by
  cases j with
  | zero => exact MeanGray.brightness p r 0 y x
  | succ j => simp [MeanGray.prior]

theorem alone (seen : gray p r w y) : MeanGray.all p r 0 y w := by
  intro z inside
  obtain ⟨⟨call, localIndex⟩, same⟩ := MeanPartition.gray inside
  have item := seen (z / 1024) call (z % 1024) localIndex
  dsimp only at item ⊢
  rw [priorGray, same] at item
  rw [Nat.zero_add]
  exact item
/-- info: 'Kotsubu.Spec.Jpeg.MeanCalls.before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms before

/-- info: 'Kotsubu.Spec.Jpeg.MeanCalls.previous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms previous

/-- info: 'Kotsubu.Spec.Jpeg.MeanCalls.whole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms whole

/-- info: 'Kotsubu.Spec.Jpeg.MeanCalls.priorGray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms priorGray

/-- info: 'Kotsubu.Spec.Jpeg.MeanCalls.alone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms alone

end Kotsubu.Spec.Jpeg.MeanCalls
