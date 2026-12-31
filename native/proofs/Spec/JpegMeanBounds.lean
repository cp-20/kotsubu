import Spec.JpegMeanPlain
import Spec.JpegMeanCalls

/-! # Bounds at the start of every call in a DC row

The only bounds are on the incoming predictors and the real
means of this row. A prefix of those blocks preserves the
bounds for all components. Restrict the same row to the exact
interval of each call, including a short final interval. -/

namespace Kotsubu.Spec.Jpeg.MeanBounds
open SequentialBlock SequentialPredict SequentialStrip

variable {xs : List Block} {p : State} {r : Source} {per w x y k : Nat}

theorem advanceAll (old : within p) (room : ∀ b ∈ xs, range (b.q 0)) : within (last p xs) := by
  induction xs generalizing p with
  | nil => exact old
  | cons b xs ih =>
    have next : within (advance p b) := by
      intro c
      rw [advance]
      split
      · exact room b (by simp)
      · exact old c
    exact ih next (fun t inside => room t (List.mem_cons_of_mem _ inside))

theorem color (old : within p) (room : MeanObserved.bounded r per w 0 y w) (left : x ≤ w) :
    within (last p (MeanChunk.row r per w 0 y x)) := by
  apply advanceAll old
  intro b inside
  rw [MeanChunk.order] at inside
  obtain ⟨j, small, group⟩ := List.mem_flatMap.mp inside
  obtain ⟨i, valid, rfl⟩ := List.mem_map.mp group
  exact room j (Nat.lt_of_lt_of_le (List.mem_range.mp small) left) i (List.mem_range.mp valid)

theorem gray (old : within p) (room : MeanPlain.bounded r 0 y w) (left : x ≤ w) :
    within (last p (MeanGray.row r 0 y x)) := by
  apply advanceAll old
  intro b inside
  rw [MeanGray.order] at inside
  obtain ⟨i, small, rfl⟩ := List.mem_map.mp inside
  exact room i (Nat.lt_of_lt_of_le (List.mem_range.mp small) left)

theorem groups (room : MeanObserved.bounded r per w 0 y w) (active : MeanPartition.start 512 k < w) :
    MeanObserved.bounded r per w (MeanPartition.start 512 k) y (MeanPartition.count 512 w k) := by
  intro j inside i valid
  have column := (MeanPartition.index (by decide : 0 < 512) ⟨active, inside⟩).1
  have h := room _ column i valid
  rw [Nat.zero_add] at h
  exact h

theorem squares (room : MeanPlain.bounded r 0 y w) (active : MeanPartition.start 1024 k < w) :
    MeanPlain.bounded r (MeanPartition.start 1024 k) y (MeanPartition.count 1024 w k) := by
  intro j inside
  have column := (MeanPartition.index (by decide : 0 < 1024) ⟨active, inside⟩).1
  have h := room _ column
  rw [Nat.zero_add] at h
  exact h
/-- info: 'Kotsubu.Spec.Jpeg.MeanBounds.advanceAll' depends on axioms: [propext] -/
#guard_msgs in #print axioms advanceAll

/-- info: 'Kotsubu.Spec.Jpeg.MeanBounds.color' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms color

/-- info: 'Kotsubu.Spec.Jpeg.MeanBounds.gray' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms gray

/-- info: 'Kotsubu.Spec.Jpeg.MeanBounds.groups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms groups

/-- info: 'Kotsubu.Spec.Jpeg.MeanBounds.squares' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms squares

end Kotsubu.Spec.Jpeg.MeanBounds
