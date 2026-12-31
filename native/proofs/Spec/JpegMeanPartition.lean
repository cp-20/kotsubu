import Spec.JpegSequentialStrip

/-! # Which call writes a JPEG block

The color routine counts MCUs. The gray routine counts single
blocks. Both advance by their full capacity after each call,
including the final one. Exactly one real position in one call
belongs to each column of a row, even when the row is short. -/

namespace Kotsubu.Spec.Jpeg.MeanPartition

def width (color : Bool) := if color then 512 else 1024

def start (step k : Nat) := step * k

def count (step w k : Nat) := min (w - start step k) step

def real (step w k j : Nat) := start step k < w ∧ j < count step w k

variable {step w k j x : Nat}

theorem next (step k : Nat) : start step (k + 1) = start step k + step :=
  Nat.mul_succ step k

theorem length (here : start step k < w) (pos : 0 < step) :
    0 < count step w k ∧ count step w k ≤ step ∧
    start step k + count step w k = min (start step (k + 1)) w := by
  rw [next, count]
  omega

theorem index (pos : 0 < step) (here : real step w k j) :
    start step k + j < w ∧ (start step k + j) / step = k ∧ (start step k + j) % step = j := by
  obtain ⟨active, inside⟩ := here
  unfold count at inside
  have small : j < step := by omega
  refine ⟨by omega, ?_, ?_⟩
  · rw [start, Nat.mul_add_div pos, Nat.div_eq_of_lt small, Nat.add_zero]
  · rw [start, Nat.mul_add_mod, Nat.mod_eq_of_lt small]

theorem covers (pos : 0 < step) (inside : x < w) :
    real step w (x / step) (x % step) ∧ start step (x / step) + x % step = x := by
  have same : start step (x / step) + x % step = x := Nat.div_add_mod x step
  have small := Nat.mod_lt x pos
  exact ⟨⟨by omega, by unfold count; omega⟩, same⟩

theorem unique (pos : 0 < step) (here : real step w k j) (same : start step k + j = x) :
    k = x / step ∧ j = x % step := by
  obtain ⟨_, row, col⟩ := index pos here
  rw [same] at row col
  exact ⟨row.symm, col.symm⟩

theorem color (inside : x < w) :
    real (width true) w (x / 512) (x % 512) ∧ start 512 (x / 512) + x % 512 = x :=
  covers (by decide : 0 < 512) inside

theorem gray (inside : x < w) :
    real (width false) w (x / 1024) (x % 1024) ∧ start 1024 (x / 1024) + x % 1024 = x :=
  covers (by decide : 0 < 1024) inside
/-- info: 'Kotsubu.Spec.Jpeg.MeanPartition.next' does not depend on any axioms -/
#guard_msgs in #print axioms next

/-- info: 'Kotsubu.Spec.Jpeg.MeanPartition.length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms length

/-- info: 'Kotsubu.Spec.Jpeg.MeanPartition.index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms index

/-- info: 'Kotsubu.Spec.Jpeg.MeanPartition.covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms covers

/-- info: 'Kotsubu.Spec.Jpeg.MeanPartition.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms unique

/-- info: 'Kotsubu.Spec.Jpeg.MeanPartition.color' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms color

/-- info: 'Kotsubu.Spec.Jpeg.MeanPartition.gray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gray

end Kotsubu.Spec.Jpeg.MeanPartition
