import Spec.JpegMeanArrays
import Spec.JpegMeanDirectory

/-! # The DC directory is exactly the set of used kinds

Classify a block by the table side and the width of the
difference from its own component's predictor. Such a pair
has an entry precisely if it occurs. No two entries represent
that pair. Every use still reads its own signed amplitude. -/

namespace Kotsubu.Spec.Jpeg.MeanKinds
open SequentialPredict MeanList MeanPoint MeanDirectory PhysicalIndex

def occurs (p : State) (xs : List Block) (side n : Nat) :=
  ∃ i b, xs[i]? = some b ∧ b.side = side ∧ size p xs i b = n

def slotFor (s : HeaderNames.Scan) (side n j : Nat) :=
  j < s.n ∧ s.kind j = 16 * side + n ∧ s.value j = ⟨side, n, n⟩

variable {s : HeaderNames.Scan} {p : State} {xs : List Block} {side n i j k : Nat}
  {b : Block} {tail : List UInt8}

theorem exactUse (sent : MeanBytes.Sent s p xs) (here : xs[i]? = some b) (tail : List UInt8) :
    let n := size p xs i b
    let ts := stream p xs
    ∃ j, slotFor s b.side n j ∧ targets s ts tail i j ∧
      PhysicalIndex.unpack s ts tail i j = input b.side (differenceAt p xs i b) ∧
      ∀ k, slotFor s b.side n k → k = j := by
  obtain ⟨_, _, j, atIndex, word, _, only⟩ := MeanPoint.slot sent tail here
  obtain ⟨_, kind, meaning, _⟩ := fields sent here atIndex
  refine ⟨j, ⟨atIndex.1, kind, meaning⟩, atIndex, word, ?_⟩
  intro k h
  exact only k ⟨h.1, h.2.1.trans (kind.symm.trans atIndex.2)⟩

theorem used (sent : MeanBytes.Sent s p xs) (entry : slotFor s side n j) :
    occurs p xs side n := by
  obtain ⟨i, b, here, point, _⟩ := every sent [] entry.1
  have same := (fields sent here point).2.2.1.symm.trans entry.2.2
  cases same
  exact ⟨i, b, here, rfl, rfl⟩

theorem exists_iff (sent : MeanBytes.Sent s p xs) :
    (∃ j, slotFor s side n j) ↔ occurs p xs side n := by
  constructor
  · rintro ⟨j, atSlot⟩
    exact used sent atSlot
  · rintro ⟨i, b, here, rfl, rfl⟩
    obtain ⟨j, ready, _⟩ := exactUse sent here []
    exact ⟨j, ready⟩

theorem unique (sent : MeanBytes.Sent s p xs) (first : slotFor s side n j)
    (second : slotFor s side n k) : j = k := by
  obtain ⟨i, b, here, rfl, rfl⟩ := used sent first
  obtain ⟨u, _, _, _, only⟩ := exactUse sent here []
  exact (only j first).trans (only k second).symm

theorem actual (sent : MeanBytes.Sent s p xs) (tail : List UInt8) (inside : j < s.n) :
    ∃ i b, xs[i]? = some b ∧ slotFor s b.side (size p xs i b) j ∧
      targets s (stream p xs) tail i j ∧ size p xs i b ≤ 11 := by
  obtain ⟨i, b, here, hit, kind, _⟩ := every sent tail inside
  obtain ⟨width, _, meaning, _⟩ := fields sent here hit
  exact ⟨i, b, here, ⟨inside, kind, meaning⟩, hit, width⟩
/-- info: 'Kotsubu.Spec.Jpeg.MeanKinds.exactUse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exactUse

/-- info: 'Kotsubu.Spec.Jpeg.MeanKinds.used' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms used

/-- info: 'Kotsubu.Spec.Jpeg.MeanKinds.exists_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exists_iff

/-- info: 'Kotsubu.Spec.Jpeg.MeanKinds.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms unique

/-- info: 'Kotsubu.Spec.Jpeg.MeanKinds.actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms actual

end Kotsubu.Spec.Jpeg.MeanKinds
