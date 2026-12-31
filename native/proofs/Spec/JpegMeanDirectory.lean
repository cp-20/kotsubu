import Spec.JpegMeanPoint

/-! # The occupied entries of a progressive DC directory

Every entry names the mean difference of an actual block.
Two uses select the same entry exactly when the table side
and the number of amplitude bits agree. The amplitudes and
the incoming predictors may differ. -/

namespace Kotsubu.Spec.Jpeg.MeanDirectory
open SequentialPredict MeanList MeanPoint PhysicalIndex

def size (p : State) (xs : List Block) (i : Nat) (b : Block) :=
  Signed.width (differenceAt p xs i b)

variable {s : HeaderNames.Scan} {p : State} {a b : Block} {xs : List Block}
  {i j k l : Nat} {tail back : List UInt8}

theorem fields (sent : MeanBytes.Sent s p xs) (here : xs[i]? = some b)
    (target : targets s (stream p xs) tail i j) :
    let n := size p xs i b
    n ≤ 11 ∧ s.kind j = 16 * b.side + n ∧ s.value j = ⟨b.side, n, n⟩ ∧
      PhysicalIndex.unpack s (stream p xs) tail i j = input b.side (differenceAt p xs i b) := by
  obtain ⟨point, small, _⟩ := named sent.old sent.seen here
  have fit := clean sent.mode sent.old sent.seen
  have same := (exactInput sent.header fit point target).1
  have kind := target.2.trans (PhysicalSlot.read sent.header fit tail point).2.1
  exact ⟨(Signed.category _ 11).mpr small, kind, congrArg HeaderNames.Input.meaning same, same⟩

theorem every (sent : MeanBytes.Sent s p xs) (tail : List UInt8) (inside : j < s.n) :
    ∃ i b, xs[i]? = some b ∧ targets s (stream p xs) tail i j ∧
      s.kind j = 16 * b.side + size p xs i b ∧
      PhysicalIndex.unpack s (stream p xs) tail i j = input b.side (differenceAt p xs i b) := by
  obtain ⟨i, bound, target, _⟩ :=
    PhysicalIndex.every sent.header (clean sent.mode sent.old sent.seen) tail inside
  rw [(MeanBytes.directory sent tail).2.1] at bound
  have here := List.getElem?_eq_getElem bound
  obtain ⟨_, kind, _, exactField⟩ := fields sent here target
  exact ⟨i, xs[i], here, target, kind, exactField⟩

theorem same (sent : MeanBytes.Sent s p xs) (first : xs[i]? = some a) (second : xs[k]? = some b)
    (one : targets s (stream p xs) tail i j) (two : targets s (stream p xs) back k l) :
    j = l ↔ a.side = b.side ∧ size p xs i a = size p xs k b := by
  have left := (named sent.old sent.seen first).1
  have right := (named sent.old sent.seen second).1
  have sameKind := (PhysicalIndex.same sent.header (clean sent.mode sent.old sent.seen)
    left right one two).1
  have firstSize := (fields sent first one).1
  have secondSize := (fields sent second two).1
  rw [sameKind]
  change 16 * a.side + size p xs i a = 16 * b.side + size p xs k b ↔ _
  omega
/-- info: 'Kotsubu.Spec.Jpeg.MeanDirectory.fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fields

/-- info: 'Kotsubu.Spec.Jpeg.MeanDirectory.every' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms every

/-- info: 'Kotsubu.Spec.Jpeg.MeanDirectory.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms same

end Kotsubu.Spec.Jpeg.MeanDirectory
