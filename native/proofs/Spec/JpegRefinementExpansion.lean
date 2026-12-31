import Spec.JpegRefinementInside

/-! # Expanding all internal slots in a JPEG refinement batch

The physical slot list and the end records are traversed
together. A split after any number of input blocks advances
the record index by exactly the slots already used and keeps
the correct outstanding digits for the next block. -/

namespace Kotsubu.Spec.Jpeg.RefinementExpansion
open RefinementMatch (Source)
open RefinementPairs RefinementInside RefinementEndField ACNotes

def all (run : Nat) (dst : List RefinementList.Square) :=
  (ACJoined.expand (RefinementChunk.records run dst) 0 (RefinementList.slots [] dst)).flatten

variable {scan : Scan} {src : List Source} {dst : List RefinementList.Square}
  {bs : List Bool} {run : Nat} {left : List Block}

theorem next (run : Nat) (left : List Block) (b : Block) :
    walk (beginAt run) (left ++ [b]) = step (walk (beginAt run) left) b := by
  rw [after, walk, walk]

attribute [local irreducible] ACJoined.write TokenBuffer.value RefinementPiece.words

theorem expand (order : ACTarget.band scan) (start : run ≤ 32735)
    (same : Pairs scan src dst) (seen : checked scan bs src)
    (few : (left ++ notes scan src).length ≤ 32)
    (small : ∀ b ∈ left ++ notes scan src, b.signs ≤ 63) :
    let t := walk (beginAt run) left
    let ws := records run (left ++ notes scan src)
    (ACJoined.expand ws t.index (RefinementList.slots bs dst)).flatten =
      (inputs scan t bs src).map (TokenBuffer.value 2) := by
  induction same generalizing bs left with
  | nil => rfl
  | @cons a x src dst here later ih =>
    let b := RefinementSigns.note scan a.q
    change (left ++ b :: notes scan src).length ≤ 32 at few
    change ∀ y ∈ left ++ b :: notes scan src, y.signs ≤ 63 at small
    have head := RefinementPiece.expand start here few small seen.1
    have joined : (left ++ [b]) ++ notes scan src = left ++ b :: notes scan src := by simp
    have rest := ih (left := left ++ [b]) seen.2 (by rwa [joined]) (by rwa [joined])
    dsimp only at rest head ⊢
    rw [joined, next, carry, RefinementMatch.bits here] at rest
    rw [RefinementList.slots, ACJoined.splitAt, List.flatten_append, inputs, List.map_append,
      RefinementPiece.width order here, carry, RefinementMatch.bits here]
    exact congr (congrArg List.append head) rest

theorem batch (ac : ACBytes.later scan) (start : run ≤ 32735) (same : Pairs scan src dst)
    (seen : checked scan [] src) (few : src.length ≤ 32) :
    all run dst = (inputs scan (beginAt run) [] src).map (TokenBuffer.value 2) := by
  have size : ([] ++ notes scan src).length ≤ 32 := by simpa [notes] using few
  have small : ∀ b ∈ [] ++ notes scan src, b.signs ≤ 63 := by
    intro b member
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp member
    exact RefinementSigns.small ac.1 ac.2.1 a.q
  have got := expand ac.1 start same seen size small
  rw [all, RefinementChunk.records, described ac.1 same]
  exact got
/-- info: 'Kotsubu.Spec.Jpeg.RefinementExpansion.next' does not depend on any axioms -/
#guard_msgs in #print axioms next

/-- info: 'Kotsubu.Spec.Jpeg.RefinementExpansion.expand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms expand

/-- info: 'Kotsubu.Spec.Jpeg.RefinementExpansion.batch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms batch

end Kotsubu.Spec.Jpeg.RefinementExpansion
