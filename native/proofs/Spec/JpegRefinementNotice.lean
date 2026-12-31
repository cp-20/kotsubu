import Spec.JpegRefinementOwner
import Spec.JpegRefinementInterval

/-! # A physical end slot before the next signed square

Use the exact notes of this batch, the provisional token and the
correction words emitted from the interval between the signs.
The next signed square need not be adjacent to the preceding one.
No correction word is required when the slot stays ordinary. -/

namespace Kotsubu.Spec.Jpeg.RefinementNotice
open ACNotes ACRecord ACRunUpdate ACCorrections RefinementOwner

structure Batch where
  run : Nat
  left : List Block
  prior : Block
  between : List Block
  next : Block
  right : List Block

def preceding (d : Batch) := d.left ++ d.prior :: d.between

def blocks (d : Batch) := preceding d ++ d.next :: d.right

def valid (d : Batch) :=
  d.run ≤ 32735 ∧ (blocks d).length ≤ 32 ∧ (∀ b ∈ blocks d, b.signs ≤ 63) ∧
  0 < d.prior.signs ∧ quiet d.between ∧ 0 < d.next.signs

def records (d : Batch) := notes (beginAt d.run) (blocks d)

def index (d : Batch) := (walk (beginAt d.run) d.left).index + 1 + d.prior.signs

def checked (d : Batch) (v : Cell) (b : RefinementInterval.Bits) (bs : List Bool) :=
  consistent v bs ∧ ACRebuild.attached v (index d) (records d) b.raw b.string b.first b.stop bs

def output (d : Batch) (v : Cell) (b : RefinementInterval.Bits) :=
  ACRebuild.rebuilt v (index d) (records d) (ACRebuild.physical b.raw b.first b.stop)

def target (d : Batch) (v : Cell) (bs : List Bool) :=
  RefineEnd.words 2 (ending d.prior.full v.odd d.between.length) bs

variable {d : Batch} {v : Cell} {b : RefinementInterval.Bits} {bs : List Bool}

theorem owner (ok : valid d) :
    let atEnd := walk (beginAt d.run) (preceding d)
    atEnd.index = index d ∧ atEnd.pending = RefinementOwner.length d.prior.full d.between.length ∧
      choice atEnd v.odd = ending d.prior.full v.odd d.between.length :=
  RefinementOwner.atNext _ _ _ ok.2.2.2.1 ok.2.2.2.2.1

attribute [local irreducible] ACRebuild.rebuilt ACRebuild.physical RefineEnd.words

theorem words (ok : valid d) (seen : checked d v b bs) :
    output d v b = (target d v bs).map (TokenBuffer.value 2) := by
  obtain ⟨place, _, kind⟩ := owner (v := v) ok
  obtain ⟨start, few, fit, _, _, signed⟩ := ok
  have use : ACRebuild.attached v (walk (beginAt d.run) (preceding d)).index
      (records d) b.raw b.string b.first b.stop bs := by
    rw [place]
    exact seen.2
  have full := ACRebuild.values seen.1 d.run (preceding d) d.next d.right signed few fit start use
  dsimp only at full
  rw [place, kind] at full
  exact full

theorem count (ok : valid d) :
    d.between.length + 2 ≤ 32 ∧ 0 < index d := by
  obtain ⟨_, few, _, signed, _⟩ := ok
  simp only [blocks, preceding, List.length_append, List.length_cons] at few
  unfold index
  omega
/-- info: 'Kotsubu.Spec.Jpeg.RefinementNotice.owner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms owner

/-- info: 'Kotsubu.Spec.Jpeg.RefinementNotice.words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms words

/-- info: 'Kotsubu.Spec.Jpeg.RefinementNotice.count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms count

end Kotsubu.Spec.Jpeg.RefinementNotice
