import Spec.JpegRefinementNotice
import Spec.JpegACManyEnd

/-! # The end slot ahead of the first signed square in a batch

The incoming run includes quiet squares of previous batches.
An empty prefix can still encode a nonempty run, and a single
pending square can supply a packed end even at slot zero. -/

namespace Kotsubu.Spec.Jpeg.RefinementLead
open ACNotes ACRecord ACRunUpdate ACCorrections RefinementOwner

structure Start where
  run : Nat
  left : List Block
  first : Block
  right : List Block

def blocks (d : Start) := d.left ++ d.first :: d.right

def span (d : Start) := d.run + d.left.length

def valid (d : Start) :=
  d.run ≤ 32735 ∧ (blocks d).length ≤ 32 ∧ (∀ a ∈ blocks d, a.signs ≤ 63) ∧
    quiet d.left ∧ 0 < d.first.signs

def records (d : Start) := notes (beginAt d.run) (blocks d)

def checked (d : Start) (v : Cell) (b : RefinementInterval.Bits) (bs : List Bool) :=
  consistent v bs ∧ ACRebuild.attached v 0 (records d) b.raw b.string b.first b.stop bs

def output (d : Start) (v : Cell) (b : RefinementInterval.Bits) :=
  ACRebuild.rebuilt v 0 (records d) (ACRebuild.physical b.raw b.first b.stop)

def selectedEnd (n : Nat) (mark : Bool) : RefineEnd.Kind :=
  if n = 0 then .covered else if n = 1 ∧ mark = false then .packed else .run n

variable {d : Start} {v : Cell} {b : RefinementInterval.Bits} {bs : List Bool}

theorem owner (ok : valid d) (mark : Bool) :
    let s := walk (beginAt d.run) d.left
    s.index = 0 ∧ s.pending = span d ∧ choice s mark = selectedEnd (span d) mark := by
  have quiet := ok.2.2.2.1
  rw [ACNotes.empty _ _ quiet]
  simp only [beginAt, span, choice, needed, ite_true, selectedEnd]
  by_cases one : d.run + d.left.length = 1 <;> cases mark <;> simp [one]

theorem room (ok : valid d) : span d ≤ 32766 := by
  have count := ok.2.1
  have start := ok.1
  simp only [blocks, List.length_append, List.length_cons] at count
  unfold span
  omega

attribute [local irreducible] ACRebuild.rebuilt ACRebuild.physical RefineEnd.words

theorem words (ok : valid d) (seen : checked d v b bs) :
    output d v b = (RefineEnd.words 2 (selectedEnd (span d) v.odd) bs).map (TokenBuffer.value 2) := by
  obtain ⟨place, _, kind⟩ := owner ok v.odd
  obtain ⟨start, few, fit, _, signed⟩ := ok
  have use : ACRebuild.attached v (walk (beginAt d.run) d.left).index
      (records d) b.raw b.string b.first b.stop bs := by
    rw [place]
    exact seen.2
  have full := ACRebuild.values seen.1 d.run d.left d.first d.right signed few fit start use
  dsimp only at full
  rw [place, kind] at full
  exact full

theorem run {xs : List ACMany.Block} (ok : valid d) (some : 0 < xs.length)
    (same : xs.length = span d) (many : ¬ (span d = 1 ∧ v.odd = false))
    (seen : checked d v b (ACMany.corrections xs)) :
    output d v b = (ACManyEnd.words 2 xs).map (TokenBuffer.value 2) ∧ xs.length ≤ 32767 := by
  have bound := room ok
  refine ⟨?_, by omega⟩
  rw [words ok seen, selectedEnd, ite_eq_right (by omega), ite_eq_right many, ← same,
    ACManyEnd.words, ACTailWords.wanted]
/-- info: 'Kotsubu.Spec.Jpeg.RefinementLead.owner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms owner

/-- info: 'Kotsubu.Spec.Jpeg.RefinementLead.room' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms room

/-- info: 'Kotsubu.Spec.Jpeg.RefinementLead.words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms words

/-- info: 'Kotsubu.Spec.Jpeg.RefinementLead.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms run

end Kotsubu.Spec.Jpeg.RefinementLead
