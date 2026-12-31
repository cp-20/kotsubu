import Spec.JpegRefinementEnd
import Spec.JpegRefinementOrder

/-! # Physical words from a refinement square

Take one slot per sign in the original order. An end beyond
the last sign supplies the run and the remaining correction
words from their actual interval. No end or corrections are
needed when a new sign occupies the last position. -/

namespace Kotsubu.Spec.Jpeg.RefinementInterval
open ACJoined LaterBand Refine RefinementSlots RefinementEnd

structure Bits where
  raw : Nat → Nat
  string : Nat → Nat
  first : Nat
  stop : Nat

def stored (b : Bits) (tail : Path) :=
  tail ≠ [] → ACRebuild.source b.raw b.string b.first b.stop (bits tail)

def last (blocks : Nat) (b : Bits) (tail : Path) :=
  if tail.isEmpty then []
  else ACRunUpdate.code 2 blocks :: ACRebuild.physical b.raw b.first b.stop

def interval (records : List Nat) (atSlot : Nat) (ys : List Sign)
    (blocks : Nat) (b : Bits) (tail : Path) :=
  (expand records atSlot (ys.map slot)).flatten ++ last blocks b tail

variable {blocks : Nat} {b : Bits} {p : Plan} {ys : List Sign} {tail : Path}

theorem code (run : 0 < blocks ∧ blocks ≤ 32767) :
    (Events.run 2 blocks).map (TokenBuffer.value 2) = [ACRunUpdate.code 2 blocks] :=
  EndCodes.refinement run.1 run.2

attribute [local irreducible] ACRunUpdate.code ACRebuild.physical

theorem endWords (run : 0 < blocks ∧ blocks ≤ 32767) (seen : stored b tail) :
    (RefineEnd.words 2 (ending blocks tail) (bits tail)).map (TokenBuffer.value 2) =
      last blocks b tail := by
  cases tail with
  | nil => rfl
  | cons a rest =>
    have got := (ACRebuild.part (seen (by simp))).1
    change (Events.run 2 blocks ++ CorrectionString.tokens (bits (a :: rest))).map
      (TokenBuffer.value 2) = _
    rw [List.map_append, code run, List.singleton_append]
    simp only [last, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, got, ACCorrections.raw]

theorem ordered (run : 0 < blocks ∧ blocks ≤ 32767) (seen : stored b p.tail)
    (same : p.ops = ys.flatMap ops) (records : List Nat) (atSlot : Nat) :
    (words 2 (finish blocks p)).map (TokenBuffer.value 2) =
      interval records atSlot ys blocks b p.tail := by
  simp only [words, finish, List.map_append, interval,
    RefinementSlots.all, endWords run seen, same]

theorem fromLevels (scan : Scan) (q : Nat → Int) (run : 0 < blocks ∧ blocks ≤ 32767)
    (seen : stored b (ACTarget.layout scan q blocks).tail) :
    let xs := ACSource.cells scan q
    let n := RefinementOrder.count xs scan.first (scan.last + 1 - scan.first)
    ∃ ys : List Sign, ys.length = n ∧ (∀ y ∈ ys, RefinementOrder.compact y) ∧
      ∀ records atSlot,
        (words 2 (layout scan q blocks)).map (TokenBuffer.value 2) =
          interval records atSlot ys blocks b (ACTarget.layout scan q blocks).tail := by
  obtain ⟨ys, same, num, compact⟩ := RefinementOrder.ordered scan q blocks
  exact ⟨ys, num, compact, ordered run seen same⟩
/-- info: 'Kotsubu.Spec.Jpeg.RefinementInterval.code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms code

/-- info: 'Kotsubu.Spec.Jpeg.RefinementInterval.endWords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms endWords

/-- info: 'Kotsubu.Spec.Jpeg.RefinementInterval.ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ordered

/-- info: 'Kotsubu.Spec.Jpeg.RefinementInterval.fromLevels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fromLevels

end Kotsubu.Spec.Jpeg.RefinementInterval
