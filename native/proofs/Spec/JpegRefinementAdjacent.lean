import Spec.JpegRefinementCases
import Spec.JpegRefinementRead

/-! # The replacement after the last sign of an adjacent square

The next square has a new sign as well. The preceding end
slot therefore describes at most one block. Its original mark
selects the explicit end or the ordinary one. If a sign already
filled the square then both descriptions omit the end. -/

namespace Kotsubu.Spec.Jpeg.RefinementAdjacent
open ACRunUpdate RefinementNotice RefinementSlots RefinementRead

def choose (marked : Bool) (p : LaterBand.Plan) :=
  if marked then RefinementEnd.finish 1 p else p

def attached (d : Batch) (v : Cell) (b : RefinementInterval.Bits) (p : LaterBand.Plan) :=
  valid d ∧ d.between = [] ∧ d.prior.full = p.tail.isEmpty ∧
    checked d v b (Refine.bits p.tail)

variable {p : LaterBand.Plan} {d : Batch} {v : Cell} {b : RefinementInterval.Bits}
  {ys : List Sign} {raw : List Nat} {scan : Scan} {q : Nat → Int}

theorem kind (selected : ACRun.specified 1 p) (seen : attached d v b p) :
    RefinementOwner.ending d.prior.full v.odd d.between.length = (choose v.odd p).endKind := by
  obtain ⟨_, adjacent, full, ok⟩ := seen
  rw [full, adjacent, List.length_nil]
  cases marked : v.odd with
  | true =>
    simp only [choose, ↓reduceIte, RefinementEnd.finish, RefinementEnd.ending,
      RefinementOwner.ending, Bool.true_or, Nat.zero_add]
  | false =>
    have fits := (ok.1 marked).1
    unfold ACRun.specified at selected
    simp [choose, selected, ACEnd.kind, fits, RefinementOwner.ending]

theorem last (selected : ACRun.specified 1 p) (seen : attached d v b p) :
    output d v b =
      (RefineEnd.words 2 (choose v.odd p).endKind (Refine.bits p.tail)).map (TokenBuffer.value 2) := by
  rw [words seen.1 seen.2.2.2, target, kind selected seen]

theorem body (marked : Bool) (p : LaterBand.Plan) :
    (choose marked p).ops = p.ops ∧ (choose marked p).tail = p.tail := by
  cases marked <;> exact ⟨rfl, rfl⟩

attribute [local irreducible] choose RefineProgram.inputs RefineEnd.words

theorem combined (selected : ACRun.specified 1 p) (seen : attached d v b p)
    (same : p.ops = ys.flatMap ops) (fine : ∀ y ∈ ys, proper y)
    (written : Written ys raw) :
    (LaterBand.words 2 (choose v.odd p)).map (TokenBuffer.value 2) = raw ++ output d v b := by
  rw [LaterBand.words, List.map_append, (body v.odd p).1, (body v.odd p).2,
    same, exactWords written fine, last selected seen]

theorem square (ac : ACBytes.later scan) (seen : attached d v b (ACTarget.layout scan q 1)) :
    let p := ACTarget.layout scan q 1
    let n := RefinementOrder.count (ACSource.cells scan q) scan.first (scan.last + 1 - scan.first)
    ∃ ys : List Sign, ys.length = n ∧ (∀ y ∈ ys, proper y) ∧
      ∀ raw, Written ys raw →
        (LaterBand.words 2 (choose v.odd p)).map (TokenBuffer.value 2) = raw ++ output d v b := by
  obtain ⟨ys, same, num, compact⟩ := RefinementOrder.ordered scan q 1
  have fine := legal ac.2.1 ac.1.2.1 (by decide) ac.1.1 same compact
  have sel : ACRun.specified 1 (ACTarget.layout scan q 1) := ACRun.selected _ _ _ _ _ _
  exact ⟨ys, num, fine, fun _ written => combined sel seen same fine written⟩
/-- info: 'Kotsubu.Spec.Jpeg.RefinementAdjacent.kind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms kind

/-- info: 'Kotsubu.Spec.Jpeg.RefinementAdjacent.last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms last

/-- info: 'Kotsubu.Spec.Jpeg.RefinementAdjacent.body' does not depend on any axioms -/
#guard_msgs in #print axioms body

/-- info: 'Kotsubu.Spec.Jpeg.RefinementAdjacent.combined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms combined

/-- info: 'Kotsubu.Spec.Jpeg.RefinementAdjacent.square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms square

end Kotsubu.Spec.Jpeg.RefinementAdjacent
