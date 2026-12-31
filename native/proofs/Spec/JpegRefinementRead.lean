import Spec.JpegRefinementBytes
import Spec.JpegRefinementCode

/-! # A refinement square with both paths through the writer

For each sign use either the compact token or all the words
from its long replacement. Each position in their concatenation
now has a table entry, and decoding that interval and its end
recovers the levels at the requested precision. -/

namespace Kotsubu.Spec.Jpeg.RefinementRead
open RefinementSlots RefinementInterval RefinementCode RefinementEnd RefinementBytes

inductive Written : List Sign → List Nat → Prop where
  | nil : Written [] []
  | cons {x c xs ys rest} (pos : located x c) (seen : Observed x c xs)
      (tail : Written ys rest) : Written (x :: ys) (xs ++ rest)

variable {ys : List Sign} {xs : List Nat} {s : HeaderNames.Scan} {scan : Scan}
  {blocks : Nat} {b : Bits} {q : Nat → Int} {left right : List HeaderNames.Input}

def proper (x : Sign) :=
  RefinementSteps.allowed x ∧ size (ops x) < 64 ∧ RefinementOrder.compact x

theorem exactWords (steps : Written ys xs) (fine : ∀ y ∈ ys, proper y) :
    xs = (RefineProgram.inputs (ys.flatMap ops)).map (TokenBuffer.value 2) := by
  induction steps with
  | nil => rfl
  | cons pos seen tail ih =>
    obtain ⟨⟨ok, n, pack⟩, rest⟩ := List.forall_mem_cons.mp fine
    rw [code ok n pack pos seen, ih rest, List.flatMap_cons, following, List.map_append]
    rfl

theorem legal (ac : 0 < scan.first) (small : scan.last < 64)
    (run : 0 < blocks ∧ blocks ≤ 32767) (order : scan.first ≤ scan.last)
    (same : (ACTarget.layout scan q blocks).ops = ys.flatMap ops)
    (compact : ∀ y ∈ ys, RefinementOrder.compact y) : ∀ y ∈ ys, proper y := by
  have ok := RefinementEnd.fits q order run
  intro y here
  have part := RefinementSteps.room ac small ok same here
  exact ⟨RefinementSteps.shape ok same here, part.2.2.2.2, compact y here⟩

attribute [local irreducible] RefinementInterval.last ACRunUpdate.code

theorem square (mode : s.mode = 2) (ac : ACBytes.later scan)
    (run : 0 < blocks ∧ blocks ≤ 32767) (seen : stored b (ACTarget.layout scan q blocks).tail)
    (header : SquareBytes.Tables s (left ++ LaterBand.words s.mode (layout scan q blocks) ++ right))
    (before : Events.fits s.mode left) (after : Events.fits s.mode right) :
    let plan := ACTarget.layout scan q blocks
    let n := RefinementOrder.count (ACSource.cells scan q) scan.first (scan.last + 1 - scan.first)
    ∃ signs : List Sign, signs.length = n ∧ signs.flatMap ops = plan.ops ∧
      (∀ y ∈ signs, proper y) ∧
      ∀ raw, Written signs raw →
        recovers s scan q blocks left right (raw ++ last blocks b plan.tail) := by
  obtain ⟨signs, same, num, compact⟩ := RefinementOrder.ordered scan q blocks
  have fine := legal ac.2.1 ac.1.2.1 run ac.1.1 same compact
  refine ⟨signs, num, same.symm, fine, ?_⟩
  intro raw wrote
  apply RefinementBytes.read mode ac run header before after
  have hit := RefinementInterval.ordered run seen same [] 0
  rw [interval, RefinementSlots.all, ← exactWords wrote fine] at hit
  exact hit
/-- info: 'Kotsubu.Spec.Jpeg.RefinementRead.exactWords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exactWords

/-- info: 'Kotsubu.Spec.Jpeg.RefinementRead.legal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms legal

/-- info: 'Kotsubu.Spec.Jpeg.RefinementRead.square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms square

end Kotsubu.Spec.Jpeg.RefinementRead
