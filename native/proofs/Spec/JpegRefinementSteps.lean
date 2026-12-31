import Spec.JpegRefinementShort
import Spec.JpegRefinementEnd

/-! # Distances between consecutive signs in one band

An operation consumes its path and one additional position.
For a skip the latter is the sixteenth zero. For a sign it is
the coefficient being introduced. The number of entries is one
plus the number of old coefficients along the whole path. -/

namespace Kotsubu.Spec.Jpeg.RefinementSteps
open Refine RefinementSlots RefinementShort

def valid (op : RefineOp.Op) :=
  match op.kind with
  | .skip => zeros op.path = 15
  | .fresh _ _ => zeros op.path < 16

def allowed (x : Sign) := (∀ p ∈ x.skips, zeros p = 15) ∧ zeros x.path < 16

variable {scan : Scan} {xs : Nat → ACChange.Cell} {k r : Nat} {p : LaterBand.Plan}
  {ys : List Sign} {x : Sign}

theorem legal (ok : ACLayout.Fits scan xs k r p) : ∀ op ∈ p.ops, valid op := by
  induction ok with
  | endAt _ _ _ => simp
  | @more _ op _ first _ ih =>
    refine List.forall_mem_cons.mpr ⟨?_, ih⟩
    have h := first.2
    unfold valid
    cases kind : op.kind <;> rw [kind] at h
    · exact h.2.2
    · exact h.2.2.1

theorem shape (ok : ACLayout.Fits scan xs k r p) (same : p.ops = ys.flatMap ops)
    (member : x ∈ ys) : allowed x := by
  have all := legal ok
  rw [same] at all
  have inside : ∀ op ∈ ops x, valid op :=
    fun op h => all op (List.mem_flatMap.mpr ⟨x, member, h⟩)
  refine ⟨fun path h => ?_, ?_⟩
  · exact inside ⟨path, .skip⟩ (List.mem_append_left _ (List.mem_map.mpr ⟨path, h, rfl⟩))
  · exact inside ⟨x.path, .fresh x.positive x.together⟩ (by simp [ops])

theorem prior (ps : List Path) (ok : ∀ path ∈ ps, zeros path = 15) :
    size (RefinementOrder.waiting ps) = 16 * ps.length + (ps.flatMap bits).length := by
  induction ps with
  | nil => rfl
  | cons path ps ih =>
    obtain ⟨here, rest⟩ := List.forall_mem_cons.mp ok
    have n := Refine.count path
    rw [RefinementOrder.waiting, List.map_cons, size, ← RefinementOrder.waiting,
      ih rest, List.length_cons, List.flatMap_cons, List.length_append]
    dsimp only
    omega

theorem width (ok : allowed x) :
    size (ops x) = skipped x + (corrections x + 1) := by
  change size (RefinementOrder.waiting x.skips ++ [⟨x.path, .fresh x.positive x.together⟩]) = _
  rw [consumed, prior x.skips ok.1, size, size, skipped, corrections, List.length_append]
  have h := Refine.count x.path
  dsimp only
  omega

theorem portion (ys : List Sign) (member : x ∈ ys) :
    size (ops x) ≤ size (ys.flatMap ops) := by
  obtain ⟨left, right, rfl⟩ := List.append_of_mem member
  rw [List.flatMap_append, List.flatMap_cons, consumed, consumed]
  omega

theorem room (ac : 0 < k) (bound : scan.last < 64) (ok : ACLayout.Fits scan xs k r p)
    (same : p.ops = ys.flatMap ops) (member : x ∈ ys) :
    skipped x < 63 ∧ x.skips.length ≤ 3 ∧ corrections x < 63 ∧
      steps x (size (ops x)) (corrections x + 1) ∧ size (ops x) < 64 := by
  have h := width (shape ok same member)
  have upto := area ok
  rw [same] at upto
  have part := portion ys member
  have whole : 16 * x.skips.length ≤ skipped x := Nat.le_add_right _ _
  exact ⟨by omega, by omega, by omega, ⟨rfl, h⟩, by omega⟩
/-- info: 'Kotsubu.Spec.Jpeg.RefinementSteps.legal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms legal

/-- info: 'Kotsubu.Spec.Jpeg.RefinementSteps.shape' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms shape

/-- info: 'Kotsubu.Spec.Jpeg.RefinementSteps.prior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms prior

/-- info: 'Kotsubu.Spec.Jpeg.RefinementSteps.width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms width

/-- info: 'Kotsubu.Spec.Jpeg.RefinementSteps.portion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms portion

/-- info: 'Kotsubu.Spec.Jpeg.RefinementSteps.room' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms room

end Kotsubu.Spec.Jpeg.RefinementSteps
