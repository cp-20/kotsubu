import Spec.JpegRefinementSigns
import Spec.JpegRefinementRead

/-! # One refinement slot for every new sign

The count used by the token writer agrees with the count of
positions whose scaled magnitude is one. This includes a sign
after any number of skip words. The slots cover the operations
of the chosen layout, in their original order. -/

namespace Kotsubu.Spec.Jpeg.RefinementCard
open RefinementSigns RefinementSlots RefinementRead

def positions (scan : Scan) (q : Nat → Int) (i n : Nat) :=
  (List.range n).filter fun j => fresh scan q (i + j)

variable {scan : Scan} {q : Nat → Int} {i n : Nat}

theorem next (scan : Scan) (q : Nat → Int) (i n : Nat) :
    (positions scan q i (n + 1)).length =
      (fresh scan q i).toNat + (positions scan q (i + 1) n).length := by
  unfold positions
  rw [List.range_succ_eq_map, List.filter_cons, List.filter_map]
  simp only [Function.comp_def, Nat.add_zero, Nat.add_succ, Nat.add_right_comm i 1]
  cases h : fresh scan q i <;> simp [Nat.add_comm 1]

theorem count (left : scan.first ≤ i) (right : i + n ≤ scan.last + 1) (q : Nat → Int) :
    RefinementOrder.count (ACSource.cells scan q) i n = (positions scan q i n).length := by
  induction n generalizing i with
  | zero => simp [positions, RefinementOrder.count]
  | succ n ih =>
    rw [next, RefinementOrder.count]
    have rest := ih (i := i + 1) (by omega) (by omega)
    have same := RefinementQuiet.newSign (q := q) left (by omega)
    cases h : ACSource.cells scan q i <;> simp [h] at same <;> simp [rest, fresh, same]

theorem total (order : ACTarget.band scan) (q : Nat → Int) :
    RefinementOrder.count (ACSource.cells scan q) scan.first (scan.last + 1 - scan.first) =
      (note scan q).signs := by
  have first := order.1
  exact count (Nat.le_refl _) (by omega) q

theorem layout (ac : ACBytes.later scan) (q : Nat → Int) (run : 0 < n ∧ n ≤ 32767) :
    ∃ ys : List Sign, (ACTarget.layout scan q n).ops = ys.flatMap ops ∧
      ys.length = (note scan q).signs ∧ (∀ y ∈ ys, proper y) ∧
      ∀ raw, Written ys raw →
        raw = (RefineProgram.inputs (ACTarget.layout scan q n).ops).map (TokenBuffer.value 2) := by
  obtain ⟨ys, actions, length, compact⟩ := RefinementOrder.ordered scan q n
  have good := legal ac.2.1 ac.1.2.1 run ac.1.1 actions compact
  refine ⟨ys, actions, length.trans (total ac.1 q), good, ?_⟩
  intro raw written
  rw [actions, exactWords written good]
/-- info: 'Kotsubu.Spec.Jpeg.RefinementCard.next' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms next

/-- info: 'Kotsubu.Spec.Jpeg.RefinementCard.count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms count

/-- info: 'Kotsubu.Spec.Jpeg.RefinementCard.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms total

/-- info: 'Kotsubu.Spec.Jpeg.RefinementCard.layout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms layout

end Kotsubu.Spec.Jpeg.RefinementCard
