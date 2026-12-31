import Spec.JpegRefinementList
import Spec.JpegACTarget

/-! # Recovering sign slots from the successive approximation scan

A skip never stands alone. The writer uses one slot for a new
sign, including all the skips just before it. Such a slot can
hold its correction bits directly exactly when there are no
skips and the field fits in thirteen bits. -/

namespace Kotsubu.Spec.Jpeg.RefinementOrder
open ACChange ACEnd ACChoose ACLayout Refine RefinementSlots

def count (xs : Nat → Cell) : Nat → Nat → Nat
  | _, 0 => 0
  | i, n + 1 =>
    match xs i with
    | .first _ => 1 + count xs (i + 1) n
    | _ => count xs (i + 1) n

def waiting (ps : List Path) : List RefineOp.Op := ps.map fun p => ⟨p, .skip⟩

def compact (x : Sign) :=
  x.together = true ↔ x.skips = [] ∧ (bits x.path).length ≤ 13

def groups (p : LaterBand.Plan) (ps : List Path) (n : Nat) :=
  ∃ ys : List Sign, waiting ps ++ p.ops = ys.flatMap ops ∧
    ys.length = n ∧ ∀ y ∈ ys, compact y

theorem sign (ps : List Path) (path : Path) (positive : Bool) :
    compact ⟨ps, path, positive, ACChoose.join ps.isEmpty path⟩ := by
  simp [compact, ACChoose.join]

theorem before (ps : List Path) (path : Path) :
    waiting (ps ++ [path]) = waiting ps ++ [⟨path, .skip⟩] := by
  simp [waiting]

theorem grouped (xs : Nat → Cell) (blocks n k : Nat) (path : Path) (ps : List Path)
    (coming : ps ≠ [] → upcoming xs (k + path.length) n = true) :
    groups (write xs blocks n k path ps.isEmpty) ps (count xs (k + path.length) n) := by
  induction n generalizing k path ps with
  | zero =>
    cases ps with
    | nil => exact ⟨[], rfl, rfl, by simp⟩
    | cons a ps =>
      have h := coming (by simp)
      cases h
  | succ n ih =>
    rw [write, count]
    dsimp only
    cases atPlace : xs (k + path.length) with
    | first color =>
      obtain ⟨ys, all, num, yes⟩ := ih (k + path.length + 1) [] [] (by simp)
      refine ⟨⟨ps, path, color, ACChoose.join ps.isEmpty path⟩ :: ys, ?_, ?_, ?_⟩
      · change (write xs blocks n (k + path.length + 1) [] true).ops = ys.flatMap ops at all
        simp only [prepend, List.flatMap_cons, ops, waiting, List.append_assoc,
          List.singleton_append, all]
      · simp only [List.length_cons, List.length_nil, Nat.add_zero] at num ⊢
        omega
      · exact List.forall_mem_cons.mpr ⟨sign ps path color, yes⟩
    | old level bit =>
      have tail := ih k (path ++ [some bit]) ps (by
        intro h
        simpa [upcoming, atPlace, Nat.add_assoc] using coming h)
      simpa only [List.length_append, List.length_singleton, ← Nat.add_assoc] using tail
    | blank =>
      dsimp only
      split
      next more =>
        have tail := ih (k + path.length + 1) [] (ps ++ [path]) (by
          intro _
          simpa using more.2)
        have used : (ps ++ [path]).isEmpty = false := by cases ps <;> rfl
        simp only [groups, before, List.append_assoc, List.singleton_append, List.length_nil,
          Nat.add_zero, used, prepend] at tail ⊢
        exact tail
      next =>
        have tail := ih k (path ++ [none]) ps (by
          intro h
          simpa [upcoming, atPlace, Nat.add_assoc] using coming h)
        simpa only [List.length_append, List.length_singleton, ← Nat.add_assoc] using tail

theorem ordered (scan : Scan) (q : Nat → Int) (blocks : Nat) :
    let plan := ACTarget.layout scan q blocks
    let xs := ACSource.cells scan q
    ∃ ys : List Sign, plan.ops = ys.flatMap ops ∧
      ys.length = count xs scan.first (scan.last + 1 - scan.first) ∧ ∀ y ∈ ys, compact y :=
  grouped _ _ _ _ [] [] (by simp)
/-- info: 'Kotsubu.Spec.Jpeg.RefinementOrder.sign' depends on axioms: [propext] -/
#guard_msgs in #print axioms sign

/-- info: 'Kotsubu.Spec.Jpeg.RefinementOrder.before' depends on axioms: [propext] -/
#guard_msgs in #print axioms before

/-- info: 'Kotsubu.Spec.Jpeg.RefinementOrder.grouped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms grouped

/-- info: 'Kotsubu.Spec.Jpeg.RefinementOrder.ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ordered

end Kotsubu.Spec.Jpeg.RefinementOrder
