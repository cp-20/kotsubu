import Spec.JpegPasses

/-! # The two JPEG table sharing trials

The first trial renames the second DC table in the used list.
That edit stays there even if the trial loses. The second trial
only writes words for AC symbols. Thus either decision can be
made independently, including at a tie. -/

namespace Kotsubu.Spec.Jpeg.Sharing
open Writer KindsFollowed Passes

def merge (first : Nat) (m : Meaning) : Meaning :=
  if m.code = first + 1 then { m with code := first } else m

def chosen (dc ac : Bool) (m : Meaning) : Meaning :=
  if dc && m.code == 1 then { m with code := 0 }
  else if ac && m.code == 3 then { m with code := 2 }
  else m

def selected (dc ac : Bool) (apart together : Passes.Codes) : Passes.Codes :=
  fun table => if (dc && table == 0) || (ac && table == 2) then together table else apart table

def candidate (n : Nat) (kind : Nat → Nat) (value : Nat → Meaning)
    (together : Passes.Codes) (first : Nat) (bits : Words) :=
  pass n kind (fun i => merge first (value i)) together bits first

/-- A rejected DC trial can leave entries of the used list
    changed. Even when it does, the AC trial is unaffected. -/
def trials (n : Nat) (kind : Nat → Nat) (value : Nat → Meaning) (apart together : Passes.Codes)
    (bits : Words) (dc ac : Bool) :=
  let start := fill n kind value apart bits
  let middle := if dc then candidate n kind value together 0 start else start
  if ac then candidate n kind (fun i => merge 0 (value i)) together 2 middle else middle

theorem fields (dc ac : Bool) (m : Meaning) :
    (chosen dc ac m).symbol = m.symbol ∧ (chosen dc ac m).plain = m.plain := by
  unfold chosen
  split
  · exact ⟨rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl⟩

theorem result {k i n : Nat} {kind : Nat → Nat} (value : Nat → Meaning)
    (apart together : Passes.Codes) (bits : Words) (dc ac : Bool)
    (inside : i < n) (index : kind i = k) (unique : ∀ j, j < n → kind j = k → j = i)
    (valid : (value i).code < 5) :
    trials n kind value apart together bits dc ac k =
      entry (selected dc ac apart together) (chosen dc ac (value i)) := by
  have one (v : Nat → Meaning) (c : Nat) (start : Words) :
      candidate n kind v together c start k =
        if (merge c (v i)).code = c then entry together (merge c (v i)) else start k := by
    unfold candidate pass
    rw [through_slots _ _ c k i index _ (fun j hj => unique j (List.mem_range.mp hj))]
    simp [inside]
  have base := installed value apart bits inside index unique valid
  have casesOf : (value i).code = 0 ∨ (value i).code = 1 ∨ (value i).code = 2 ∨
      (value i).code = 3 ∨ (value i).code = 4 := by omega
  cases dc <;> cases ac <;> simp only [trials, Bool.false_eq_true, ite_false, ite_true, one, base] <;>
    rcases casesOf with e | e | e | e | e <;>
    simp [entry, Issued.prefixOf, selected, chosen, merge, e]

theorem emitted {k i n payload : Nat} {kind : Nat → Nat} {value : Nat → Meaning}
    {apart together : Passes.Codes} {tables dc ac} (bits : Words)
    (inside : i < n) (index : kind i = k) (unique : ∀ j, j < n → kind j = k → j = i)
    (valid : (value i).code < 5)
    (fits : Issued.ready tables (selected dc ac apart together) ⟨chosen dc ac (value i), payload⟩) :
    let m := chosen dc ac (value i)
    let w := Sent.sent (trials n kind value apart together bits dc ac k) payload
    w.Clean ∧ w.size ≤ 30 ∧
      emit .jpeg (tables.map fun a => number .jpeg a.table) (Issued.request ⟨m, payload⟩) =
        some (w.bits .jpeg) := by
  dsimp only
  rw [result value apart together bits dc ac inside index unique valid]
  exact Issued.named fits

/-- info: 'Kotsubu.Spec.Jpeg.Sharing.fields' does not depend on any axioms -/
#guard_msgs in #print axioms fields

/-- info: 'Kotsubu.Spec.Jpeg.Sharing.result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms result

/-- info: 'Kotsubu.Spec.Jpeg.Sharing.emitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms emitted

end Kotsubu.Spec.Jpeg.Sharing
