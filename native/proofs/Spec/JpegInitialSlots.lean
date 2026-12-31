import Spec.JpegACReserve

/-! # Slots for the first transmission of JPEG AC levels

A level occupies one input slot even if a long zero gap or a
large magnitude will require several words. The sign and the
successive approximation are already reflected in the level. -/

namespace Kotsubu.Spec.Jpeg.InitialSlots
open ACJoined Sparse BandProgram

def pieces (gap : Nat) (v : Int) :=
  (inputs 1 0 (Gaps.coding gap v)).map (TokenBuffer.value 1)

def pack (marked : Bool) (ts : List Nat) : Slot :=
  match ts with
  | [] => .plain 0
  | t :: tail => if marked || !tail.isEmpty then .level t tail else .plain t

theorem present (gap : Nat) (v : Int) : pieces gap v ≠ [] := by
  intro empty
  have n := congrArg List.length empty
  rw [pieces, List.length_map, Gaps.count, List.length_nil] at n
  omega

theorem separate (marked : Bool) {ts : List Nat} (has : ts ≠ []) (records : List Nat) (atSlot : Nat) :
    ACJoined.write records atSlot (pack marked ts) = ts := by
  cases ts with
  | nil => contradiction
  | cons t rest => cases rest <;> cases marked <;> rfl

theorem plain {gap v} (near : gap < 16) (fits : Signed.width v ≤ 8) :
    pack false (pieces gap v) = .plain ((pieces gap v).headD 0) := by
  have n : (pieces gap v).length = 1 := by
    rw [pieces, List.length_map, Gaps.count]
    simp [Nat.div_eq_of_lt near, Nat.not_lt.mpr fits]
  obtain ⟨t, eq⟩ := List.length_eq_one_iff.mp n
  rw [eq]
  rfl

def slots (marked : Nat → Bool) : Nat → Levels → List Slot
  | _, [] => []
  | k, (i, v) :: xs => pack (marked i) (pieces (i - k) v) :: slots marked (i + 1) xs

theorem count (marked : Nat → Bool) (k : Nat) (xs : Levels) :
    (slots marked k xs).length = xs.length := by
  induction xs generalizing k with
  | nil => rfl
  | cons item xs ih =>
    obtain ⟨i, v⟩ := item
    rw [slots, List.length_cons, ih, List.length_cons]

theorem together (records : List Nat) (marked : Nat → Bool) (atSlot k : Nat) (xs : Levels) :
    (expand records atSlot (slots marked k xs)).flatten =
      (inputs 1 0 (code k xs)).map (TokenBuffer.value 1) := by
  induction xs generalizing atSlot k with
  | nil => rfl
  | cons item xs ih =>
    obtain ⟨i, v⟩ := item
    rw [slots, expand, List.flatten_cons, separate _ (present _ _), ih, code]
    simp only [pieces, inputs, List.flatMap_append, List.map_append]

theorem size {scan k xs} (ok : allows scan k xs) :
    xs.length ≤ scan.last + 1 - k ∧ (inputs 1 0 (code k xs)).length ≤ 2 * (scan.last + 1 - k) := by
  induction xs generalizing k with
  | nil => simp [code, inputs]
  | cons item xs ih =>
    obtain ⟨i, v⟩ := item
    rw [allows] at ok
    obtain ⟨lo, hi, _, _, _, tail⟩ := ok
    have bounds := ih tail
    have add (a b : List BandStep.Op) : inputs 1 0 (a ++ b) = inputs 1 0 a ++ inputs 1 0 b :=
      by simp only [inputs, List.flatMap_append]
    rw [List.length_cons, code, add, List.length_append, Gaps.count]
    by_cases large : 8 < Signed.width v <;> simp only [large, ↓reduceIte] <;> omega
/-- info: 'Kotsubu.Spec.Jpeg.InitialSlots.present' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms present

/-- info: 'Kotsubu.Spec.Jpeg.InitialSlots.separate' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms separate

/-- info: 'Kotsubu.Spec.Jpeg.InitialSlots.plain' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms plain

/-- info: 'Kotsubu.Spec.Jpeg.InitialSlots.count' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms count

/-- info: 'Kotsubu.Spec.Jpeg.InitialSlots.together' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms together

/-- info: 'Kotsubu.Spec.Jpeg.InitialSlots.size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms size

end Kotsubu.Spec.Jpeg.InitialSlots
