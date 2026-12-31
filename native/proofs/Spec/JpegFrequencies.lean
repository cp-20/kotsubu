import Spec.JpegIssued

/-! # Filling the JPEG symbol list

use_code may stop adding new symbols at 256 entries. The entries
have distinct byte-sized names. A full list therefore already
contains any name that could still be requested. -/

namespace Kotsubu.Spec.Jpeg.Frequencies
open Writer KindsFollowed

private theorem no_more (xs ys : List Nat) (distinct : xs.Nodup)
    (subset : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨left, right, rfl⟩ := List.append_of_mem (subset x (by simp))
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp distinct
    have rest : ∀ y ∈ xs, y ∈ left ++ right := by
      intro y hy
      have h := subset y (List.mem_cons_of_mem x hy)
      have diff : y ≠ x := by rintro rfl; exact fresh hy
      simpa [diff] using h
    have := ih (left ++ right) tail rest
    simp only [List.length_cons, List.length_append] at this ⊢
    omega

theorem full {rows : List Nat} (distinct : rows.Nodup) (byte : ∀ x ∈ rows, x < 256)
    (filled : rows.length = 256) {s : Nat} (symbol : s < 256) : s ∈ rows := by
  apply Classical.byContradiction
  intro absent
  have max := no_more (s :: rows) (List.range 256) (List.nodup_cons.mpr ⟨absent, distinct⟩)
    (by
      intro x hx
      apply List.mem_range.mpr
      rcases List.mem_cons.mp hx with rfl | member
      · exact symbol
      · exact byte x member)
  simp [filled] at max

/-- The count of any contributing kind is a lower bound for the
    sum of the frequencies of all kinds of this symbol. -/
def included (rows : List Nat) (s count sum : Nat) : Prop :=
  rows.Nodup ∧ (∀ x ∈ rows, x < 256) ∧ count ≤ sum ∧
    (sum % 2 ^ 32 ≠ 0 → s ∈ rows ∨ rows.length = 256)

theorem appears {rows s count sum} (kept : included rows s count sum) (symbol : s < 256)
    (used : 0 < count) (room : sum < 2 ^ 32) : s ∈ rows := by
  obtain ⟨distinct, byte, lower, listed⟩ := kept
  rcases listed (by rw [Nat.mod_eq_of_lt room]; omega) with present | filled
  · exact present
  · exact full distinct byte filled symbol

/-- The table may put the symbols in a new order. It still
    offers the original name to the numbering pass. -/
theorem named {rows s count sum} {table : Table} (kept : included rows s count sum)
    (symbol : s < 256) (used : 0 < count) (room : sum < 2 ^ 32)
    (names : (table.map Prod.fst).Perm rows) : (table.lookup s).isSome := by
  have member := names.mem_iff.mpr (appears kept symbol used room)
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp member
  apply Option.isSome_iff_ne_none.mpr
  intro missing
  have := List.lookup_eq_none_iff.mp missing p hp
  simp at this

theorem ready {rows count sum} {tables : Array Alphabet} {out : Nat → Nat → Nat}
    {a : Alphabet} {m : Meaning} {p : Nat} (kept : included rows m.symbol count sum)
    (symbol : m.symbol < 256) (used : 0 < count) (room : sum < 2 ^ 32)
    (names : (a.table.map Prod.fst).Perm rows) (number : m.code < 4) (width : m.plain ≤ 14)
    (payload : p < 2 ^ m.plain) (here : tables[m.code]? = some a)
    (validTable : valid .jpeg a.size a.table) (assigned : Assigned .jpeg a.table (out m.code)) :
    Issued.ready tables out ⟨m, p⟩ := by
  refine ⟨payload, ?_⟩
  dsimp only
  rw [ite_eq_right (Nat.ne_of_lt number)]
  exact ⟨number, width, a, here, validTable, assigned, named kept symbol used room names⟩

/-- info: 'Kotsubu.Spec.Jpeg.Frequencies.full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms full

/-- info: 'Kotsubu.Spec.Jpeg.Frequencies.appears' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms appears

/-- info: 'Kotsubu.Spec.Jpeg.Frequencies.named' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms named

/-- info: 'Kotsubu.Spec.Jpeg.Frequencies.ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ready

end Kotsubu.Spec.Jpeg.Frequencies
