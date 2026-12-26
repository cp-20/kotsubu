import Spec.WriterRows

/-! # From the space occupied by codes to the numbers of the codes

Measure each code in units of one leaf at the greatest depth. Advancing by
that many units gives exactly the same numbers as advancing a row at a time.
This also describes the left and right halves of a WebP tree. -/

namespace Kotsubu.Spec.Writer

abbrev Leaves := List (Nat × Nat)

def mass (width : Nat) (xs : Leaves) : Nat :=
  (xs.map fun p => 2 ^ (width - p.1)).sum

def linear (width base : Nat) : Leaves → List Entry
  | [] => []
  | (n, s) :: xs =>
    let unit := 2 ^ (width - n)
    (n, base / unit, s) :: linear width (base + unit) xs

@[simp] theorem mass_cons (width n s : Nat) (xs : Leaves) :
    mass width ((n, s) :: xs) = 2 ^ (width - n) + mass width xs := by simp [mass]

theorem mass_rows {table : Table} {width : Nat} (inside : ∀ p ∈ table, 1 ≤ p.2 ∧ p.2 ≤ width) :
    mass width (labels 1 (rows table 1 width)) = space width table := by
  have h := (labels_perm inside).map (fun p => 2 ^ (width - p.1))
  simpa [space, mass, Function.comp_def, Prod.swap] using h.sum_nat.symm

private theorem space_mul {table : Table} {k width : Nat} (le : k ≤ width)
    (inside : ∀ p ∈ table, p.2 ≤ k) :
    space width table = space k table * 2 ^ (width - k) := by
  induction table with
  | nil => simp [space]
  | cons p table ih =>
    have tail := ih (fun t ht => inside t (by simp [ht]))
    have bound := inside p (by simp)
    simp only [space, List.map_cons, List.sum_cons] at tail ⊢
    rw [tail, Nat.add_mul, ← Nat.pow_add, show k - p.2 + (width - k) = width - p.2 by omega]

theorem space_grow {table : Table} {k width : Nat} (le : k ≤ width)
    (inside : ∀ p ∈ table, p.2 ≤ k) (full : space k table = 2 ^ k) :
    space width table = 2 ^ width := by
  rw [space_mul le inside, full, ← Nat.pow_add, Nat.add_sub_of_le le]

private theorem linear_row (width n x : Nat) (row : List Nat) (xs : Leaves) :
    linear width (x * 2 ^ (width - n)) (row.map (n, ·) ++ xs) =
      consecutive n x row ++ linear width ((x + row.length) * 2 ^ (width - n)) xs := by
  induction row generalizing x with
  | nil => rfl
  | cons s row ih =>
    simp only [List.map_cons, List.cons_append, linear]
    rw [Nat.mul_div_cancel _ (Nat.two_pow_pos _),
      ← Nat.succ_mul, ih, consecutive_cons, List.cons_append, List.length_cons]
    rw [show x.succ + row.length = x + (row.length + 1) by omega]

theorem linear_series {width n : Nat} (x : Nat) (rs : List (List Nat))
    (inside : n + rs.length ≤ width + 1) :
    linear width (x * 2 ^ (width - n)) (labels n rs) = series n x rs := by
  induction rs generalizing n x with
  | nil => rfl
  | cons row rest ih =>
    rw [labels, linear_row, series]
    congr 1
    cases rest with
    | nil => rfl
    | cons y ys =>
      simp only [List.length_cons] at inside
      have h : width - n = width - (n + 1) + 1 := by omega
      rw [h, Nat.pow_succ, Nat.mul_comm (2 ^ _),
        ← Nat.mul_assoc, Nat.mul_comm _ 2, ih _ (by simp only [List.length_cons]; omega)]

theorem labels_bounds (rs : List (List Nat)) (n : Nat) :
    ∀ p ∈ labels n rs, n ≤ p.1 ∧ p.1 < n + rs.length := by
  induction rs generalizing n with
  | nil => simp [labels]
  | cons row rest ih =>
    intro p hp
    rw [labels, List.mem_append] at hp
    rw [List.length_cons]
    rcases hp with h | h
    · obtain ⟨s, _, rfl⟩ := List.mem_map.mp h
      simp
    · have := ih (n + 1) p h
      omega

theorem labels_sorted (rs : List (List Nat)) (n : Nat) :
    (labels n rs).Pairwise (fun p q => p.1 ≤ q.1) := by
  induction rs generalizing n with
  | nil => simp [labels]
  | cons row rest ih =>
    rw [labels, List.pairwise_append]
    refine ⟨?_, ih _, ?_⟩
    · rw [List.pairwise_map]
      induction row with
      | nil => exact .nil
      | cons _ _ h => exact .cons (by intros; exact Nat.le_refl _) h
    · intro p hp q hq
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hp
      exact Nat.le_trans (Nat.le_succ _) (labels_bounds rest (n + 1) q hq).1

private theorem linear_fits {width base : Nat} {xs : Leaves}
    (inside : ∀ p ∈ xs, p.1 ≤ width) (room : base + mass width xs ≤ 2 ^ width) :
    ∀ e ∈ linear width base xs, e.2.1 < 2 ^ e.1 := by
  induction xs generalizing base with
  | nil => simp [linear]
  | cons p xs ih =>
    obtain ⟨n, s⟩ := p
    have hn : n ≤ width := inside (n, s) (by simp)
    rw [mass_cons] at room
    intro e he
    rw [linear, List.mem_cons] at he
    rcases he with rfl | h
    · apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
      rw [← Nat.pow_add, Nat.add_sub_of_le hn]
      have := Nat.two_pow_pos (width - n)
      omega
    · exact ih (fun t ht => inside t (by simp [ht])) (by omega) e h

theorem series_fits {table : Table} {width : Nat}
    (inside : ∀ p ∈ table, 1 ≤ p.2 ∧ p.2 ≤ width) (room : space width table ≤ 2 ^ width) :
    ∀ e ∈ series 1 0 (rows table 1 width), e.2.1 < 2 ^ e.1 := by
  rw [← linear_series (width := width) _ _ (by simp [Nat.add_comm])]
  apply linear_fits
  · intro p hp
    have := labels_bounds _ _ p hp
    rw [rows_length] at this
    omega
  · simpa [mass_rows inside] using room

end Kotsubu.Spec.Writer
