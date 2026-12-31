import Spec.JpegBalance

/-! # JPEG lengths as a histogram

shorten_codes searches the 64 counters from the end. A skipped
row can contain at most one leaf, but the deepest leaf in a full
tree cannot stand alone. A search that reaches row one must find
a leaf there. Check each 32-bit update against the corresponding
replacement of leaves, even when both additions hit the same row.
Counters beyond the end of the array are extended by zero. -/

namespace Kotsubu.Spec.Jpeg.Histogram
open Balance

abbrev Rows := Nat → Nat

def records (r : Rows) (ds : List Nat) := ∀ k, r k = ds.count k

def mark (k row : Nat) : Nat := if row == k then 1 else 0

def written (r : Rows) (i j k : Nat) :=
  (r k + 2 ^ 32 - 2 * mark k i + mark k (i - 1) + 2 * mark k (j + 1) - mark k j) % 2 ^ 32

structure Search (r : Rows) (i j : Nat) : Prop where
  positive : 1 ≤ j
  gap : j + 1 < i
  stopped : j = 1 ∨ r j ≠ 0
  skipped : ∀ k, j < k → k + 1 < i → r k = 0

/-- These are the observations at the two exits of the inner
    loop, before advancing to the next depth or removing a pair. -/
inductive Walk : Nat → Rows → Rows → Prop where
  | done (r) : Walk 16 r r
  | down {i : Nat} {r t : Rows} : 16 < i → r i ≤ 1 → Walk (i - 1) r t → Walk i r t
  | pair {i j : Nat} {r s t : Rows} : 16 < i → 2 ≤ r i → Search r i j →
      (∀ k, s k = written r i j k) → Walk i s t → Walk i r t

theorem present {ds r} (table : records r ds) (k : Nat) : k ∈ ds ↔ r k ≠ 0 := by
  rw [table]
  clear table
  induction ds with
  | nil => simp
  | cons x xs ih =>
    by_cases eq : k = x
    · subst x
      simp
    · simp [eq, Ne.symm eq, ih]

private theorem pull {d : Nat} {ds : List Nat} (h : d ∈ ds) :
    ∃ rest, ds.Perm (d :: rest) := by
  obtain ⟨left, right, rfl⟩ := List.append_of_mem h
  exact ⟨_, List.perm_middle⟩

/-- A pass cannot leave just one leaf at the current depth. -/
theorem empty {ds r i} (tree : Tree ds) (table : records r ds)
    (top : ∀ k ∈ ds, k ≤ i) (small : r i ≤ 1) : r i = 0 := by
  apply Classical.byContradiction
  intro some
  obtain ⟨rest, p⟩ := pull ((present table i).mpr some)
  have next := sibling (moved tree p) (fun k h => top k (p.mem_iff.mpr (List.mem_cons_of_mem _ h)))
  have twice : rest.count i ≠ 0 := (present (ds := rest) (r := fun k => rest.count k) (fun _ => rfl) i).mp next
  rw [table, p.count_eq i, List.count_cons] at small
  simp at small
  omega

theorem found {ds r i j} (tree : Tree ds) (table : records r ds)
    (top : deepest ds i) (tall : 16 < i) (seek : Search r i j) : j ∈ ds := by
  rcases seek.stopped with one | hit
  · obtain ⟨es, change⟩ := available tree top tall
    cases change with
    | @step d x rest _ _ _ pos gap input _ =>
      have above : d ≤ i := top.2 d (input.mem_iff.mpr (by simp))
      have member : x ∈ ds := input.mem_iff.mpr (by simp)
      by_cases same : x = j
      · rwa [← same]
      · exact False.elim ((present table x).mp member (seek.skipped x (by omega) (by omega)))
  · exact (present table j).mpr hit

private theorem cons_count (d k : Nat) (ds : List Nat) :
    (d :: ds).count k = ds.count k + mark k d := by
  rw [List.count_cons]
  by_cases eq : k = d
  · subst d
    simp [mark]
  · simp [mark, Ne.symm eq]

private theorem exact_row {r : Rows} {i j k : Nat} {rest ds : List Nat}
    (table : records r ds) (input : ds.Perm (i :: i :: j :: rest))
    (small : ((i - 1) :: (j + 1) :: (j + 1) :: rest).length ≤ 257) :
    written r i j k = ((i - 1) :: (j + 1) :: (j + 1) :: rest).count k := by
  let output := (i - 1) :: (j + 1) :: (j + 1) :: rest
  have limit : output.count k < 2 ^ 32 :=
    Nat.lt_of_le_of_lt List.count_le_length (Nat.lt_of_le_of_lt small (by decide))
  have equal : r k + 2 ^ 32 - 2 * mark k i + mark k (i - 1) + 2 * mark k (j + 1) - mark k j =
      output.count k + 2 ^ 32 := by
    rw [table, input.count_eq k]
    simp only [output, cons_count]
    omega
  unfold written
  rw [equal, Nat.add_mod_right, Nat.mod_eq_of_lt limit]

theorem replaced {ds r i j} {s : Rows} (tree : Tree ds) (table : records r ds)
    (top : ∀ k ∈ ds, k ≤ i) (tall : 16 < i) (two : 2 ≤ r i)
    (seek : Search r i j) (write : ∀ k, s k = written r i j k) :
    ∃ es, Change ds es ∧ records s es ∧ ∀ k ∈ es, k ≤ i := by
  have first := (present table i).mpr (by omega)
  have split := found tree table ⟨first, top⟩ tall seek
  obtain ⟨one, p⟩ := pull first
  obtain ⟨two', q⟩ := pull (sibling (moved tree p)
    (fun k h => top k (p.mem_iff.mpr (List.mem_cons_of_mem _ h))))
  have pair := p.trans (List.Perm.cons i q)
  have gap := seek.gap
  have other : j ∈ two' := by
    have member := pair.mem_iff.mp split
    simpa [show j ≠ i by omega] using member
  obtain ⟨rest, u⟩ := pull other
  have input := pair.trans (List.Perm.cons i (List.Perm.cons i u))
  have change := Change.step tall seek.positive gap input (List.Perm.refl _)
  have out := (preserves tree change).1
  refine ⟨_, change, fun k => (write k).trans (exact_row table input out.few), ?_⟩
  intro k member
  simp only [List.mem_cons] at member
  rcases member with rfl | rfl | rfl | rest
  · omega
  · omega
  · omega
  · exact top _ (input.mem_iff.mpr (by simp [rest]))

theorem walked {ds r t i} (tree : Tree ds) (table : records r ds)
    (top : ∀ k ∈ ds, k ≤ i) (run : Walk i r t) :
    ∃ es, Changes ds es ∧ records t es ∧ ∀ k ∈ es, k ≤ 16 := by
  induction run generalizing ds with
  | done => exact ⟨_, .same _, table, top⟩
  | @down i r t tall small _ ih =>
    have none := empty tree table top small
    apply ih tree table
    intro k h
    have le := top k h
    have ne : k ≠ i := by rintro rfl; exact (present table _).mp h none
    omega
  | pair tall two seek write _ ih =>
    obtain ⟨es, change, counts, bound⟩ := replaced tree table top tall two seek write
    obtain ⟨out, next, final, fits⟩ := ih (preserves tree change).1 counts bound
    exact ⟨out, .more change next, final, fits⟩

theorem finished {ds r t} (tree : Tree ds) (table : records r ds) (run : Walk 63 r t) :
    ∃ es, Tree es ∧ es.length = ds.length ∧ records t es ∧ ∀ k ∈ es, k ≤ 16 := by
  obtain ⟨es, steps, counts, short⟩ := walked tree table (fun k h => (tree.range k h).2) run
  obtain ⟨out, size⟩ := retained tree steps
  exact ⟨es, out, size, counts, short⟩

/-- info: 'Kotsubu.Spec.Jpeg.Histogram.present' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms present

/-- info: 'Kotsubu.Spec.Jpeg.Histogram.empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms empty

/-- info: 'Kotsubu.Spec.Jpeg.Histogram.found' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms found

/-- info: 'Kotsubu.Spec.Jpeg.Histogram.replaced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms replaced

/-- info: 'Kotsubu.Spec.Jpeg.Histogram.walked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms walked

/-- info: 'Kotsubu.Spec.Jpeg.Histogram.finished' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms finished

end Kotsubu.Spec.Jpeg.Histogram
