import Spec.JpegHeaderNames

/-! # Removing the spare JPEG code

The length counts include one extra leaf. It occupies the
all-ones word. Show that a deepest leaf still remains after
dropping it, and that each of the sixteen counts fits in a byte.
The proof uses the size and order of the shortened tree, not the
tie-breaking rule for equal frequencies. -/

namespace Kotsubu.Spec.Jpeg.Reserve
open Writer

def units (ds : List Nat) := (ds.map fun d => 2 ^ (16 - d)).sum

def complete (ds : List Nat) (d : Nat) : Prop :=
  1 ≤ d ∧ d ≤ 16 ∧ (∀ k ∈ ds, 1 ≤ k ∧ k ≤ d) ∧ units ds + 2 ^ (16 - d) = 2 ^ 16

private theorem divides (ds : List Nat) (d : Nat) (below : ∀ k ∈ ds, k < d) :
    2 ^ (17 - d) ∣ units ds := by
  induction ds with
  | nil => simp [units]
  | cons k ds ih =>
    have left : 2 ^ (17 - d) ∣ 2 ^ (16 - k) :=
      Nat.pow_dvd_pow 2 (by have := below k (by simp); omega)
    exact Nat.dvd_add left (ih fun j hj => below j (List.mem_cons_of_mem _ hj))

/-- A lone deepest leaf would contribute an odd number of units
    of that width. All shorter leaves contribute even multiples. -/
theorem another {ds d} (tree : complete ds d) : d ∈ ds := by
  obtain ⟨lo, hi, lengths, full⟩ := tree
  apply Classical.byContradiction
  intro absent
  have below : ∀ k ∈ ds, k < d := by
    intro k hk
    have le := (lengths k hk).2
    have ne : k ≠ d := by rintro rfl; exact absent hk
    omega
  have whole : 2 ^ (17 - d) ∣ units ds + 2 ^ (16 - d) := by
    rw [full]
    exact Nat.pow_dvd_pow _ (by omega)
  have impossible := (Nat.dvd_add_iff_right (divides ds d below)).mpr whole
  have lt : 2 ^ (16 - d) < 2 ^ (17 - d) := Nat.pow_lt_pow_right (by decide) (by omega)
  exact (Nat.not_le_of_lt lt) (Nat.le_of_dvd (Nat.two_pow_pos _) impossible)

private theorem constant (ds : List Nat) (n : Nat) (same : ds.count n = ds.length) :
    (∀ x ∈ ds, x = n) ∧ units ds = ds.length * 2 ^ (16 - n) := by
  induction ds with
  | nil => simp [units]
  | cons k ds ih =>
    have few : ds.count n ≤ ds.length := List.count_le_length
    rw [List.count_cons, List.length_cons] at same
    by_cases eq : k = n
    · subst k
      simp at same
      obtain ⟨all, space⟩ := ih same
      refine ⟨?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | member
        · rfl
        · exact all x member
      · change 2 ^ (16 - n) + units ds = (ds.length + 1) * 2 ^ (16 - n)
        rw [space, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    · simp [eq] at same
      omega

/-- A row of 256 actual symbols would use all available names.
    The complete tree would then have 257 leaves of one depth. -/
theorem byte {ds d} (tree : complete ds d) (few : ds.length ≤ 256) (n : Nat) :
    ds.count n < 256 := by
  have bound : ds.count n ≤ ds.length := List.count_le_length
  apply Classical.byContradiction
  intro large
  obtain ⟨same, total⟩ := constant ds n (by omega)
  have h := same d (another tree)
  subst n
  have size : ds.length = 256 := by omega
  rw [size] at total
  have eq := tree.2.2.2
  rw [total] at eq
  by_cases short : d ≤ 8
  · have many : 2 ^ 8 ≤ 2 ^ (16 - d) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · have less : 2 ^ (16 - d) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
    omega

theorem last (t : Table) (d : Nat) (order : (t.map Prod.snd).Pairwise (· ≤ ·))
    (found : d ∈ t.map Prod.snd) (most : ∀ k ∈ t.map Prod.snd, k ≤ d) :
    ∃ s, t.getLast? = some (s, d) := by
  induction t with
  | nil => simp at found
  | cons x xs ih =>
    rcases x with ⟨s, k⟩
    cases xs with
    | nil =>
      simp at found
      exact ⟨s, by simp [found]⟩
    | cons y ys =>
      rw [List.map_cons, List.pairwise_cons] at order
      have h : d ∈ (y :: ys).map Prod.snd := by
        rcases List.mem_cons.mp found with rfl | member
        · have first : y.2 ∈ (y :: ys).map Prod.snd := by simp
          have le := most _ (List.mem_cons_of_mem _ first)
          have ge := order.1 _ first
          exact (Nat.le_antisymm le ge) ▸ first
        · exact member
      obtain ⟨name, final⟩ := ih order.2 h (fun _ hk => most _ (List.mem_cons_of_mem _ hk))
      exact ⟨name, by simpa using final⟩

theorem valid_table {t : Table} {d : Nat} {rows : List Nat}
    (distinct : rows.Nodup) (names : ∀ x ∈ rows, x < 256) (few : rows.length ≤ 256)
    (tracked : HeaderNames.tracked rows (t.map Prod.fst))
    (order : (t.map Prod.snd).Pairwise (· ≤ ·)) (tree : complete (t.map Prod.snd) d) :
    valid .jpeg 256 t := by
  have perm := HeaderNames.permutation distinct tracked
  have size : (t.map Prod.snd).length ≤ 256 := by
    rw [show (t.map Prod.snd).length = (t.map Prod.fst).length by simp, tracked.1]
    exact few
  obtain ⟨symbol, endOfTable⟩ := last t d order (another tree) fun k hk => (tree.2.2.1 k hk).2
  have eq : space 16 t + 2 ^ (16 - d) = 2 ^ 16 := by
    simpa [space, units, Function.comp_def] using tree.2.2.2
  simp only [valid, ite_true, Bool.and_eq_true, decide_eq_true_eq, reserved, endOfTable]
  refine ⟨⟨List.all_eq_true.mpr ?_, perm.nodup_iff.mpr distinct⟩, Nat.le_refl _, ?_⟩
  · intro p hp
    have label := names p.1 (perm.mem_iff.mp (List.mem_map.mpr ⟨p, hp, rfl⟩))
    obtain ⟨lo, hi⟩ := tree.2.2.1 p.2 (List.mem_map.mpr ⟨p, hp, rfl⟩)
    have bounded := Nat.le_trans hi tree.2.1
    simp [Kind.limit, label, lo, bounded]
  · exact ⟨⟨(List.mergeSort_of_pairwise (order.imp fun h => decide_eq_true h)).symm,
      List.all_eq_true.mpr fun n _ => decide_eq_true (byte tree size n)⟩, eq⟩

/-- info: 'Kotsubu.Spec.Jpeg.Reserve.another' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms another

/-- info: 'Kotsubu.Spec.Jpeg.Reserve.byte' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms byte

/-- info: 'Kotsubu.Spec.Jpeg.Reserve.last' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms last

/-- info: 'Kotsubu.Spec.Jpeg.Reserve.valid_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms valid_table

end Kotsubu.Spec.Jpeg.Reserve
