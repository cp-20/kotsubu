import Spec.JpegReserve

/-! # Moving leaves to shorten a JPEG code

Keep the number of leaves and the space they occupy. The sum of
the depths decreases even if the split takes place exactly two
levels above the pair. This covers every permissible choice in
the search for the next shorter length. -/

namespace Kotsubu.Spec.Jpeg.Balance
open Writer

def space63 (ds : List Nat) := (ds.map fun d => 2 ^ (63 - d)).sum

structure Tree (ds : List Nat) : Prop where
  few : ds.length ≤ 257
  range : ∀ d ∈ ds, 1 ≤ d ∧ d ≤ 63
  full : space63 ds = 2 ^ 63

def deepest (ds : List Nat) (i : Nat) := i ∈ ds ∧ ∀ k ∈ ds, k ≤ i

/-- Remove the two deepest siblings, join them at their parent,
    and use the freed place to split a shorter leaf. -/
inductive Change : List Nat → List Nat → Prop where
  | step {i j : Nat} {rest ds es : List Nat} :
      16 < i → 1 ≤ j → j + 1 < i →
      ds.Perm (i :: i :: j :: rest) → es.Perm ((i - 1) :: (j + 1) :: (j + 1) :: rest) →
      Change ds es

private theorem perm_sum {ds es : List Nat} (p : ds.Perm es) : ds.sum = es.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap i j ds => simp [Nat.add_left_comm]
  | trans _ _ left right => exact left.trans right

private theorem same {ds es} (p : List.Perm ds es) : space63 ds = space63 es :=
  perm_sum (p.map _)

theorem moved {ds es} (tree : Tree ds) (p : ds.Perm es) : Tree es :=
  ⟨p.length_eq ▸ tree.few, fun d h => tree.range d (p.mem_iff.mpr h), (same p).symm.trans tree.full⟩

theorem preserves {ds es} (tree : Tree ds) (c : Change ds es) :
    Tree es ∧ es.length = ds.length ∧ es.sum < ds.sum := by
  cases c with
  | @step i j rest ds es tall positive gap left right =>
    have input := moved tree left
    have top := (input.range i (by simp)).2
    have join : 2 ^ (63 - (i - 1)) = 2 ^ (63 - i) * 2 := by
      rw [show 63 - (i - 1) = 63 - i + 1 by omega, Nat.pow_succ]
    have split : 2 ^ (63 - j) = 2 ^ (63 - (j + 1)) * 2 := by
      rw [show 63 - j = 63 - (j + 1) + 1 by omega, Nat.pow_succ]
    have equal : es.length = ds.length := by rw [left.length_eq, right.length_eq]; simp
    refine ⟨?_, equal, ?_⟩
    · apply moved _ right.symm
      constructor
      · simpa using input.few
      · intro d member
        simp only [List.mem_cons] at member
        rcases member with rfl | rfl | rfl | h
        · omega
        · omega
        · omega
        · exact input.range d (by simp [h])
      · have full := input.full
        simp only [space63, List.map_cons, List.sum_cons] at full ⊢
        omega
    · rw [perm_sum left, perm_sum right]
      simp only [List.sum_cons]
      omega

/-- The deepest level cannot have a single remaining leaf. -/
theorem sibling {i rest} (tree : Tree (i :: rest)) (top : ∀ k ∈ rest, k ≤ i) :
    i ∈ rest := by
  obtain ⟨lo, hi⟩ := tree.range i (by simp)
  apply Classical.byContradiction
  intro absent
  have divides (xs : List Nat) (below : ∀ k ∈ xs, k < i) :
      2 ^ (64 - i) ∣ space63 xs := by
    induction xs with
    | nil => simp [space63]
    | cons k ks ih =>
      have less := below k (by simp)
      have head : 2 ^ (64 - i) ∣ 2 ^ (63 - k) := Nat.pow_dvd_pow _ (by omega)
      exact Nat.dvd_add head (ih fun _ h => below _ (List.mem_cons_of_mem _ h))
  have even := divides rest (by
    intro k h
    have := top k h
    have ne : k ≠ i := by rintro rfl; exact absent h
    omega)
  have whole : 2 ^ (64 - i) ∣ space63 rest + 2 ^ (63 - i) := by
    rw [Nat.add_comm, show 2 ^ (63 - i) + space63 rest = space63 (i :: rest) by rfl, tree.full]
    exact Nat.pow_dvd_pow _ (by omega)
  have short : 2 ^ (63 - i) < 2 ^ (64 - i) := Nat.pow_lt_pow_right (by decide) (by omega)
  exact Nat.not_le_of_lt short (Nat.le_of_dvd (Nat.two_pow_pos _) ((Nat.dvd_add_iff_right even).mpr whole))

private theorem shallow {i rest} (tree : Tree (i :: i :: rest)) (tall : 16 < i) :
    ∃ j ∈ rest, j + 1 < i := by
  apply Classical.byContradiction
  intro all
  have below : ∀ d ∈ i :: i :: rest, 16 ≤ d := by
    intro d h
    simp at h
    rcases h with rfl | present
    · omega
    · have : ¬d + 1 < i := fun lt => all ⟨d, present, lt⟩
      omega
  have bound (xs : List Nat) (long : ∀ d ∈ xs, 16 ≤ d) :
      space63 xs ≤ xs.length * 2 ^ 47 := by
    induction xs with
    | nil => simp [space63]
    | cons d ds ih =>
      have next := ih fun j hj => long _ (List.mem_cons_of_mem _ hj)
      have depth := long d (by simp)
      have unit : 2 ^ (63 - d) ≤ 2 ^ 47 := Nat.pow_le_pow_right (by decide) (by omega)
      change 2 ^ (63 - d) + space63 ds ≤ (ds.length + 1) * 2 ^ 47
      omega
  have full := bound _ below
  rw [tree.full] at full
  have few := tree.few
  omega

private theorem pull {d : Nat} {ds : List Nat} (mem : d ∈ ds) :
    ∃ rest, ds.Perm (d :: rest) := by
  obtain ⟨left, right, rfl⟩ := List.append_of_mem mem
  exact ⟨_, List.perm_middle⟩

theorem available {ds i} (tree : Tree ds) (top : deepest ds i) (tall : 16 < i) :
    ∃ es, Change ds es := by
  obtain ⟨one, first⟩ := pull top.1
  have above (k) (member : k ∈ one) : k ≤ i :=
    top.2 k (first.mem_iff.mpr (List.mem_cons_of_mem _ member))
  obtain ⟨two, second⟩ := pull (sibling (moved tree first) above)
  have both := first.trans (List.Perm.cons i second)
  have input := moved tree both
  obtain ⟨j, member, gap⟩ := shallow input tall
  obtain ⟨rest, third⟩ := pull member
  have present := (input.range j (by simp [member])).1
  exact ⟨_, .step tall present gap (both.trans (List.Perm.cons i (List.Perm.cons i third))) (List.Perm.refl _)⟩

inductive Changes : List Nat → List Nat → Prop where
  | same (ds) : Changes ds ds
  | more {ds es fs} : Change ds es → Changes es fs → Changes ds fs

theorem retained {ds es} (tree : Tree ds) (steps : Changes ds es) :
    Tree es ∧ es.length = ds.length := by
  induction steps with
  | same => exact ⟨tree, rfl⟩
  | more change _ ih =>
    obtain ⟨mid, count, _⟩ := preserves tree change
    obtain ⟨out, n⟩ := ih mid
    exact ⟨out, n.trans count⟩

private theorem highest (ds : List Nat) : ds = [] ∨ ∃ i, deepest ds i := by
  induction ds with
  | nil => exact .inl rfl
  | cons d ds ih =>
    right
    rcases ih with rfl | ⟨i, mem, top⟩
    · exact ⟨d, by simp [deepest]⟩
    · by_cases high : i ≤ d
      · exact ⟨d, List.mem_cons_self, fun k hk => by
          rcases List.mem_cons.mp hk with rfl | h
          · exact Nat.le_refl _
          · exact Nat.le_trans (top k h) high⟩
      · refine ⟨i, List.mem_cons_of_mem _ mem, ?_⟩
        intro k hk
        rcases List.mem_cons.mp hk with rfl | h
        · omega
        · exact top k h

theorem finishes {ds} (tree : Tree ds) :
    ∃ es, Changes ds es ∧ ∀ k ∈ es, k ≤ 16 := by
  rcases highest ds with rfl | ⟨i, top⟩
  · exact ⟨[], .same _, by simp⟩
  by_cases tall : 16 < i
  · obtain ⟨es, step⟩ := available tree top tall
    obtain ⟨next, _, less⟩ := preserves tree step
    obtain ⟨out, rest, short⟩ := finishes next
    exact ⟨out, .more step rest, short⟩
  · exact ⟨_, .same _, fun k h => Nat.le_trans (top.2 k h) (by omega)⟩
termination_by ds.sum

/-- Translate the space equation at depth 63 into the one used
    at the DHT segment after removing the spare code. -/
theorem shortened {ds t d} (tree : Tree ds) (steps : Changes ds (d :: t))
    (top : ∀ k ∈ t, k ≤ d) (small : d ≤ 16) : Reserve.complete t d ∧ t.length + 1 = ds.length := by
  obtain ⟨result, count⟩ := retained tree steps
  have scale (xs : List Nat) (short : ∀ k ∈ xs, k ≤ 16) :
      space63 xs = Reserve.units xs * 2 ^ 47 := by
    induction xs with
    | nil => simp [space63, Reserve.units]
    | cons k ks ih =>
      have size := short k (by simp)
      have tail := ih fun _ h => short _ (List.mem_cons_of_mem _ h)
      change 2 ^ (63 - k) + space63 ks = (2 ^ (16 - k) + Reserve.units ks) * 2 ^ 47
      rw [tail, show 63 - k = 16 - k + 47 by omega, Nat.pow_add, Nat.add_mul]
  have full := result.full
  rw [scale _ (by
    intro k hk
    rcases List.mem_cons.mp hk with rfl | h
    · exact small
    · exact Nat.le_trans (top _ h) small)] at full
  change (2 ^ (16 - d) + Reserve.units t) * 2 ^ 47 = 2 ^ 63 at full
  refine ⟨⟨(result.range d (by simp)).1, small, ?_, ?_⟩, count⟩
  · exact fun k hk => ⟨(result.range k (List.mem_cons_of_mem _ hk)).1, top _ hk⟩
  · omega

/-- info: 'Kotsubu.Spec.Jpeg.Balance.moved' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms moved

/-- info: 'Kotsubu.Spec.Jpeg.Balance.preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms preserves

/-- info: 'Kotsubu.Spec.Jpeg.Balance.sibling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sibling

/-- info: 'Kotsubu.Spec.Jpeg.Balance.available' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms available

/-- info: 'Kotsubu.Spec.Jpeg.Balance.retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms retained

/-- info: 'Kotsubu.Spec.Jpeg.Balance.finishes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms finishes

/-- info: 'Kotsubu.Spec.Jpeg.Balance.shortened' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms shortened

end Kotsubu.Spec.Jpeg.Balance
