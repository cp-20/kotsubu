import Spec.WriterBits
import Spec.WriterHeaders
import Spec.WriterSpace

/-! # The canonical code in the tree of lossless WebP

A successful call to tree consumes exactly one subtree's worth of leaves.
The same leaves take up one interval in the linear numbering. At a fork we
cut the interval in half, giving one more bit to each child. -/

namespace Kotsubu.Spec.Writer

def entryPath : Entry → Nat × List Bool
  | (n, x, s) => (s, high n x)

private def walk (n x : Nat) : Vp8l.Code → List Entry
  | .symbol s => [(n, x, s)]
  | .next left right => walk (n + 1) (2*x) left ++ walk (n + 1) (2*x + 1) right

private theorem walk_paths (n x : Nat) (tree : Vp8l.Code) :
    (walk n x tree).map entryPath = (paths tree).map (fun (s, p) => (s, high n x ++ p)) := by
  induction tree generalizing n x with
  | symbol s => simp [walk, entryPath, paths]
  | next left right ihl ihr =>
    have zero : high (n + 1) (2*x) = high n x ++ [false] := by
      rw [high_succ, Nat.testBit_zero, show 2*x / 2 = x by omega, show 2*x % 2 = 0 by omega]
      rfl
    have one : high (n + 1) (2*x + 1) = high n x ++ [true] := by
      rw [high_succ, Nat.testBit_zero, show (2*x + 1) / 2 = x by omega,
        show (2*x + 1) % 2 = 1 by omega]
      rfl
    rw [walk, List.map_append, ihl, ihr, zero, one]
    simp [paths, Function.comp_def]

private def Consumes (levels depth : Nat) (xs : Leaves) : Prop :=
  ∃ t ys, Vp8l.tree levels depth xs = some (t, ys) ∧ ys.Sublist xs ∧
    mass 15 xs = 2 ^ levels + mass 15 ys ∧
    ∀ x, linear 15 (x * 2 ^ levels) xs =
      walk depth x t ++ linear 15 ((x + 1) * 2 ^ levels) ys

private theorem leaf (levels depth s : Nat) (xs : Leaves) (height : depth + levels = 15) :
    Consumes levels depth ((depth, s) :: xs) := by
  have h : 15 - depth = levels := by omega
  refine ⟨.symbol s, xs, by cases levels <;> simp [Vp8l.tree], .cons _ (.refl _),
    by rw [mass_cons, h], ?_⟩
  intro x
  simp only [linear, walk, h, Nat.mul_div_cancel _ (Nat.two_pow_pos _), Nat.succ_mul,
    List.cons_append, List.nil_append]

private theorem tree_consumes (levels depth : Nat) (xs : Leaves)
    (height : depth + levels = 15) (order : xs.Pairwise (fun p q => p.1 ≤ q.1))
    (bounds : ∀ p ∈ xs, depth ≤ p.1 ∧ p.1 ≤ 15) (enough : 2 ^ levels ≤ mass 15 xs) :
    Consumes levels depth xs := by
  induction levels generalizing depth xs with
  | zero =>
    cases xs with
    | nil => simp [mass] at enough
    | cons p xs =>
      obtain ⟨n, s⟩ := p
      have h : depth ≤ n ∧ n ≤ 15 := bounds (n, s) (by simp)
      have : n = depth := by omega
      subst n
      exact leaf _ _ _ _ height
  | succ levels ih =>
    cases xs with
    | nil => exact False.elim (Nat.not_lt_of_le enough (Nat.two_pow_pos _))
    | cons p xs =>
      obtain ⟨n, s⟩ := p
      by_cases same : n = depth
      · subst n
        exact leaf _ _ _ _ height
      have down : ∀ p ∈ (n, s) :: xs, depth + 1 ≤ p.1 ∧ p.1 ≤ 15 := by
        have h : depth ≤ n := (bounds (n, s) (by simp)).1
        intro p hp
        have le : n ≤ p.1 := by
          rcases List.mem_cons.mp hp with rfl | m
          · exact Nat.le_refl _
          · exact (List.pairwise_cons.mp order).1 _ m
        exact ⟨by omega, (bounds _ hp).2⟩
      have height' : depth + 1 + levels = 15 := by omega
      rw [Nat.pow_succ] at enough
      obtain ⟨left, mid, e₁, sub₁, used₁, codes₁⟩ :=
        ih (depth + 1) _ height' order down (by omega)
      obtain ⟨right, tail, e₂, sub₂, used₂, codes₂⟩ :=
        ih (depth + 1) mid height' (order.sublist sub₁)
          (fun p hp => down p (sub₁.subset hp)) (by omega)
      refine ⟨.next left right, tail, ?_, sub₂.trans sub₁, ?_, ?_⟩
      · simp [Vp8l.tree, same, e₁, e₂]
      · rw [Nat.pow_succ]
        omega
      · intro x
        have twice (v : Nat) : v * 2 ^ (levels + 1) = (2*v) * 2 ^ levels := by
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ levels), ← Nat.mul_assoc, Nat.mul_comm v]
        rw [twice, twice, codes₁, codes₂, walk, List.append_assoc,
          show 2 * (x + 1) = 2*x + 1 + 1 by omega]

private theorem tree_root (rs : List (List Nat)) (length : rs.length = 15)
    (full : mass 15 (labels 1 rs) = 2 ^ 15) :
    ∃ tree, Vp8l.tree 15 0 (labels 1 rs) = some (tree, []) ∧
      paths tree = (series 1 0 rs).map entryPath := by
  have bounds : ∀ p ∈ labels 1 rs, 0 ≤ p.1 ∧ p.1 ≤ 15 := by
    intro p hp
    have := labels_bounds _ _ _ hp
    omega
  obtain ⟨tree, tail, done, _, used, codes⟩ :=
    tree_consumes 15 0 _ rfl (labels_sorted ..) bounds (Nat.le_of_eq full.symm)
  have empty : tail = [] := by
    cases tail with
    | nil => rfl
    | cons p ps =>
      obtain ⟨d, s⟩ := p
      rw [mass_cons] at used
      have := Nat.two_pow_pos (15 - d)
      omega
  subst tail
  refine ⟨tree, done, ?_⟩
  have steps := codes 0
  simp only [Nat.zero_mul, linear, List.append_nil] at steps
  rw [← linear_series (width := 15) _ _ (by omega), Nat.zero_mul, steps, walk_paths]
  simp [high, Word.bits]

theorem webp_paths {size : Nat} {table : Table} (order : InOrder size table)
    (inside : ∀ p ∈ table, 1 ≤ p.2 ∧ p.2 ≤ 15)
    (many : table.length ≠ 1) (full : space 15 table = 2 ^ 15) :
    ∃ tree, Vp8l.codeOf (listed size table).toList = .ok tree ∧
      paths tree = (series 1 0 (rows table 1 15)).map entryPath := by
  obtain ⟨tree, done, eq⟩ := tree_root (rows table 1 15) (by simp) ((mass_rows inside).trans full)
  refine ⟨tree, ?_, eq⟩
  have ne : (labels 1 (rows table 1 15)).length ≠ 1 := by
    rw [← (labels_perm inside).length_eq, List.length_map]
    exact many
  unfold Vp8l.codeOf
  rw [webp_rows order]
  split
  · simp_all
  · rw [done]; rfl

end Kotsubu.Spec.Writer
