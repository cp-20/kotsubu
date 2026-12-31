import Spec.JpegHistogram
import Spec.JpegTreeBound

/-! # The reverse pass in find_depths

A leaf refers to its index in the sorted list. A parent refers
to its place in joined. The two arrays above record the parent
of each removed entry. Read their links back from the last join,
whose two children are at depth one. The bound on the height
keeps every byte addition and the saturation at 63 exact. -/

namespace Kotsubu.Spec.Jpeg.Parents
open TreeBound Histogram

inductive Node where
  | leaf (index weight : Nat)
  | join (index : Nat) (left right : Node)

def tree : Node → Branch
  | .leaf _ w => .leaf w
  | .join _ a b => .join (tree a) (tree b)

def indices : Node → List Nat
  | .leaf i _ => [i]
  | .join _ a b => indices a ++ indices b

structure Above where
  leaf : Nat → Nat
  pair : Nat → Nat

def linked (up : Above) (p : Nat) : Node → Prop
  | .leaf i _ => up.leaf i = p
  | .join i _ _ => i < p ∧ up.pair i = p

def links (up : Above) : Node → Prop
  | .leaf _ _ => True
  | .join i a b => linked up i a ∧ linked up i b ∧ links up a ∧ links up b

structure Reverse (up : Above) (depth : Nat → Nat) (last : Nat) : Prop where
  root : depth last = 1
  next : ∀ i, i < last → depth i = (depth (up.pair i) + 1) % 256

def row (up : Above) (depth : Nat → Nat) (i : Nat) := min (depth (up.leaf i)) 63

private theorem has_depth (t : Branch) : ∃ k, k ∈ depths t := by
  induction t with
  | leaf => exact ⟨0, List.mem_cons_self⟩
  | join a b left _ =>
    obtain ⟨k, member⟩ := left
    exact ⟨_, List.mem_map.mpr ⟨k, List.mem_append_left _ member, rfl⟩⟩

/-- For a node consumed by p, depth[p] already includes the
    edge to that node. Its other edges belong to its subtree. -/
theorem inherited {up depth last} (back : Reverse up depth last) (t : Node) (p : Nat)
    (index : p ≤ last) (edge : linked up p t) (parents : links up t)
    (small : ∀ k ∈ depths (tree t), depth p + k ≤ 63) :
    (indices t).map (row up depth) = (depths (tree t)).map (depth p + ·) := by
  induction t generalizing p with
  | leaf i w =>
    have fit := small 0 List.mem_cons_self
    change up.leaf i = p at edge
    simp [tree, depths, indices, row, edge, Nat.min_eq_left (show depth p ≤ 63 by omega)]
  | join i a b left right =>
    obtain ⟨lt, parent⟩ := edge
    obtain ⟨first, second, l, r⟩ := parents
    have before : i < last := Nat.lt_of_lt_of_le lt index
    have fit (k : Nat) (member : k ∈ depths (tree a) ++ depths (tree b)) : depth p + (k + 1) ≤ 63 :=
      small _ (List.mem_map.mpr ⟨k, member, rfl⟩)
    have step : depth i = depth p + 1 := by
      obtain ⟨k, hk⟩ := has_depth (tree a)
      have := fit k (List.mem_append_left _ hk)
      rw [back.next i before, parent, Nat.mod_eq_of_lt (by omega)]
    have child (k : Nat) (member : k ∈ depths (tree a) ++ depths (tree b)) : depth i + k ≤ 63 := by
      have := fit k member
      omega
    have al := left i (Nat.le_of_lt before) first l fun k h => child k (List.mem_append_left _ h)
    have br := right i (Nat.le_of_lt before) second r fun k h => child k (List.mem_append_right _ h)
    rw [indices, List.map_append, al, br, tree, depths, List.map_map, ← List.map_append]
    exact List.map_congr_left fun k _ => show depth i + k = depth p + (k + 1) by omega

theorem lengths {up depth last a b} (back : Reverse up depth last)
    (parents : links up (.join last a b))
    (complete : Balance.Tree (depths (.join (tree a) (tree b)))) :
    (indices (.join last a b)).map (row up depth) = depths (.join (tree a) (tree b)) := by
  obtain ⟨first, second, l, r⟩ := parents
  have fit (k : Nat) (member : k ∈ depths (tree a) ++ depths (tree b)) : depth last + k ≤ 63 := by
    have size := (complete.range (k + 1) (List.mem_map.mpr ⟨k, member, rfl⟩)).2
    rw [back.root]
    omega
  have al := inherited back a last (Nat.le_refl _) first l fun k h => fit k (List.mem_append_left _ h)
  have br := inherited back b last (Nat.le_refl _) second r fun k h => fit k (List.mem_append_right _ h)
  rw [indices, List.map_append, al, br, ← List.map_append, depths]
  exact List.map_congr_left fun k _ => show depth last + k = k + 1 by rw [back.root, Nat.add_comm]

inductive Count (whereTo : Nat → Nat) : List Nat → Rows → Prop where
  | zero : Count whereTo [] (fun _ => 0)
  | bump {xs i} {r s : Rows} : Count whereTo xs r →
      (∀ k, s k = (r k + mark k (whereTo i)) % 2 ^ 32) → Count whereTo (xs ++ [i]) s

theorem counted {whereTo xs r} (run : Count whereTo xs r) (few : xs.length ≤ 257) :
    records r (xs.map whereTo) := by
  induction run with
  | zero => intro k; simp
  | @bump xs i r s _ write ih =>
    simp only [List.length_append, List.length_singleton] at few
    intro k
    have small : (xs.map whereTo).count k ≤ xs.length := by
      have bound : (xs.map whereTo).count k ≤ (xs.map whereTo).length := List.count_le_length
      simpa using bound
    have range : mark k (whereTo i) ≤ 1 := by unfold mark; split <;> omega
    rw [write, ih (by omega) k, Nat.mod_eq_of_lt (by omega), List.map_append, List.count_append]
    by_cases eq : whereTo i = k
    · simp [mark, eq]
    · simp [mark, eq]

theorem histogram_of_parents {up depth last a b n r}
    (back : Reverse up depth last) (parents : links up (.join last a b))
    (complete : Balance.Tree (depths (.join (tree a) (tree b))))
    (all : (indices (.join last a b)).Perm (List.range n)) (few : n ≤ 257)
    (run : Count (row up depth) (List.range n) r) :
    records r (depths (.join (tree a) (tree b))) := by
  have eq := lengths back parents complete
  have seen := counted run (by simpa using few)
  intro k
  rw [seen, ← eq, (all.map _).count_eq k]

/-- info: 'Kotsubu.Spec.Jpeg.Parents.inherited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms inherited

/-- info: 'Kotsubu.Spec.Jpeg.Parents.lengths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lengths

/-- info: 'Kotsubu.Spec.Jpeg.Parents.counted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms counted

/-- info: 'Kotsubu.Spec.Jpeg.Parents.histogram_of_parents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms histogram_of_parents

end Kotsubu.Spec.Jpeg.Parents
