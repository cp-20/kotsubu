import Spec.JpegTreeBound

/-! # The two queues that build JPEG codes

The leaf queue starts with the spare zero and the sorted weights.
The second queue contains the previous joins. Taking the smaller
front twice is enough: every new join can be appended at the back.
Preserve the total weight, the number of original leaves and the
child bounds that keep all depths in range. -/

namespace Kotsubu.Spec.Jpeg.Queues
open TreeBound

structure Fronts where
  leaves : List Branch
  pairs : List Branch

def all (q : Fronts) := q.leaves ++ q.pairs

def append (q : Fronts) (p : Branch) := { q with pairs := q.pairs ++ [p] }

def sum (f : Branch → Nat) (xs : List Branch) := (xs.map f).sum

def zero (t : Branch) : Nat := if mass t = 0 then 1 else 0

def size (t : Branch) := (depths t).length

def byMass (a b : Branch) := mass a ≤ mass b

def sorted (q : Fronts) := q.leaves.Pairwise byMass ∧ q.pairs.Pairwise byMass

structure Good (q : Fronts) : Prop where
  order : sorted q
  placed : ∀ a ∈ q.pairs, mass a ≤ 2 * child a
  single : sum zero (all q) ≤ 1
  nested : ∀ a ∈ all q, Ordered a
  fronts : ∀ a ∈ all q, ∀ b ∈ all q, child a ≤ mass b

/-- If both fronts have the same weight the C comparison takes
    the leaf. A previous join must be strictly lighter to win. -/
inductive Take : Fronts → Branch → Fronts → Prop where
  | leaf {a xs ys} : (∀ b bs, ys = b :: bs → mass a ≤ mass b) →
      Take ⟨a :: xs, ys⟩ a ⟨xs, ys⟩
  | pair {b xs ys} : (∀ a as', xs = a :: as' → mass b < mass a) →
      Take ⟨xs, b :: ys⟩ b ⟨xs, ys⟩

theorem ties {a b xs ys pick rest} (eq : mass a = mass b)
    (step : Take ⟨a :: xs, b :: ys⟩ pick rest) : pick = a ∧ rest = ⟨xs, b :: ys⟩ := by
  cases step with
  | leaf => exact ⟨rfl, rfl⟩
  | pair first =>
    have := first a xs rfl
    omega

private theorem heads {xs : List Branch} (a : Branch) (order : xs.Pairwise byMass)
    (first : ∀ b bs, xs = b :: bs → mass a ≤ mass b) : ∀ b ∈ xs, mass a ≤ mass b := by
  cases xs with
  | nil => simp
  | cons x xs =>
    intro b hb
    have small := first x xs rfl
    rcases List.mem_cons.mp hb with rfl | member
    · exact small
    · exact Nat.le_trans small ((List.pairwise_cons.mp order).1 _ member)

theorem taken {q a r} (order : sorted q) (step : Take q a r) :
    sorted r ∧ (all q).Perm (a :: all r) ∧ (∀ b ∈ all r, mass a ≤ mass b) ∧
    ∀ b ∈ r.pairs, b ∈ q.pairs := by
  cases step with
  | @leaf a xs ys front =>
    obtain ⟨less, next⟩ := List.pairwise_cons.mp order.1
    refine ⟨⟨next, order.2⟩, List.Perm.refl _, ?_, fun _ h => h⟩
    intro b hb
    rcases List.mem_append.mp hb with h | h
    · exact less b h
    · exact heads _ order.2 front b h
  | @pair b xs ys front =>
    obtain ⟨less, next⟩ := List.pairwise_cons.mp order.2
    refine ⟨⟨order.1, next⟩, List.perm_middle, ?_, fun _ h => List.mem_cons_of_mem _ h⟩
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact heads _ order.1 (fun x rest eq => Nat.le_of_lt (front x rest eq)) a h
    · exact less a h

private theorem permuted {xs ys} (p : List.Perm xs ys) (f : Branch → Nat) : sum f xs = sum f ys := by
  induction p with
  | nil => rfl
  | cons _ _ ih => unfold sum at ih ⊢; simp only [List.map_cons, List.sum_cons, ih]
  | swap a b xs => simp [sum, Nat.add_left_comm]
  | trans _ _ a b => exact a.trans b

private theorem plus (q : Fronts) (a : Branch) : all (append q a) = all q ++ [a] := by
  simp [all, append]

/-- Two consecutive removals and a single insertion agree with
    adding one parent to the tree. -/
theorem combined {q r s a b} (good : Good q) (one : Take q a r) (two : Take r b s) :
    Good (append s (.join a b)) ∧
    sum mass (all (append s (.join a b))) = sum mass (all q) ∧
    sum size (all (append s (.join a b))) = sum size (all q) ∧
    (all (append s (.join a b))).length + 1 = (all q).length := by
  obtain ⟨right, first, le, old⟩ := taken good.order one
  obtain ⟨tail, second, next, prior⟩ := taken right two
  have both := first.trans (List.Perm.cons a second)
  have aa := both.mem_iff.mpr (List.mem_cons_self)
  have bb := both.mem_iff.mpr (List.mem_cons_of_mem _ List.mem_cons_self)
  have before (t) (member : t ∈ all s) := both.mem_iff.mpr
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ member))
  have less := le b (second.mem_iff.mpr List.mem_cons_self)
  have atMost (t) (member : t ∈ all s) : mass a ≤ mass t := Nat.le_trans less (next t member)
  have spare := good.single
  rw [permuted both] at spare
  change zero a + (zero b + sum zero (all s)) ≤ 1 at spare
  have positive : 0 < mass a + mass b := by
    unfold zero at spare
    split at spare <;> split at spare <;> omega
  have valid := Ordered.join (good.nested _ aa) (good.nested _ bb)
    (good.fronts _ aa _ bb) (good.fronts _ bb _ aa) positive
  have room (p) (member : p ∈ s.pairs) : mass p ≤ mass (.join a b) := by
    have joined := old p (prior p member)
    have above := good.placed _ joined
    have smaller := good.fronts p (List.mem_append_right _ joined) a aa
    rw [mass]
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · refine ⟨tail.1, List.pairwise_append.mpr ⟨tail.2, by simp, ?_⟩⟩
      intro x hx y hy
      obtain rfl := List.mem_singleton.mp hy
      exact room x hx
    · intro x member
      rcases List.mem_append.mp member with h | h
      · exact good.placed x (old x (prior x h))
      · obtain rfl := List.mem_singleton.mp h
        rw [mass, child]
        omega
    · rw [plus]
      have nz : zero (.join a b) = 0 := by
        unfold zero
        rw [mass]
        split <;> omega
      have eq : sum zero (all s ++ [.join a b]) = sum zero (all s) := by simp [sum, nz]
      rw [eq]
      omega
    · intro x member
      rw [plus] at member
      rcases List.mem_append.mp member with h | h
      · exact good.nested _ (before x h)
      · obtain rfl := List.mem_singleton.mp h
        exact valid
    · intro x hx y hy
      rw [plus] at hx hy
      simp only [List.mem_append, List.mem_singleton] at hx hy
      rcases hx with xs | rfl <;> rcases hy with ys | rfl
      · exact good.fronts _ (before _ xs) _ (before _ ys)
      · have := good.fronts _ (before _ xs) _ aa
        rw [mass]
        omega
      · exact Nat.max_le.mpr ⟨atMost _ ys, next _ ys⟩
      · rw [child, mass]
        omega
  · rw [plus, permuted both]
    simp [sum, mass]
    omega
  · rw [plus, permuted both]
    simp [sum, size, depths]
    omega
  · rw [plus, both.length_eq]
    simp

def fromList (weights : List Nat) : Fronts :=
  ⟨(0 :: weights).map Branch.leaf, []⟩

theorem initial {weights : List Nat} (order : weights.Pairwise (· ≤ ·))
    (positive : ∀ w ∈ weights, 0 < w) :
    Good (fromList weights) ∧ sum mass (all (fromList weights)) = weights.sum ∧
    sum size (all (fromList weights)) = weights.length + 1 := by
  have once (ws : List Nat) (pos : ∀ w ∈ ws, 0 < w) :
      sum zero (ws.map Branch.leaf) = 0 ∧ sum size (ws.map Branch.leaf) = ws.length := by
    induction ws with
    | nil => simp [sum]
    | cons w ws ih =>
      obtain ⟨none, count⟩ := ih (fun _ h => pos _ (List.mem_cons_of_mem _ h))
      have nz : zero (.leaf w) = 0 := by simp [zero, mass, Nat.ne_of_gt (pos w (by simp))]
      simp only [sum, List.map_cons, List.sum_cons, nz, List.length_cons] at none count ⊢
      rw [none, count]
      simp [size, depths, Nat.add_comm]
  obtain ⟨none, count⟩ := once weights positive
  have inputs : all (fromList weights) = .leaf 0 :: weights.map Branch.leaf := by simp [all, fromList]
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · refine ⟨?_, .nil⟩
      change ((0 :: weights).map Branch.leaf).Pairwise byMass
      rw [List.pairwise_map]
      exact List.pairwise_cons.mpr ⟨fun _ _ => Nat.zero_le _, order⟩
    · simp [fromList]
    · rw [inputs]
      change zero (.leaf 0) + sum zero (weights.map Branch.leaf) ≤ 1
      simp [none, zero, mass]
    · intro a h
      rw [inputs] at h
      rcases List.mem_cons.mp h with rfl | member
      · exact .leaf _
      · obtain ⟨w, _, rfl⟩ := List.mem_map.mp member
        exact .leaf _
    · intro a h b _
      rw [inputs] at h
      rcases List.mem_cons.mp h with rfl | member
      · exact Nat.zero_le _
      · obtain ⟨w, _, rfl⟩ := List.mem_map.mp member
        exact Nat.zero_le _
  · rw [inputs]
    simp [sum, Function.comp_def, mass]
  · rw [inputs]
    change 1 + sum size (weights.map Branch.leaf) = weights.length + 1
    rw [count, Nat.add_comm]

inductive Joined (start : Fronts) : Fronts → Prop where
  | same : Joined start start
  | step {q r s a b} : Joined start q → Take q a r → Take r b s → Joined start (append s (.join a b))

theorem preserved {start stop} (good : Good start) (run : Joined start stop) :
    Good stop ∧ sum mass (all stop) = sum mass (all start) ∧
    sum size (all stop) = sum size (all start) := by
  induction run with
  | same => exact ⟨good, rfl, rfl⟩
  | step _ one two ih =>
    obtain ⟨old, weight, leaves⟩ := ih
    obtain ⟨new, weight', leaves', _⟩ := combined old one two
    exact ⟨new, weight'.trans weight, leaves'.trans leaves⟩

theorem in_range {weights : List Nat} {stop} (order : weights.Pairwise (· ≤ ·))
    (positive : ∀ w ∈ weights, 0 < w) (small : weights.sum < 2 ^ 32)
    (run : Joined (fromList weights) stop) (t : Branch) (member : t ∈ all stop) :
    mass t < 2 ^ 32 := by
  obtain ⟨good, total, _⟩ := initial order positive
  have same := (preserved good run).2.1.trans total
  obtain ⟨left, right, eq⟩ := List.append_of_mem member
  rw [eq] at same
  simp only [sum, List.map_append, List.sum_append, List.map_cons, List.sum_cons] at same
  omega

theorem complete {weights : List Nat} {a b} (order : weights.Pairwise (· ≤ ·))
    (positive : ∀ w ∈ weights, 0 < w) (small : weights.sum < 2 ^ 32)
    (few : weights.length ≤ 256) (run : Joined (fromList weights) ⟨[], [.join a b]⟩) :
    Balance.Tree (depths (.join a b)) := by
  obtain ⟨good, _, n⟩ := initial order positive
  obtain ⟨endState, _, leaves⟩ := preserved good run
  have ordered := endState.nested (.join a b) (by simp [all])
  have count := leaves.trans n
  simp only [sum, all, List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.add_zero, size] at count
  exact histogram ordered (in_range order positive small run _ (by simp [all])) (by omega)

/-- info: 'Kotsubu.Spec.Jpeg.Queues.ties' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ties

/-- info: 'Kotsubu.Spec.Jpeg.Queues.taken' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms taken

/-- info: 'Kotsubu.Spec.Jpeg.Queues.combined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms combined

/-- info: 'Kotsubu.Spec.Jpeg.Queues.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms initial

/-- info: 'Kotsubu.Spec.Jpeg.Queues.preserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms preserved

/-- info: 'Kotsubu.Spec.Jpeg.Queues.in_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms in_range

/-- info: 'Kotsubu.Spec.Jpeg.Queues.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms complete

end Kotsubu.Spec.Jpeg.Queues
