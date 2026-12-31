import Spec.JpegParents
import Spec.JpegQueues

/-! # From the indexed JPEG queues to the reverse pass

At each removal the C code compares a weight from list with
a 32-bit entry of joined. Track the identity of each entry,
where it points in above, and which original indices it covers.
A parent cannot wrap: inductively its children have exact weights,
so this step takes the same two fronts as the unbounded queues. -/

namespace Kotsubu.Spec.Jpeg.Joined
open Parents TreeBound

abbrev Sums := Nat → Nat

def value (sums : Sums) : Node → Nat
  | .leaf _ w => w
  | .join i _ _ => sums i

structure Queued where
  leaves : List Node
  pairs : List Node

def erase (q : Queued) : Queues.Fronts := ⟨q.leaves.map tree, q.pairs.map tree⟩

def contents (q : Queued) := q.leaves.flatMap indices ++ q.pairs.flatMap indices

def add (q : Queued) (t : Node) := { q with pairs := q.pairs ++ [t] }

def earlier (next : Nat) : Node → Prop
  | .leaf _ _ => True
  | .join i _ _ => i < next

def active (up : Above) (sums : Sums) (next : Nat) (t : Node) :=
  earlier next t ∧ links up t ∧ value sums t = mass (tree t)

def ready (up : Above) (sums : Sums) (next : Nat) (q : Queued) :=
  (∀ a ∈ q.leaves, active up sums next a) ∧ ∀ a ∈ q.pairs, active up sums next a

inductive Pick (up : Above) (sums : Sums) (i : Nat) : Queued → Node → Queued → Prop where
  | leaf {k w xs ys} : up.leaf k = i →
      (∀ b bs, ys = b :: bs → w ≤ value sums b) →
      Pick up sums i ⟨.leaf k w :: xs, ys⟩ (.leaf k w) ⟨xs, ys⟩
  | pair {j a b xs ys} : up.pair j = i →
      (∀ x rest, xs = x :: rest → sums j < value sums x) →
      Pick up sums i ⟨xs, .join j a b :: ys⟩ (.join j a b) ⟨xs, ys⟩

private theorem head {xs : List Node} {b bs} (h : xs.map tree = b :: bs) :
    ∃ x more, xs = x :: more ∧ tree x = b := by
  cases xs with
  | nil => simp at h
  | cons a xs => exact ⟨a, xs, rfl, (List.cons.inj h).1⟩

theorem picked {up sums i q a r} (ok : ready up sums i q) (step : Pick up sums i q a r) :
    Queues.Take (erase q) (tree a) (erase r) ∧
    linked up i a ∧ links up a ∧ value sums a = mass (tree a) ∧
    ready up sums i r ∧ (contents q).Perm (indices a ++ contents r) := by
  cases step with
  | @leaf k w xs ys parent first =>
    obtain ⟨_, l, v⟩ := ok.1 _ List.mem_cons_self
    refine ⟨.leaf ?_, parent, l, v, ⟨fun _ h => ok.1 _ (List.mem_cons_of_mem _ h), ok.2⟩, ?_⟩
    · intro b bs eq
      obtain ⟨node, tail, front, rfl⟩ := head eq
      have take := first node tail front
      have saved := (ok.2 node (by rw [front]; simp)).2.2
      exact Nat.le_trans take (Nat.le_of_eq saved)
    · simp [contents, indices]
  | @pair j a b xs ys parent first =>
    obtain ⟨past, l, v⟩ := ok.2 _ List.mem_cons_self
    refine ⟨.pair ?_, ⟨past, parent⟩, l, v, ⟨ok.1, fun _ h => ok.2 _ (List.mem_cons_of_mem _ h)⟩, ?_⟩
    · intro c cs eq
      obtain ⟨node, tail, front, rfl⟩ := head eq
      have take := first node tail front
      have saved := (ok.1 node (by rw [front]; simp)).2.2
      exact Nat.lt_of_le_of_lt (Nat.le_of_eq v.symm) (Nat.lt_of_lt_of_le take (Nat.le_of_eq saved))
    · simp only [contents, List.flatMap_cons, ← List.append_assoc]
      exact List.perm_append_comm.append_right _

def indexed (start : Nat) : List Nat → List Node
  | [] => []
  | w :: ws => .leaf start w :: indexed (start + 1) ws

def start (weights : List Nat) : Queued := ⟨indexed 0 (0 :: weights), []⟩

theorem initial (up : Above) (sums : Sums) (weights : List Nat) :
    erase (start weights) = Queues.fromList weights ∧ ready up sums 0 (start weights) ∧
    contents (start weights) = List.range (weights.length + 1) := by
  have init (ws : List Nat) (n : Nat) :
      (indexed n ws).map tree = ws.map Branch.leaf ∧
      (∀ a ∈ indexed n ws, active up sums 0 a) ∧
      (indexed n ws).flatMap indices = List.range' n ws.length := by
    induction ws generalizing n with
    | nil => simp [indexed]
    | cons w ws ih =>
      obtain ⟨same, old, list⟩ := ih (n + 1)
      refine ⟨by simp [indexed, tree, same], ?_, ?_⟩
      · intro a h
        rcases List.mem_cons.mp h with rfl | mem
        · exact ⟨trivial, trivial, rfl⟩
        · exact old _ mem
      · simp [indexed, indices, list, List.range']
  obtain ⟨same, ok, list⟩ := init (0 :: weights) 0
  exact ⟨by simp [erase, start, Queues.fromList, same], ⟨ok, by simp [start]⟩,
    by simpa [contents, start, List.range_eq_range'] using list⟩

inductive Run (up : Above) (sums : Sums) (weights : List Nat) : Nat → Queued → Prop where
  | base : Run up sums weights 0 (start weights)
  | push {i q r s a b} : Run up sums weights i q → Pick up sums i q a r → Pick up sums i r b s →
      sums i = (value sums a + value sums b) % 2 ^ 32 →
      Run up sums weights (i + 1) (add s (.join i a b))

private theorem later {up sums i t} (h : active up sums i t) : active up sums (i + 1) t := by
  obtain ⟨old, valid, stored⟩ := h
  refine ⟨?_, valid, stored⟩
  cases t with
  | leaf => trivial
  | join => exact Nat.lt_succ_of_lt old

theorem preserved {up sums} {weights : List Nat} {i q} (sorted : weights.Pairwise (· ≤ ·))
    (positive : ∀ w ∈ weights, 0 < w) (low : weights.sum < 2 ^ 32)
    (run : Run up sums weights i q) :
    Queues.Joined (Queues.fromList weights) (erase q) ∧ ready up sums i q ∧
    (contents q).Perm (List.range (weights.length + 1)) := by
  induction run with
  | base =>
    obtain ⟨same, ok, names⟩ := initial up sums weights
    rw [same, names]
    exact ⟨.same, ok, .refl _⟩
  | @push i q r s a b _ pickA pickB write ih =>
    obtain ⟨formed, ok, position⟩ := ih
    obtain ⟨one, left, l, va, middle, first⟩ := picked ok pickA
    obtain ⟨two, right, r', vb, last, second⟩ := picked middle pickB
    have next := Queues.Joined.step formed one two
    have same : erase (add s (.join i a b)) =
        Queues.append (erase s) (.join (tree a) (tree b)) := by
      simp [erase, add, Queues.append, tree]
    have total : mass (.join (tree a) (tree b)) < 2 ^ 32 :=
      Queues.in_range sorted positive low next _ (by simp [Queues.all, Queues.append])
    rw [va, vb, Nat.mod_eq_of_lt (show mass (tree a) + mass (tree b) < 2 ^ 32 from total)] at write
    refine ⟨same.symm ▸ next, ⟨fun _ h => later (last.1 _ h), ?_⟩, ?_⟩
    · intro t h
      rcases List.mem_append.mp h with member | added
      · exact later (last.2 _ member)
      · obtain rfl := List.mem_singleton.mp added
        exact ⟨Nat.lt_succ_self _, ⟨left, right, l, r'⟩, write⟩
    · have prev := first.trans (second.append_left (indices a))
      have endOfQueue : contents (add s (.join i a b)) =
          contents s ++ (indices a ++ indices b) := by
        simp [contents, add, indices]
      rw [endOfQueue]
      apply List.perm_append_comm.trans
      rw [List.append_assoc]
      exact prev.symm.trans position

theorem agree {up sums} {weights : List Nat} {last a b depth rows}
    (sorted : weights.Pairwise (· ≤ ·)) (positive : ∀ w ∈ weights, 0 < w)
    (low : weights.sum < 2 ^ 32) (few : weights.length ≤ 256)
    (run : Run up sums weights (last + 1) ⟨[], [.join last a b]⟩)
    (back : Reverse up depth last)
    (bumps : Count (row up depth) (List.range (weights.length + 1)) rows) :
    Queues.Joined (Queues.fromList weights) ⟨[], [.join (tree a) (tree b)]⟩ ∧
    Histogram.records rows (depths (.join (tree a) (tree b))) := by
  obtain ⟨joined, ok, perm⟩ := preserved sorted positive low run
  have parents := (ok.2 _ List.mem_cons_self).2.1
  have covered : (indices (.join last a b)).Perm (List.range (weights.length + 1)) := by
    simpa [contents] using perm
  have complete := Queues.complete (a := tree a) (b := tree b) sorted positive low few joined
  exact ⟨joined, histogram_of_parents back parents complete covered (by omega) bumps⟩

/-- info: 'Kotsubu.Spec.Jpeg.Joined.picked' depends on axioms: [propext] -/
#guard_msgs in #print axioms picked

/-- info: 'Kotsubu.Spec.Jpeg.Joined.initial' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms initial

/-- info: 'Kotsubu.Spec.Jpeg.Joined.preserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms preserved

/-- info: 'Kotsubu.Spec.Jpeg.Joined.agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms agree

end Kotsubu.Spec.Jpeg.Joined
