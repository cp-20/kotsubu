import Spec.WriterCounted

/-! # The tree for the lengths of codes

`CountLengths.run` is the C function count_lengths() in native/vp8l-writer.c. It joins the two lightest leaves or
nodes until one is left. Each inner node has at most two others below it that are inner nodes, too, and they come
before it. So the numbers of nodes at each depth are those of a tree, and `CountLeaves.complete` holds. -/

namespace Kotsubu.Spec.Writer.Followed

/-- The sum of f(0) to f(n - 1) -/
def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo f n + f n

theorem sumTo_same {f g : Nat → Nat} {n : Nat} (h : ∀ j < n, f j = g j) : sumTo f n = sumTo g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumTo]; rw [ih fun j hj => h j (by omega), h n (by omega)]

theorem sumTo_small {f : Nat → Nat} {m n : Nat} (h : m ≤ n) : sumTo f m ≤ sumTo f n := by
  induction n with
  | zero => have : m = 0 := by omega
            subst this; exact Nat.le_refl _
  | succ n ih =>
    by_cases e : m = n + 1
    · subst e; exact Nat.le_refl _
    · have := ih (by omega); simp only [sumTo]; omega

theorem sumTo_has {f : Nat → Nat} {j n : Nat} (h : j < n) : f j ≤ sumTo f n := by
  have := sumTo_small (f := f) (show j + 1 ≤ n by omega)
  simp only [sumTo] at this; omega

theorem tally_same {f g : Nat → Nat} {x n : Nat} (h : ∀ j < n, f j = g j) : tally f x n = tally g x n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [tally]; rw [ih fun j hj => h j (by omega), h n (by omega)]

theorem tally_none {f : Nat → Nat} {x n : Nat} (h : ∀ j < n, f j ≠ x) : tally f x n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [tally]; rw [ih fun j hj => h j (by omega), ite_eq_right (h n (by omega))]

/-- If at most two of the first r numbers have each parent, those whose parents are all of the kind x are at most twice
    as many as there are parents of this kind. -/
theorem two_children {depth parent : Nat → Nat} {x y r m : Nat} (inside : ∀ j < r, parent j < m)
    (two : ∀ v, tally parent v r ≤ 2) (kind : ∀ j < r, depth j = y → depth (parent j) = x) :
    tally depth y r ≤ 2 * tally depth x m := by
  have a : ∀ r, (∀ j < r, parent j < m) → (∀ j < r, depth j = y → depth (parent j) = x) →
      tally depth y r ≤ sumTo (fun v => if depth v = x then tally parent v r else 0) m := by
    intro r
    induction r with
    | zero => intro _ _; exact Nat.zero_le _
    | succ r ih =>
      intro inside kind
      have before := ih (fun j hj => inside j (by omega)) (fun j hj => kind j (by omega))
      simp only [tally]
      have more : ∀ m, sumTo (fun v => if depth v = x then tally parent v r + (if parent r = v then 1 else 0) else 0) m =
          sumTo (fun v => if depth v = x then tally parent v r else 0) m + (if parent r < m ∧ depth (parent r) = x then 1 else 0) := by
        intro m
        induction m with
        | zero => simp [sumTo]
        | succ m ih =>
          simp only [sumTo, ih]
          by_cases e : parent r = m
          · subst e
            by_cases d : depth (parent r) = x <;> simp [d] <;> omega
          · by_cases l : parent r < m
            · simp only [e, l, show parent r < m + 1 by omega, true_and, ite_false]; split <;> split <;> omega
            · simp only [e, l, show ¬ parent r < m + 1 by omega, false_and, ite_false]; split <;> omega
      rw [more m]
      by_cases d : depth r = y
      · simp only [d, ite_true, inside r (by omega), kind r (by omega) d, and_self]; omega
      · simp only [d, ite_false]; omega
  have b : ∀ m, sumTo (fun v => if depth v = x then tally parent v r else 0) m ≤ 2 * tally depth x m := by
    intro m
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      have := two m
      simp only [sumTo, tally]; split <;> omega
  exact Nat.le_trans (a r inside kind) (b m)

/-- How many of the k numbers in front of `stop` are x -/
def last (z : Nat → Nat) (x stop : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => last z x stop k + if z (stop - (k + 1)) = x then 1 else 0

theorem last_all (z : Nat → Nat) (x stop : Nat) : ∀ k, k ≤ stop → tally z x (stop - k) + last z x stop k = tally z x stop := by
  intro k
  induction k with
  | zero => intro _; simp [last]
  | succ k ih =>
    intro h
    have := ih (by omega)
    rw [show stop - k = (stop - (k + 1)) + 1 by omega] at this
    simp only [tally, last] at this ⊢; omega

theorem last_same {f g : Nat → Nat} {x stop k : Nat} (hk : k ≤ stop) (h : ∀ j, stop - k ≤ j → j < stop → f j = g j) : last f x stop k = last g x stop k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [last]; rw [ih (by omega) fun j a b => h j (by omega) b, h (stop - (k + 1)) (by omega) (by omega)]

theorem below_total (z : Nat → Nat) (n k : Nat) : total (fun d => tally z d n) k + tally z 0 n = below z n (k + 1) := by
  induction k with
  | zero => simp [total, below]
  | succ k ih => simp only [total]; rw [below]; omega

namespace CountLengths

/-- The arguments of count_lengths(). All uses together fit into 32 bits, with one to spare for the end of the lists. -/
structure Fine (s : State) (most n : Nat) : Prop where
  limit : s.limit = most
  number : s.n = n
  limits : most = 7 ∨ most = 15
  two : 2 ≤ n
  many : n ≤ 1304
  fits : n ≤ 2 ^ most
  rooms : s.room = 32 ∨ s.room = 2048
  inside : (n : Int) ≤ s.room
  order : ∀ p < n, s.order p < n
  weight : sumTo (fun p => s.uses (s.order p)) n < 2 ^ 32 - 1

/-- `next` nodes are there. They come from `leaf` leaves and `node` of the nodes, and so many of both are `taken` for the next one. -/
structure Joined (a s : State) (leaves : Nat → Nat) (most n next leaf node taken : Nat) : Prop where
  sLimit : s.limit = most
  sNumber : s.n = n
  sRoot : s.root = (n : Int) - 2
  sNext : s.next = next
  sLeaf : s.leaf = leaf
  sNode : s.node = node
  sLeaves : ∀ j < n, s.leaves j = leaves j
  sLast : s.leaves n = 2 ^ 32 - 1
  sInner : ∀ j, s.inner j = 0
  some : leaf ≤ n
  before : node ≤ next
  pair : leaf + node = 2 * next + taken
  free : s.nodes next = 2 ^ 32 - 1
  /-- What is taken away from both lists is in the new nodes. -/
  weight : sumTo s.nodes next + s.sum = sumTo leaves leaf + sumTo s.nodes node
  parents : ∀ j < node, j < s.parent j ∧ s.parent j ≤ next
  two : ∀ v, tally s.parent v node ≤ 2
  now : tally s.parent next node ≤ taken

theorem take {a s : State} {leaves : Nat → Nat} {most n next leaf node taken fuel : Nat} (light : sumTo leaves n < 2 ^ 32 - 1)
    (many : n ≤ 1304) (h : Joined a s leaves most n next leaf node taken) (more : next + 2 ≤ n) (few : taken < 2) :
    ∃ leaf' node', Joined a (step3 fuel s) leaves most n next leaf' node' (taken + 1) ∧ (step3 fuel s).i = s.i + 1 := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, some, before, pair, free, weight, parents, two, now⟩ := h
  have e5 : s.leaf.toNat = leaf := by omega
  have e6 : s.node.toNat = node := by omega
  have p16 : (s.next % 2 ^ 16).toNat = next := by omega
  have below := sumTo_small (f := leaves) some
  have grow := sumTo_small (f := s.nodes) before
  -- The parents of all nodes that were taken before stay.
  have old : ∀ v, tally (fun j => if j = node then next else s.parent j) v node = tally s.parent v node :=
    fun v => tally_same fun j hj => by simp [show ¬ j = node by omega]
  by_cases b : s.nodes node < s.leaves leaf
  · -- A node is lighter.
    have less : node < next := by
      rcases Nat.lt_or_ge node next with h | h
      · exact h
      · have : node = next := by omega
        rw [this, free] at b
        by_cases q : leaf = n
        · rw [q, l8] at b; omega
        · have := sumTo_has (f := leaves) (show leaf < n by omega)
          rw [l7 leaf (by omega)] at b; omega
    have grow' := sumTo_small (f := s.nodes) (show node + 1 ≤ next by omega)
    simp only [sumTo] at grow'
    refine ⟨leaf, node + 1, ⟨l1, l2, l3, l4, ?_, ?_, l7, l8, l9, some, by omega, by omega, free, ?_, ?_, ?_, ?_⟩, rfl⟩
    · simp only [step3, e5, e6, b, decide_true]; simpa using l5
    · simp only [step3, e5, e6, b, decide_true]; simp [l6]
    · have : (step3 fuel s).sum = (s.sum + s.nodes node) % 2 ^ 32 := by simp [step3, e5, e6, b]
      rw [this]
      show sumTo s.nodes next + _ = sumTo leaves leaf + (sumTo s.nodes node + s.nodes node)
      omega
    · intro j hj
      simp only [step3, e6, p16]
      by_cases q : j = node
      · simp only [q, ite_true]; omega
      · simp only [q, ite_false]; exact parents j (by omega)
    · intro v
      simp only [step3, e6, p16, tally, old, ite_true]
      by_cases q : next = v
      · subst q; simp only [ite_true]; omega
      · simp only [q, ite_false]; exact two v
    · simp only [step3, e6, p16, tally, old, ite_true]; omega
  · -- A leaf is lighter, or as light.
    have less : leaf < n := by
      rcases Nat.lt_or_ge leaf n with h | h
      · exact h
      · have q : leaf = n := by omega
        rw [q, l8] at b
        by_cases r : node = next
        · omega
        · have h1 := sumTo_has (f := fun j => s.nodes (node + j)) (show 0 < next - node by omega)
          have h2 := sumTo_small (f := s.nodes) (show node + 1 ≤ next by omega)
          simp only [sumTo] at h2
          omega
    have below' := sumTo_small (f := leaves) (show leaf + 1 ≤ n by omega)
    simp only [sumTo] at below'
    refine ⟨leaf + 1, node, ⟨l1, l2, l3, l4, ?_, ?_, l7, l8, l9, by omega, before, by omega, free, ?_, ?_, ?_, ?_⟩, rfl⟩
    · simp only [step3, e5, e6, b, decide_false]; simp [l5]
    · simp only [step3, e5, e6, b, decide_false]; simp [l6]
    · have : (step3 fuel s).sum = (s.sum + s.leaves leaf) % 2 ^ 32 := by simp [step3, e5, e6, b]
      rw [this, l7 leaf less]
      show sumTo s.nodes next + _ = (sumTo leaves leaf + leaves leaf) + sumTo s.nodes node
      omega
    · intro j hj
      simp only [step3, e6, p16, show ¬ j = node by omega, ite_false]
      exact parents j hj
    · intro v
      simp only [step3, e6, p16, old]
      exact two v
    · simp only [step3, e6, p16, old]; omega

theorem join {a s : State} {leaves : Nat → Nat} {most n next leaf node fuel : Nat} (light : sumTo leaves n < 2 ^ 32 - 1)
    (many : n ≤ 1304) (enough : 2000 ≤ fuel) (h : Joined a { s with sum := 0 } leaves most n next leaf node 0) (more : next + 2 ≤ n) :
    ∃ leaf' node', Joined a { step2 fuel s with sum := 0 } leaves most n (next + 1) leaf' node' 0 ∧ node' ≤ next ∧ ∀ j < node', (step2 fuel s).parent j ≤ next := by
  have two := loop_keeps (more := more3) (step := step3 fuel)
    (fun t => ∃ leaf node taken : Nat, t.i = taken ∧ taken ≤ 2 ∧ Joined a t leaves most n next leaf node taken) (fun t => (2 - t.i).toNat) (by
      rintro t ⟨leaf, node, taken, hi, ht, h⟩ m
      simp only [more3, decide_eq_true_eq] at m
      obtain ⟨leaf', node', h', hi'⟩ := take (fuel := fuel) light many h more (by omega)
      exact ⟨⟨leaf', node', taken + 1, by omega, by omega, h'⟩, by omega⟩) fuel { s with sum := 0, i := 0 }
    ⟨leaf, node, 0, rfl, by omega, ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11, h.12, h.13, h.14, h.15, h.16, h.17⟩⟩ (by (try simp only); omega)
  simp only [step2]
  generalize loop fuel more3 (step3 fuel) _ = t at two ⊢
  obtain ⟨⟨leaf', node', taken, hi, ht, h⟩, stop⟩ := two
  simp only [more3, decide_eq_false_iff_not] at stop
  have tk : taken = 2 := by omega
  subst tk
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, some, before, pair, free, weight, parents, two, now⟩ := h
  have e4 : t.next.toNat = next := by omega
  have e4' : (t.next + 1).toNat = next + 1 := by omega
  refine ⟨leaf', node', ⟨l1, l2, l3, by (try simp only); omega, l5, l6, l7, l8, l9, some, by omega, by omega, by simp [e4'], ?_, ?_, two, ?_⟩, before, fun j hj => (parents j hj).2⟩
  · simp only [e4, e4']
    have same : ∀ k, k ≤ next → sumTo (fun j => if j = next + 1 then 4294967295 else if j = next then t.sum else t.nodes j) k = sumTo t.nodes k :=
      fun k hk => sumTo_same fun j hj => by simp [show ¬ j = next + 1 by omega, show ¬ j = next by omega]
    simp only [sumTo, same next (Nat.le_refl _), same node' before, show ¬ next = next + 1 by omega, ite_true, ite_false]
    omega
  · exact fun j hj => ⟨(parents j hj).1, Nat.le_succ_of_le (parents j hj).2⟩
  · exact Nat.le_of_eq (tally_none fun j hj => Nat.ne_of_lt (Nat.lt_succ_of_le (parents j hj).2))

/-- The depths of the last k nodes are known: one more than that of the parent, but not more than `most`. -/
structure Deep (s : State) (parent : Nat → Nat) (most n k : Nat) : Prop where
  sLimit : s.limit = most
  sNumber : s.n = n
  sParent : s.parent = parent
  now : s.i = (n : Int) - 2 - k
  some : 1 ≤ k
  most' : k + 1 ≤ n
  root : s.depth (n - 2) = 0
  depth : ∀ j, n - 1 - k ≤ j → j < n - 2 → s.depth j = min most (s.depth (parent j) + 1)
  inner : ∀ d, s.inner d = last s.depth d (n - 1) k

theorem last_bound (z : Nat → Nat) (x stop k : Nat) : last z x stop k ≤ k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => simp only [last]; split <;> omega

theorem deeper {s : State} {parent : Nat → Nat} {most n k fuel : Nat} (limits : most = 7 ∨ most = 15) (many : n ≤ 1304)
    (parents : ∀ j < n - 2, j < parent j ∧ parent j ≤ n - 2) (h : Deep s parent most n k) (more : k + 2 ≤ n) : Deep (step4 fuel s) parent most n (k + 1) := by
  obtain ⟨l1, l2, l3, now, some, most', root, depth, inner⟩ := h
  have e : s.i.toNat = n - 2 - k := by omega
  have p := parents (n - 2 - k) (by omega)
  have t : (Int.tmod (((s.parent s.i.toNat) : Nat) : Int) 2048).toNat = parent (n - 2 - k) := by
    rw [e, l3, Int.tmod_eq_emod_of_nonneg (by omega)]; omega
  have value : (((if (decide (((((s.depth (parent (n - 2 - k))) : Nat) : Int) + 1) < s.limit)) then ((((s.depth (parent (n - 2 - k))) : Nat) : Int) + 1) else s.limit) : Int) % 2 ^ 8).toNat
      = min most (s.depth (parent (n - 2 - k)) + 1) := by
    rw [l1]
    by_cases q : s.depth (parent (n - 2 - k)) + 1 < most
    · simp only [show ((s.depth (parent (n - 2 - k)) : Nat) : Int) + 1 < most by omega, decide_true, ite_true]; omega
    · simp only [show ¬ ((s.depth (parent (n - 2 - k)) : Nat) : Int) + 1 < most by omega, decide_false, Bool.false_eq_true, ite_false]; omega
  have new : (step4 fuel s).depth = fun j => if j = n - 2 - k then min most (s.depth (parent (n - 2 - k)) + 1) else s.depth j := by
    funext j
    simp only [step4, t, value]
    rw [e]
  refine ⟨l1, l2, l3, by simp only [step4]; omega, by omega, by omega, ?_, ?_, ?_⟩
  · rw [new]; simp only [show ¬ n - 2 = n - 2 - k by omega, ite_false]; exact root
  · intro j hj hj'
    rw [new]
    have pj := parents j (by omega)
    simp only [show ¬ parent j = n - 2 - k by omega, ite_false]
    by_cases q : j = n - 2 - k
    · subst q; simp only [ite_true]
    · simp only [q, ite_false]; exact depth j (by omega) hj'
  · intro d
    have here : (step4 fuel s).depth (n - 2 - k) = min most (s.depth (parent (n - 2 - k)) + 1) := by rw [new]; simp
    have old : last (step4 fuel s).depth d (n - 1) k = last s.depth d (n - 1) k :=
      last_same (by omega) fun j a b => by rw [new]; simp [show ¬ j = n - 2 - k by omega]
    have b := last_bound s.depth d (n - 1) k
    have i := inner d
    simp only [last, old, show n - 1 - (k + 1) = n - 2 - k by omega, here]
    have up : (step4 fuel s).inner d = if d = min most (s.depth (parent (n - 2 - k)) + 1) then (s.inner (min most (s.depth (parent (n - 2 - k)) + 1)) + 1) % 2 ^ 32 else s.inner d := by
      simp only [step4, t, value, ite_true]
    rw [up]
    by_cases q : d = min most (s.depth (parent (n - 2 - k)) + 1)
    · rw [← q]; simp only [ite_true]; omega
    · simp only [q, Ne.symm q, ite_false]; omega

theorem complete_from {a : State} {most n fuel : Nat} (fine : Fine a most n) (enough : 2000 ≤ fuel) (leaves0 : a.leaves = unknown "count_lengths.leaves")
    (nodes0 : a.nodes = unknown "count_lengths.nodes") (parent0 : a.parent = unknown "count_lengths.parent") (depth0 : a.depth = unknown "count_lengths.depth") :
    Complete (run fuel a).counts most n := by
  obtain ⟨lim, num, limits, two, many, fits, rooms, inside, order, weight⟩ := fine
  -- The leaves are the uses in their order.
  have one := loop_keeps (more := more1) (step := step1 fuel)
    (fun s => ∃ k : Nat, s.i = k ∧ k ≤ n ∧ s = { a with inner := fun _ => 0, root := a.n - 2, i := s.i, leaves := s.leaves } ∧ ∀ j < k, s.leaves j = a.uses (a.order j)) (fun s => (n - s.i).toNat) (by
      rintro s ⟨k, hi, hk, same, h⟩ m
      have sn : s.n = a.n := by rw [same]
      have so : s.order = a.order := by rw [same]
      have su : s.uses = a.uses := by rw [same]
      have sr : s.room = a.room := by rw [same]
      simp only [more1, decide_eq_true_eq] at m
      have o := order k (by omega)
      have mask := masked (x := a.order k) rooms (by omega)
      refine ⟨⟨k + 1, by simp only [step1]; omega, by omega, by simp only [step1]; rw [same], ?_⟩, by simp only [step1]; omega⟩
      intro j hj
      simp only [step1, so, su, sr, show s.i.toNat = k by omega, mask]
      by_cases q : j = k
      · subst q; simp only [ite_true]
      · simp only [q, ite_false]; exact h j (by omega)) fuel { a with inner := fun _ => 0, root := a.n - 2, i := 0 }
    ⟨0, rfl, by omega, rfl, fun j hj => by omega⟩ (by (try simp only); omega)
  simp only [run, ← leaves0, ← nodes0, ← parent0, ← depth0]
  generalize loop fuel more1 (step1 fuel) _ = b at one ⊢
  obtain ⟨⟨k, hi, hk, same, leaves⟩, stop⟩ := one
  have bn : b.n = a.n := by rw [same]
  have bl : b.limit = a.limit := by rw [same]
  have br : b.root = a.n - 2 := by rw [same]
  have bi : b.inner = fun _ => 0 := by rw [same]
  simp only [more1, decide_eq_false_iff_not] at stop
  have ke : k = n := by omega
  subst ke
  have bk : b.n.toNat = k := by omega
  -- Join them.
  have start : Joined a { b with nodes := (fun j => if j = 0 then 4294967295 else b.nodes j), leaves := (fun j => if j = b.n.toNat then 4294967295 else b.leaves j), next := 0, leaf := 0, node := 0, sum := 0 }
      (fun p => a.uses (a.order p)) most k 0 0 0 0 := by
    refine ⟨by (try simp only); omega, by (try simp only); omega, by (try simp only); omega, rfl, rfl, rfl, ?_, by simp [bk], fun j => by simp only [bi], by omega, by omega, by omega, by simp,
      by simp [sumTo], fun j hj => by omega, fun v => by simp [tally], by simp [tally]⟩
    intro j hj
    simp only [bk, show ¬ j = k by omega, ite_false]; exact leaves j hj
  have tree := loop_keeps (more := more2) (step := step2 fuel)
    (fun s => ∃ next leaf node : Nat, Joined a { s with sum := 0 } (fun p => a.uses (a.order p)) most k next leaf node 0 ∧ next + 1 ≤ k ∧ (next = 0 ∨ node < next) ∧ ∀ j < node, s.parent j < next) (fun s => (s.root + 1 - s.next).toNat) (by
      rintro s ⟨next, leaf, node, h, some, before, _⟩ m
      simp only [more2, decide_eq_true_eq] at m
      have r := h.sRoot
      have x := h.sNext
      simp only at r x
      obtain ⟨leaf', node', h', before', low⟩ := join (fuel := fuel) weight many enough h (by omega)
      have r' := h'.sRoot
      have x' := h'.sNext
      simp only at r' x'
      exact ⟨⟨next + 1, leaf', node', h', by omega, by omega, fun j hj => by have := low j hj; omega⟩, by omega⟩) fuel
    { b with nodes := (fun j => if j = 0 then 4294967295 else b.nodes j), leaves := (fun j => if j = b.n.toNat then 4294967295 else b.leaves j), next := 0, leaf := 0, node := 0 }
    ⟨0, 0, 0, start, by omega, by omega, fun j hj => by omega⟩ (by (try simp only); omega)
  generalize hc : loop fuel more2 (step2 fuel) _ = c at tree
  obtain ⟨⟨next, leaf, node, h, some, before, low⟩, stop⟩ := tree
  simp only [more2, decide_eq_false_iff_not] at stop
  obtain ⟨l1, l2, l3, l4, -, -, -, -, l9, all, -, pair, -, -, parents, two', -⟩ := h
  simp only at l1 l2 l3 l4 l9 parents two'
  have ne : next = k - 1 := by omega
  have nd : node = k - 2 := by omega
  subst ne nd
  have parents' : ∀ j < k - 2, j < c.parent j ∧ c.parent j ≤ k - 2 := fun j hj => ⟨(parents j hj).1, by have := low j hj; omega⟩
  have rt : c.root.toNat = k - 2 := by omega
  -- Find how deep each node is.
  have first : Deep { c with depth := (fun j => if j = c.root.toNat then 0 else c.depth j), inner := (fun d => if d = 0 then 1 else c.inner d), i := c.root - 1 } c.parent most k 1 := by
    refine ⟨l1, l2, rfl, by (try simp only); omega, by omega, by omega, by simp [rt], fun j a b => by omega, ?_⟩
    intro d
    simp only [last, l9, show k - 1 - (0 + 1) = c.root.toNat by omega, ite_true]
    by_cases q : d = 0
    · subst q; simp
    · simp [q, Ne.symm q]
  have deep := loop_keeps (more := more4) (step := step4 fuel) (fun s => ∃ j, Deep s c.parent most k j) (fun s => (s.i + 1).toNat) (by
      rintro s ⟨j, h⟩ m
      simp only [more4, decide_eq_true_eq] at m
      have w := h.now
      have next := deeper (fuel := fuel) limits many parents' h (by omega)
      have w' := next.now
      exact ⟨⟨j + 1, next⟩, by omega⟩) fuel _ ⟨1, first⟩ (by (try simp only); omega)
  generalize hd : loop fuel more4 (step4 fuel) _ = d at deep
  obtain ⟨⟨m, h⟩, stop⟩ := deep
  simp only [more4, decide_eq_false_iff_not] at stop
  obtain ⟨d1, d2, d3, now, _, most', root, depth, inner⟩ := h
  have me : m = k - 1 := by omega
  subst me
  have all' : ∀ x, d.inner x = tally d.depth x (k - 1) := by
    intro x
    have := last_all d.depth x (k - 1) (k - 1) (Nat.le_refl _)
    rw [Nat.sub_self] at this
    rw [inner x]; simpa [tally] using this
  have depth' : ∀ j < k - 2, d.depth j = min most (d.depth (c.parent j) + 1) := fun j hj => depth j (by omega) hj
  have split : ∀ x, tally d.depth x (k - 1) = tally d.depth x (k - 2) + if 0 = x then 1 else 0 := by
    intro x
    rw [show k - 1 = (k - 2) + 1 by omega]
    simp only [tally, root]
  have none : tally d.depth 0 (k - 2) = 0 := tally_none fun j hj => by rw [depth' j hj]; omega
  have shape : Tree d.inner most k := by
    refine ⟨by rw [all', split, none]; simp, ?_, ?_⟩
    · intro x hx hm
      rw [all', all', split x]
      simp only [show ¬ 0 = x by omega, ite_false, Nat.add_zero]
      exact two_children (parent := c.parent) (fun j hj => by have := parents' j hj; omega) two' fun j hj q => by
        have := depth' j hj; omega
    · have t := below_total d.depth (k - 1) most
      have e : total (fun x => tally d.depth x (k - 1)) most = total d.inner most := total_same fun j _ _ => (all' j).symm
      have b := below_all (z := d.depth) (n := k - 1) (x := most + 1) (by
        intro j hj
        by_cases q : j = k - 2
        · subst q; omega
        · rw [depth' j (by omega)]; omega)
      rw [e, b, split, none] at t
      simp only [ite_true] at t
      omega
  have done := CountLeaves.complete (a := { d.countLeaves with inner := d.inner, n := d.n, limit := d.limit, counts := d.counts }) (fuel := fuel)
    ⟨d1, d2, limits, two, many, fits, shape⟩ enough
  subst hd
  subst hc
  exact done

/-- **For any uses, the numbers are those of a complete code with one codeword for each symbol.** -/
theorem complete {a : State} {most n fuel : Nat} (fine : Fine a most n) (enough : 2000 ≤ fuel) : Complete (run fuel a).counts most n :=
  complete_from (a := { a with leaves := unknown "count_lengths.leaves", nodes := unknown "count_lengths.nodes", parent := unknown "count_lengths.parent", depth := unknown "count_lengths.depth" })
    ⟨fine.limit, fine.number, fine.limits, fine.two, fine.many, fine.fits, fine.rooms, fine.inside, fine.order, fine.weight⟩ enough rfl rfl rfl rfl

end CountLengths

end Kotsubu.Spec.Writer.Followed
