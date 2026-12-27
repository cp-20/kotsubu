import Spec.WriterSorted

/-! # How many codes have each length

`CountLeaves.run` is the C function count_leaves() in native/vp8l-writer.c. It gets how many inner nodes of a tree
have each depth. The numbers of codes that it gives are those of a complete code, none is larger than their sum, and
the sum is right. This is also true if codes would be too long and it has to shorten them. -/

namespace Kotsubu.Spec.Writer.Followed

/-- The sum of the numbers 1 to k -/
def total (c : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => total c k + c (k + 1)

/-- How much of all codes with `most` bits begins with those of length 1 to k -/
def filled (c : Nat → Nat) (most : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => filled c most k + c (k + 1) * 2 ^ (most - (k + 1))

/-- Another number at one place -/
def changed (c : Nat → Nat) (at' v : Nat) : Nat → Nat := fun j => if j = at' then v else c j

theorem total_changed {c : Nat → Nat} {j v k : Nat} (h : 1 ≤ j) : total (changed c j v) k + (if j ≤ k then c j else 0) = total c k + (if j ≤ k then v else 0) := by
  induction k with
  | zero => simp [total, show ¬ j ≤ 0 by omega]
  | succ k ih =>
    simp only [total, changed] at ih ⊢
    by_cases e : k + 1 = j
    · subst e
      simp only [show ¬ k + 1 ≤ k by omega, Nat.le_refl, ite_true, ite_false] at ih ⊢; omega
    · by_cases l : j ≤ k
      · simp only [e, l, show j ≤ k + 1 by omega, ite_true, ite_false] at ih ⊢; omega
      · simp only [e, l, show ¬ j ≤ k + 1 by omega, ite_false] at ih ⊢; omega

theorem filled_changed {c : Nat → Nat} {j v k most : Nat} (h : 1 ≤ j) :
    filled (changed c j v) most k + (if j ≤ k then c j * 2 ^ (most - j) else 0) = filled c most k + (if j ≤ k then v * 2 ^ (most - j) else 0) := by
  induction k with
  | zero => simp [filled, show ¬ j ≤ 0 by omega]
  | succ k ih =>
    simp only [filled, changed] at ih ⊢
    by_cases e : k + 1 = j
    · subst e
      simp only [show ¬ k + 1 ≤ k by omega, Nat.le_refl, ite_true, ite_false] at ih ⊢; omega
    · by_cases l : j ≤ k
      · simp only [e, l, show j ≤ k + 1 by omega, ite_true, ite_false] at ih ⊢; omega
      · simp only [e, l, show ¬ j ≤ k + 1 by omega, ite_false] at ih ⊢; omega

theorem total_has {c : Nat → Nat} {j k : Nat} (h : 1 ≤ j) (hk : j ≤ k) : c j ≤ total c k := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [total]
    by_cases e : j = k + 1
    · subst e; omega
    · have := ih (by omega); omega

theorem total_same {c d : Nat → Nat} {k : Nat} (h : ∀ j, 1 ≤ j → j ≤ k → c j = d j) : total c k = total d k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [total]; rw [ih fun j a b => h j a (by omega), h (k + 1) (by omega) (Nat.le_refl _)]

theorem filled_same {c d : Nat → Nat} {most k : Nat} (h : ∀ j, 1 ≤ j → j ≤ k → c j = d j) : filled c most k = filled d most k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [filled]; rw [ih fun j a b => h j a (by omega), h (k + 1) (by omega) (Nat.le_refl _)]

/-- Only the longest codes are there. -/
theorem only_longest {c : Nat → Nat} {most k : Nat} (h : ∀ j, 1 ≤ j → j ≤ k → c j = 0) : total c k = 0 ∧ filled c most k = 0 := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    have a := ih fun j a b => h j a (by omega)
    have b := h (k + 1) (by omega) (Nat.le_refl _)
    simp only [total, filled, a, b, Nat.zero_mul, Nat.add_zero, and_self]

/-- What a complete code for n symbols has, with at most `most` bits -/
structure Complete (c : Nat → Nat) (most n : Nat) : Prop where
  sum : total c most = n
  full : filled c most most = 2 ^ most

/-- Inner nodes of a tree with n leaves: this many at each depth, and all deeper ones at the last one -/
structure Tree (inner : Nat → Nat) (most n : Nat) : Prop where
  root : inner 0 = 1
  twice : ∀ d, 1 ≤ d → d < most → inner d ≤ 2 * inner (d - 1)
  all : total inner most + 2 = n

/-- One code of the length i becomes a node, and one of the longest codes moves there. -/
theorem shorten_one {c : Nat → Nat} {most n i : Nat} (hi : 1 ≤ i) (less : i < most) (some : 1 ≤ c i) (long : 1 ≤ c most)
    (sum : total c most = n) :
    let a := changed c most (c most - 1)
    let b := changed a i (a i - 1)
    let d := changed b (i + 1) (b (i + 1) + 2)
    total d most = n ∧ filled d most most + 1 = filled c most most ∧ c most ≤ d most + 1 := by
  intro a b d
  have ai : a i = c i := by simp [a, changed, show ¬ i = most by omega]
  have t1 := total_changed (c := c) (j := most) (v := c most - 1) (k := most) (by omega)
  have t2 := total_changed (c := a) (j := i) (v := a i - 1) (k := most) hi
  have t3 := total_changed (c := b) (j := i + 1) (v := b (i + 1) + 2) (k := most) (by omega)
  have f1 := filled_changed (c := c) (j := most) (v := c most - 1) (k := most) (most := most) (by omega)
  have f2 := filled_changed (c := a) (j := i) (v := a i - 1) (k := most) (most := most) hi
  have f3 := filled_changed (c := b) (j := i + 1) (v := b (i + 1) + 2) (k := most) (most := most) (by omega)
  simp only [Nat.le_refl, show i ≤ most by omega, show i + 1 ≤ most by omega, ite_true] at t1 t2 t3 f1 f2 f3
  have w : 2 ^ (most - i) = 2 * 2 ^ (most - (i + 1)) := by
    rw [show most - i = (most - (i + 1)) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  obtain ⟨q, hq⟩ : ∃ q, c most = q + 1 := ⟨c most - 1, by omega⟩
  obtain ⟨r, hr⟩ : ∃ r, a i = r + 1 := ⟨a i - 1, by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · show total (changed b (i + 1) (b (i + 1) + 2)) most = n
    have : total b most = total (changed a i (a i - 1)) most := rfl
    have : total a most = total (changed c most (c most - 1)) most := rfl
    omega
  · show filled (changed b (i + 1) (b (i + 1) + 2)) most most + 1 = _
    have e1 : filled b most most = filled (changed a i (a i - 1)) most most := rfl
    have e2 : filled a most most = filled (changed c most (c most - 1)) most most := rfl
    rw [hq, Nat.sub_self, Nat.pow_zero, Nat.mul_one, Nat.mul_one, Nat.add_sub_cancel] at f1
    rw [hr, Nat.add_sub_cancel, w, Nat.add_mul] at f2
    rw [Nat.add_mul] at f3
    rw [hq, Nat.add_sub_cancel] at e2
    rw [hr, Nat.add_sub_cancel] at e1
    omega
  · by_cases e : most = i + 1
    · subst e; simp [d, b, a, changed]; omega
    · simp [d, b, a, changed, e, show ¬ most = i by omega]; omega

namespace CountLeaves

/-- The arguments of count_leaves() -/
structure Fine (s : State) (most n : Nat) : Prop where
  limit : s.limit = most
  number : s.n = n
  limits : most = 7 ∨ most = 15
  two : 2 ≤ n
  many : n ≤ 1304
  fits : n ≤ 2 ^ most
  tree : Tree s.inner most n

/-- The codes that end below nodes of depth 0 to k - 1, if there are k lengths so far -/
structure Set (a s : State) (most n k : Nat) : Prop where
  inner : s.inner = a.inner
  limit : s.limit = most
  number : s.n = n
  now : s.i = (k : Int) + 1
  less : k < most
  zero : s.counts 0 = 0
  left : s.left + total s.counts k = n
  sum : total s.counts k + 2 * a.inner k = total a.inner k + 2
  space : filled s.counts most k + a.inner k * 2 ^ (most - k) = 2 ^ most

theorem total_small {f : Nat → Nat} {j k : Nat} (h : j ≤ k) : total f j ≤ total f k := by
  induction k with
  | zero => have : j = 0 := by omega
            subst this; exact Nat.le_refl _
  | succ k ih =>
    by_cases e : j = k + 1
    · subst e; exact Nat.le_refl _
    · have := ih (by omega); simp only [total]; omega

theorem set_step {a s : State} {most n k fuel : Nat} (fine : Fine a most n) (h : Set a s most n k) (more : k + 1 < most) :
    Set a (step1 fuel s) most n (k + 1) := by
  obtain ⟨inner, limit, number, now, less, zero, left, sum, space⟩ := h
  have tw := fine.tree.twice (k + 1) (by omega) more
  simp only [Nat.add_sub_cancel] at tw
  have bound := total_small (f := a.inner) (show k ≤ most by omega)
  have bound' := total_small (f := a.inner) (show k + 1 ≤ most by omega)
  have all := fine.tree.all
  have many := fine.many
  have r := fine.tree.root
  have i1 : (s.i - 1).toNat = k := by omega
  have i2 : s.i.toNat = k + 1 := by omega
  have kbound : a.inner k ≤ 1304 := by
    by_cases z : k = 0
    · subst z; omega
    · have := total_has (c := a.inner) (show 1 ≤ k by omega) (Nat.le_refl k); omega
  have hereIs : ((((2 * (s.inner (s.i - 1).toNat)) % 2 ^ 32) + (2 ^ 32 - (s.inner s.i.toNat))) % 2 ^ 32) = 2 * a.inner k - a.inner (k + 1) := by
    rw [i1, i2, inner]; omega
  have e : (step1 fuel s).counts = changed s.counts (k + 1) (2 * a.inner k - a.inner (k + 1)) := by
    have h := hereIs
    rw [i2] at h
    funext j
    simp only [step1, SetCodes.run, i2, h, changed]
  have t0 : total (step1 fuel s).counts k = total s.counts k := total_same fun j _ hj => by rw [e]; simp [changed, show ¬ j = k + 1 by omega]
  have f0 : filled (step1 fuel s).counts most k = filled s.counts most k := filled_same fun j _ hj => by rw [e]; simp [changed, show ¬ j = k + 1 by omega]
  have last : (step1 fuel s).counts (k + 1) = 2 * a.inner k - a.inner (k + 1) := by rw [e]; simp [changed]
  have sum' : total (step1 fuel s).counts (k + 1) + 2 * a.inner (k + 1) = total a.inner (k + 1) + 2 := by
    simp only [total, t0, last]; omega
  refine ⟨inner, limit, number, ?_, more, ?_, ?_, sum', ?_⟩
  · simp only [step1]; omega
  · rw [e]; simpa [changed] using zero
  · have : (step1 fuel s).left = (s.left + (2 ^ 32 - (2 * a.inner k - a.inner (k + 1)))) % 2 ^ 32 := by simp only [step1, hereIs]
    rw [this]
    simp only [total, t0, last] at sum' ⊢
    omega
  · have w : 2 ^ (most - k) = 2 * 2 ^ (most - (k + 1)) := by
      rw [show most - k = (most - (k + 1)) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    simp only [filled, f0, last]
    rw [w, Nat.mul_left_comm, ← Nat.mul_assoc] at space
    rw [Nat.add_assoc, ← Nat.add_mul, Nat.sub_add_cancel tw]
    exact space

/-- While there is too little room, a longer code gives some of its place. -/
structure Short (a s : State) (most n : Nat) : Prop where
  limit : s.limit = most
  sum : total s.counts most = n
  zero : s.counts 0 = 0
  space : s.space = filled s.counts most most
  enough : 2 ^ most ≤ s.space
  long : s.space ≤ 2 ^ most + s.counts most

/-- The inner loop finds the longest code that can get longer. -/
theorem find {s : State} {most n : Nat} (limits : most = 7 ∨ most = 15) (fits : n ≤ 2 ^ most) (limit : s.limit = most)
    (sum : total s.counts most = n) (much : 2 ^ most < filled s.counts most most) (fuel : Nat) (enough : 100 ≤ fuel) :
    let t := loop fuel more4 (step4 fuel) { s with i := s.limit - 1 }
    t = { s with i := t.i } ∧ ∃ i : Nat, t.i = i ∧ 1 ≤ i ∧ i < most ∧ 1 ≤ s.counts i := by
  have h := loop_keeps (more := more4) (step := step4 fuel)
    (fun t => t = { s with i := t.i } ∧ 1 ≤ t.i ∧ t.i < most ∧ ∀ j : Nat, t.i < j → j < most → s.counts j = 0) (fun t => t.i.toNat) (by
      rintro t ⟨same, low, high, none⟩ more
      rw [same] at more
      simp only [more4, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', bne_eq_false_iff_eq] at more
      refine ⟨⟨by rw [same]; rfl, ?_, ?_, ?_⟩, ?_⟩
      · simp only [step4]; omega
      · simp only [step4]; omega
      · intro j hj hm
        simp only [step4] at hj
        by_cases e : (j : Int) = t.i
        · rw [show j = t.i.toNat by omega]; exact more.2
        · exact none j (by omega) hm
      · simp only [step4]; omega) fuel { s with i := s.limit - 1 }
    ⟨rfl, by (try simp only); omega, by (try simp only); omega, fun j hj hm => by (try simp only at hj); omega⟩ (by (try simp only); omega)
  intro t
  obtain ⟨⟨same, low, high, none⟩, stop⟩ : (t = { s with i := t.i } ∧ 1 ≤ t.i ∧ t.i < most ∧ ∀ j : Nat, t.i < j → j < most → s.counts j = 0) ∧ more4 t = false := h
  clear_value t
  refine ⟨same, t.i.toNat, by omega, by omega, by omega, ?_⟩
  apply Nat.pos_of_ne_zero
  intro z
  have stop' : more4 { s with i := t.i } = false := by rw [← same]; exact stop
  simp only [more4, Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false', bne_iff_ne, ne_eq] at stop'
  have one : t.i = 1 := by
    rcases stop' with h | h
    · omega
    · exact absurd z h
  obtain ⟨m, rfl⟩ : ∃ m, most = m + 1 := ⟨most - 1, by omega⟩
  have none' : ∀ j, 1 ≤ j → j ≤ m → s.counts j = 0 := by
    intro j hj hm
    by_cases e : j = 1
    · rw [e]; rw [one] at z; exact z
    · exact none j (by omega) (by omega)
  have := only_longest (most := m + 1) none'
  simp only [total, filled, this.1, this.2, Nat.sub_self, Nat.pow_zero, Nat.mul_one, Nat.zero_add] at sum much
  omega

theorem short_step {a s : State} {most n fuel : Nat} (limits : most = 7 ∨ most = 15) (many : n ≤ 1304) (fits : n ≤ 2 ^ most) (enough : 100 ≤ fuel)
    (h : Short a s most n) (more : 2 ^ most < s.space) : Short a (step3 fuel s) most n ∧ (step3 fuel s).space + 1 = s.space := by
  obtain ⟨limit, sum, zero, space, least, long⟩ := h
  have pow : 2 ^ most ≤ 32768 := by rcases limits with rfl | rfl <;> decide
  have found := find limits fits limit sum (by omega) fuel enough
  simp only at found
  obtain ⟨same, i, hi, low, high, some⟩ := found
  have big := total_has (c := s.counts) (show 1 ≤ most by omega) (Nat.le_refl most)
  have big' := total_has (c := s.counts) low (show i ≤ most by omega)
  have big'' := total_has (c := s.counts) (show 1 ≤ i + 1 by omega) (show i + 1 ≤ most by omega)
  have one := shorten_one low high some (by omega) sum
  simp only at one
  have counts : (step3 fuel s).counts = changed (changed (changed s.counts most (s.counts most - 1)) i (changed s.counts most (s.counts most - 1) i - 1)) (i + 1)
      (changed (changed s.counts most (s.counts most - 1)) i (changed s.counts most (s.counts most - 1) i - 1) (i + 1) + 2) := by
    simp only [step3]
    rw [same, hi]
    have l : s.limit.toNat = most := by omega
    have i1 : ((i : Int)).toNat = i := by omega
    have i2 : ((i : Int) + 1).toNat = i + 1 := by omega
    have m1 : ((-1 : Int) % 2 ^ 32).toNat = 2 ^ 32 - 1 := by decide
    have m2 : ((2 : Int) % 2 ^ 32).toNat = 2 := by decide
    funext j
    simp only [AddCodes.run, l, i1, i2, m1, m2, changed]
    by_cases e1 : j = i + 1
    · subst e1
      simp only [ite_true, show ¬ i + 1 = i by omega, ite_false]
      split <;> omega
    · simp only [e1, ite_false]
      by_cases e2 : j = i
      · subst e2
        simp only [ite_true, show ¬ j = most by omega, ite_false]; omega
      · simp only [e2, ite_false]
        split
        · omega
        · rfl
  have sp : (step3 fuel s).space = s.space - 1 := by
    simp only [step3]; rw [same]; simp only; omega
  have lim : (step3 fuel s).limit = s.limit := by simp only [step3]; rw [same]
  refine ⟨⟨by rw [lim, limit], by rw [counts]; exact one.1, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [counts]; simp only [changed, show ¬ 0 = i + 1 by omega, show ¬ 0 = i by omega, show ¬ 0 = most by omega, ite_false]; exact zero
  · rw [sp, counts]; omega
  · rw [sp]; omega
  · rw [sp, counts]; omega
  · rw [sp]; omega

/-- **The numbers are those of a complete code for n symbols.** None of them is larger than n (`total_has`). -/
theorem complete {a : State} {most n fuel : Nat} (fine : Fine a most n) (enough : 2000 ≤ fuel) : Complete (run fuel a).counts most n := by
  have limits := fine.limits
  have many := fine.many
  have all := fine.tree.all
  have ro := fine.tree.root
  have lim := fine.limit
  have num := fine.number
  have pow : 2 ^ most ≤ 32768 := by rcases limits with rfl | rfl <;> decide
  -- Each length gets its number.
  have start : Set a { a with left := (a.n % 2 ^ 32).toNat, counts := (fun j => if j = 0 then 0 else a.counts j), i := 1 } most n 0 :=
    ⟨rfl, lim, num, by simp, by omega, by simp, by simp only [total]; omega, by simp only [total]; omega, by simp [filled, ro]⟩
  have one := loop_keeps (more := more1) (step := step1 fuel) (fun s => ∃ k, Set a s most n k) (fun s => (s.limit - s.i).toNat) (by
      rintro s ⟨k, h⟩ m
      simp only [more1, decide_eq_true_eq] at m
      have l := h.limit
      have w := h.now
      have next := set_step (fuel := fuel) fine h (by omega)
      have l' := next.limit
      have w' := next.now
      exact ⟨⟨k + 1, next⟩, by omega⟩) fuel _ ⟨0, start⟩ (by (try simp only); omega)
  simp only [run]
  generalize loop fuel more1 (step1 fuel) _ = b at one ⊢
  obtain ⟨⟨k, h⟩, stop⟩ := one
  simp only [more1, decide_eq_false_iff_not] at stop
  obtain ⟨inner, limB, numB, now, less, zero, left, sum, space⟩ := h
  have ke : most = k + 1 := by omega
  have allK : total a.inner k + a.inner (k + 1) + 2 = n := by rw [ke] at all; exact all
  -- The longest one gets the rest.
  have setLast : (SetCodes.run fuel { b.setCodes with counts := b.counts, length := b.limit, n := b.left }).counts = changed b.counts most b.left := by
    funext j; simp only [SetCodes.run, changed, show b.limit.toNat = most by omega]
  have s1 : total (changed b.counts most b.left) most = n := by
    have e : total (changed b.counts most b.left) k = total b.counts k := total_same fun j _ hj => by simp [changed, show ¬ j = most by omega]
    rw [ke] at e ⊢
    simp only [total, e]; simp only [changed, ite_true]; omega
  have f1 : filled (changed b.counts most b.left) most most = 2 ^ most + a.inner most := by
    have e : filled (changed b.counts most b.left) most k = filled b.counts most k := filled_same fun j _ hj => by simp [changed, show ¬ j = most by omega]
    have w : 2 ^ (most - k) = 2 := by rw [show most - k = 1 by omega]
    rw [w] at space
    rw [ke] at e space ⊢
    simp only [filled, e, Nat.sub_self, Nat.pow_zero, Nat.mul_one]; simp only [changed, ite_true]; omega
  have z1 : changed b.counts most b.left 0 = 0 := by simp only [changed, show ¬ 0 = most by omega, ite_false]; exact zero
  -- Count how much place all of them take.
  have two := loop_keeps (more := more2) (step := step2 fuel)
    (fun s => s.counts = changed b.counts most b.left ∧ s.limit = most ∧ ∃ k : Nat, s.i = (k : Int) + 1 ∧ k ≤ most ∧ s.space = filled s.counts most k)
    (fun s => (s.limit + 1 - s.i).toNat) (by
      rintro s ⟨c, l, k, hi, hk, sp⟩ m
      simp only [more2, decide_eq_true_eq] at m
      have less : filled s.counts most (k + 1) ≤ filled s.counts most most := by
        have grow : ∀ d, k + 1 + d ≤ most → filled s.counts most (k + 1) ≤ filled s.counts most (k + 1 + d) := by
          intro d
          induction d with
          | zero => intro _; exact Nat.le_refl _
          | succ d ih =>
            intro h
            have := ih (by omega)
            show _ ≤ filled s.counts most (k + 1 + d) + _
            omega
        have := grow (most - (k + 1)) (by omega)
        rwa [show k + 1 + (most - (k + 1)) = most by omega] at this
      have inner := total_has (c := a.inner) (show 1 ≤ most by omega) (Nat.le_refl most)
      rw [c] at less
      refine ⟨⟨c, l, k + 1, by simp only [step2]; omega, by omega, ?_⟩, by simp only [step2]; omega⟩
      simp only [step2]
      have i1 : s.i.toNat = k + 1 := by omega
      have i2 : (s.limit - s.i).toNat = most - (k + 1) := by omega
      rw [i1, i2, Nat.shiftLeft_eq, sp, c]
      simp only [filled] at less ⊢
      omega) fuel
    { b with setCodes := SetCodes.run fuel { b.setCodes with counts := b.counts, length := b.limit, n := b.left }
             counts := (SetCodes.run fuel { b.setCodes with counts := b.counts, length := b.limit, n := b.left }).counts, space := 0, i := 1 }
    ⟨setLast, limB, 0, by simp, by omega, by simp [filled]⟩ (by (try simp only); omega)
  generalize loop fuel more2 (step2 fuel) _ = c at two ⊢
  obtain ⟨⟨cc, lc, k', hi, hk, sp⟩, stop⟩ := two
  simp only [more2, decide_eq_false_iff_not] at stop
  have k'e : k' = most := by omega
  subst k'e
  -- Shorten them.
  have fits := fine.fits
  have shift : ∀ s : State, s.limit = k' → (1 <<< s.limit.toNat) % 2 ^ 32 = 2 ^ k' := by
    intro s h
    rw [show s.limit.toNat = k' by omega, Nat.one_shiftLeft]; omega
  have three := loop_keeps (more := more3) (step := step3 fuel) (Short a · k' n) (fun s => s.space - 2 ^ k') (by
      intro s h m
      simp only [more3, decide_eq_true_eq, shift s h.limit] at m
      have := short_step (fuel := fuel) limits many fits (by omega) h m
      exact ⟨this.1, by omega⟩) fuel c
    ⟨lc, by rw [cc]; exact s1, by rw [cc]; exact z1, sp, by rw [sp, cc]; omega, by
      rw [sp, cc, f1]
      have : changed b.counts k' b.left k' = b.left := by simp [changed]
      rw [this]; rw [ke] at *; omega⟩ (by
      have := total_has (c := a.inner) (show 1 ≤ k' by omega) (Nat.le_refl k')
      rw [sp, cc, f1]; omega)
  generalize loop fuel more3 (step3 fuel) _ = d at three ⊢
  obtain ⟨h, stop⟩ := three
  simp only [more3, decide_eq_false_iff_not, shift d h.limit] at stop
  exact ⟨h.sum, by have := h.space; have := h.enough; omega⟩

end CountLeaves

end Kotsubu.Spec.Writer.Followed
