import Spec.WriterTreeBuilt

/-! # The lengths of codes in our lossless WebP files

`MakeLengths.run` is the C function make_lengths() in native/vp8l-writer.c, with all that it calls. For any uses of
at most 1304 symbols, each symbol gets a length from 1 to the limit, the numbers that it returns are exactly how many
symbols have each length, and the lengths are those of a complete code.

So no symbol gets lost, no matter how many there are, and no number is larger than their sum. And the result is the number of
bits for all uses, modulo 2 ^ 32. -/

namespace Kotsubu.Spec.Writer.Followed

/-- In a list that has each of the first n symbols, each one is there once. -/
theorem once {order : Nat → Nat} {n : Nat} (h : Has order n) : ∀ v < n, tally order v n = 1 := by
  have some : ∀ v < n, 1 ≤ tally order v n := by
    intro v hv
    obtain ⟨p, hp, e⟩ := h.1 v hv
    have := tally_less (z := order) hp e
    omega
  have all : below order n n = n := below_all h.2
  have grow : ∀ m, m ≤ n → m ≤ below order n m ∧ (below order n m = m → ∀ v < m, tally order v n = 1) := by
    intro m
    induction m with
    | zero => intro _; exact ⟨Nat.zero_le _, fun _ v hv => by omega⟩
    | succ m ih =>
      intro hm
      have a := ih (by omega)
      have b := some m (by omega)
      simp only [below]
      refine ⟨by omega, fun e v hv => ?_⟩
      by_cases q : v = m
      · subst q; omega
      · exact a.2 (by omega) v (by omega)
  exact (grow n (Nat.le_refl _)).2 all

theorem sumTo_none {f : Nat → Nat} {n : Nat} (h : ∀ j < n, f j = 0) : sumTo f n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumTo]; rw [ih fun j hj => h j (by omega), h n (by omega)]

/-- Weights in another order have the same sum. -/
theorem sumTo_order {order f : Nat → Nat} {n : Nat} (h : Has order n) : sumTo (fun p => f (order p)) n = sumTo f n := by
  have swap : ∀ k, k ≤ n → sumTo (fun p => f (order p)) k = sumTo (fun v => f v * tally order v k) n := by
    intro k
    induction k with
    | zero =>
      intro _
      exact (sumTo_none fun v _ => Nat.mul_zero _).symm
    | succ k ih =>
      intro hk
      have more : ∀ m, sumTo (fun v => f v * tally order v (k + 1)) m = sumTo (fun v => f v * tally order v k) m + (if order k < m then f (order k) else 0) := by
        intro m
        induction m with
        | zero => simp [sumTo]
        | succ m ih =>
          have one : tally order m (k + 1) = tally order m k + if order k = m then 1 else 0 := rfl
          simp only [sumTo]
          rw [ih, one, Nat.mul_add]
          by_cases e : order k = m
          · simp only [e, Nat.lt_irrefl, show m < m + 1 by omega, ite_true, ite_false]; omega
          · by_cases l : order k < m
            · simp only [e, l, show order k < m + 1 by omega, ite_true, ite_false]; omega
            · simp only [e, l, show ¬ order k < m + 1 by omega, ite_false]; omega
      rw [more n, ← ih (by omega)]
      simp only [sumTo, h.2 k (by omega), ite_true]
  rw [swap n (Nat.le_refl _)]
  exact sumTo_same fun v hv => by rw [once h v hv, Nat.mul_one]

theorem tally_sum (z : Nat → Nat) (x n : Nat) : tally z x n = sumTo (fun j => if z j = x then 1 else 0) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [tally, sumTo, ih]

/-- It doesn't matter in which order they are counted. -/
theorem tally_order {order f : Nat → Nat} {n x : Nat} (h : Has order n) : tally (fun p => f (order p)) x n = tally f x n := by
  rw [tally_sum, tally_sum]
  exact sumTo_order (f := fun v => if f v = x then 1 else 0) h

theorem keep_int {x : Nat} (h : x < 2 ^ 32) : ((x : Int) % 2 ^ 32).toNat = x := by omega

namespace MakeLengths

/-- The arguments of make_lengths() -/
structure Fine (s : State) (most n : Nat) : Prop where
  limit : s.limit = most
  number : s.n = n
  limits : most = 7 ∨ most = 15
  two : 2 ≤ n
  many : n ≤ 1304
  fits : n ≤ 2 ^ most
  rooms : s.room = 32 ∨ s.room = 2048
  inside : (n : Int) ≤ s.room
  small : ∀ i < n, s.uses i < 2 ^ 32
  weight : sumTo s.uses n < 2 ^ 32 - 1

/-- The first `done` symbols of the list have their lengths. Those longer than `length` are complete. -/
structure Giving (s : State) (uses order counts : Nat → Nat) (most n length done : Nat) : Prop where
  sUses : s.uses = uses
  bits : s.bits = sumTo (fun p => uses (order p) * s.lengths (order p)) done % 2 ^ 32
  sOrder : s.order = order
  sCounts : s.counts = counts
  sNumber : s.n = n
  sRoom : s.room = 32 ∨ s.room = 2048
  inside : (n : Int) ≤ s.room
  now : s.i = done
  low : done ≤ n
  /-- All symbols that have a length so far have one from `length` on. -/
  range : ∀ p < done, 1 ≤ s.lengths (order p) ∧ s.lengths (order p) ≤ most
  long : ∀ x, length < x → x ≤ most → tally (fun p => s.lengths (order p)) x done = counts x
  short : ∀ x, 1 ≤ x → x ≤ length → tally (fun p => s.lengths (order p)) x done = 0

/-- The same while symbols of this length get it -/
structure Within (s : State) (uses order counts : Nat → Nat) (most n length done : Nat) : Prop where
  sUses : s.uses = uses
  bits : s.bits = sumTo (fun p => uses (order p) * s.lengths (order p)) done % 2 ^ 32
  sOrder : s.order = order
  sCounts : s.counts = counts
  sNumber : s.n = n
  sRoom : s.room = 32 ∨ s.room = 2048
  inside : (n : Int) ≤ s.room
  now : s.i = done
  low : done ≤ n
  range : ∀ p < done, 1 ≤ s.lengths (order p) ∧ s.lengths (order p) ≤ most
  long : ∀ x, length < x → x ≤ most → tally (fun p => s.lengths (order p)) x done = counts x
  short : ∀ x, 1 ≤ x → x < length → tally (fun p => s.lengths (order p)) x done = 0

/-- **Each symbol has a length, the numbers are those of the lengths, and they make a complete code.** The result is what all
uses take with it. -/
theorem made {a : State} {most n fuel : Nat} (fine : Fine a most n) (enough : 2000 ≤ fuel) :
    (∀ v < n, 1 ≤ (run fuel a).lengths v ∧ (run fuel a).lengths v ≤ most) ∧
    (∀ x, 1 ≤ x → x ≤ most → tally (run fuel a).lengths x n = (run fuel a).counts x) ∧
    Complete (run fuel a).counts most n ∧
    (run fuel a).result = sumTo (fun v => a.uses v * (run fuel a).lengths v) n % 2 ^ 32 := by
  obtain ⟨lim, num, limits, two, many, fits, rooms, inside, small, weight⟩ := fine
  have an : a.n.toNat = n := by omega
  simp only [run]
  have has := SortUses.sorts (a := { a.sortUses with uses := a.uses, n := a.n, order := unknown "make_lengths.order", room := a.room })
    ⟨rooms, by (try simp only); omega, by (try simp only); omega, by (try simp only); omega, by (try simp only); rw [an]; exact small⟩ fuel enough
  generalize SortUses.run fuel _ = b at has ⊢
  simp only [an] at has
  have complete := CountLengths.complete (a := { a.countLengths with order := b.order, n := a.n, uses := a.uses, room := a.room, limit := a.limit, counts := a.counts })
    (fuel := fuel) ⟨lim, num, limits, two, many, fits, rooms, inside, has.2, by (try simp only); rw [sumTo_order has]; exact weight⟩ enough
  generalize CountLengths.run fuel _ = c at complete ⊢
  have bound : ∀ k, k ≤ most → total c.counts k ≤ n := fun k hk => by
    have := CountLeaves.total_small (f := c.counts) hk
    have := complete.sum; omega
  have loop1 := loop_keeps (more := more1) (step := step1 fuel)
    (fun s => ∃ k : Nat, s.length = k ∧ k ≤ most ∧ Giving s a.uses b.order c.counts most n k (n - total c.counts k)) (fun s => s.length.toNat) (by
      rintro s ⟨k, hk, km, g⟩ m
      simp only [more1, decide_eq_true_eq] at m
      obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      obtain ⟨su, sb, so, sc, sn, sr, si, now, low, range, long, short⟩ := g
      have t := bound (k + 1) km
      simp only [total] at t
      have stop : ((if (decide ((s.counts s.length.toNat) < (((s.n % 2 ^ 32).toNat + (2 ^ 32 - s.i)) % 2 ^ 32))) then ((s.i + (s.counts s.length.toNat)) % 2 ^ 32) else (s.n % 2 ^ 32).toNat) : Nat)
          = n - total c.counts k := by
        rw [show s.length.toNat = k + 1 by omega, sc, now]
        simp only [total] at low ⊢
        by_cases q : c.counts (k + 1) < (((s.n % 2 ^ 32).toNat + (2 ^ 32 - (n - (total c.counts k + c.counts (k + 1))))) % 2 ^ 32)
        · simp only [q, decide_true, ite_true]; omega
        · simp only [q, decide_false, Bool.false_eq_true, ite_false]; omega
      have loop2 := loop_keeps (more := more2) (step := step2 fuel)
        (fun t => t.«end» = n - total c.counts k ∧ t.length = s.length ∧ ∃ d : Nat, d ≤ c.counts (k + 1) ∧ Within t a.uses b.order c.counts most n (k + 1) (n - total c.counts (k + 1) + d) ∧
          tally (fun p => t.lengths (b.order p)) (k + 1) (n - total c.counts (k + 1) + d) = d) (fun t => t.«end» - t.i) (by
          rintro t ⟨te, tl, d, hd, g, here⟩ m
          obtain ⟨su, sb, so, sc, sn, sr, si, now, low, range, long, short⟩ := g
          simp only [more2, decide_eq_true_eq] at m
          simp only [total] at now low range long short here sb ⊢
          have o := has.2 (n - (total c.counts k + c.counts (k + 1)) + d) (by omega)
          have at' : ((Int.bmod (((((((t.order t.i) : Nat) : Int) % 2 ^ 32).toNat &&& ((t.room - 1) % 2 ^ 32).toNat) : Nat) : Int) (2 ^ 32)) % 2 ^ 32).toNat = b.order (n - (total c.counts k + c.counts (k + 1)) + d) := by
            have m := masked_int (x := b.order (n - (total c.counts k + c.counts (k + 1)) + d)) sr (by omega)
            rw [so, now, m]; exact keep_int (Nat.lt_of_lt_of_le o (Nat.le_trans many (by decide)))
          have len : (t.length % 2 ^ 8).toNat = k + 1 := by rcases limits with rfl | rfl <;> omega
          have new : (step2 fuel t).lengths = fun j => if j = b.order (n - (total c.counts k + c.counts (k + 1)) + d) then k + 1 else t.lengths j := by
            funext j; simp only [step2, at', len]
          have other : ∀ p < n - (total c.counts k + c.counts (k + 1)) + d, (step2 fuel t).lengths (b.order p) = t.lengths (b.order p) := by
            intro p hp
            rw [new]
            have ne : b.order p ≠ b.order (n - (total c.counts k + c.counts (k + 1)) + d) := by
              intro e
              have one := once has _ o
              have l1 := tally_less (z := b.order) hp e
              have l2 := tally_less (z := b.order) (show n - (total c.counts k + c.counts (k + 1)) + d < n by omega) rfl
              omega
            simp only [ne, ite_false]
          have same : ∀ x, tally (fun p => (step2 fuel t).lengths (b.order p)) x (n - (total c.counts k + c.counts (k + 1)) + d) =
              tally (fun p => t.lengths (b.order p)) x (n - (total c.counts k + c.counts (k + 1)) + d) := fun x => tally_same other
          have last : (step2 fuel t).lengths (b.order (n - (total c.counts k + c.counts (k + 1)) + d)) = k + 1 := by rw [new]; simp
          have more' : (step2 fuel t).bits = sumTo (fun p => a.uses (b.order p) * (step2 fuel t).lengths (b.order p)) (n - (total c.counts k + c.counts (k + 1)) + d + 1) % 2 ^ 32 := by
            have wide : (t.length % 2 ^ 32).toNat = k + 1 := by rcases limits with rfl | rfl <;> omega
            have now' : (step2 fuel t).bits = (t.bits + (a.uses (b.order (n - (total c.counts k + c.counts (k + 1)) + d)) * (k + 1)) % 2 ^ 32) % 2 ^ 32 := by
              simp only [step2, at', wide, su]
            simp only [sumTo]
            rw [now', sb, last, sumTo_same (f := fun p => a.uses (b.order p) * (step2 fuel t).lengths (b.order p)) (g := fun p => a.uses (b.order p) * t.lengths (b.order p)) fun p hp => by simp only [other p hp]]
            exact (Nat.add_mod _ _ _).symm
          have up : (step2 fuel t).i = (t.i + 1) % 2 ^ 32 := rfl
          have stays : (step2 fuel t).«end» = t.«end» := rfl
          have next : n - (total c.counts k + c.counts (k + 1)) + (d + 1) = n - (total c.counts k + c.counts (k + 1)) + d + 1 := rfl
          refine ⟨⟨te, tl, d + 1, by omega, ⟨su, by rw [next]; exact more', so, sc, sn, sr, si, by rw [up]; omega, by omega, ?_, ?_, ?_⟩, ?_⟩, by rw [up, stays]; omega⟩
          · intro p hp
            by_cases q : p = n - (total c.counts k + c.counts (k + 1)) + d
            · rw [q, last]; omega
            · rw [other p (by omega)]; exact range p (by omega)
          · intro x h1 h2
            rw [next]; simp only [tally, same, last, show ¬ k + 1 = x by omega, ite_false, Nat.add_zero]; exact long x h1 h2
          · intro x h1 h2
            rw [next]; simp only [tally, same, last, show ¬ k + 1 = x by omega, ite_false, Nat.add_zero]; exact short x h1 h2
          · rw [next]; simp only [tally, same, last, ite_true]; omega) fuel
        { s with «end» := n - total c.counts k }
        ⟨rfl, rfl, 0, Nat.zero_le _, ⟨su, sb, so, sc, sn, sr, si, now, low, range, fun x h1 h2 => long x (by omega) h2, fun x h1 h2 => short x h1 (by omega)⟩, short (k + 1) (by omega) (by omega)⟩
        (by (try simp only); omega)
      simp only [step1, stop]
      generalize loop fuel more2 (step2 fuel) _ = t at loop2 ⊢
      obtain ⟨⟨te, tl, d, hd, g, here⟩, stopT⟩ := loop2
      obtain ⟨su, sb', so, sc, sn, sr, si, now', low', range', long', short'⟩ := g
      simp only [more2, decide_eq_false_iff_not] at stopT
      simp only [total] at now' low' range' long' short' here sb'
      have de : d = c.counts (k + 1) := by omega
      subst de
      have at' : n - (total c.counts k + c.counts (k + 1)) + c.counts (k + 1) = n - total c.counts k := by omega
      rw [at'] at now' low' range' long' short' here sb'
      refine ⟨⟨k, by (try simp only); omega, by omega, ⟨su, sb', so, sc, sn, sr, si, now', low', range', ?_, fun x h1 h2 => short' x h1 (by omega)⟩⟩, by (try simp only); omega⟩
      intro x h1 h2
      by_cases q : x = k + 1
      · rw [q]; exact here
      · exact long' x (by omega) h2) fuel
    { a with bits := 0, sortUses := b, order := b.order, countLengths := c, counts := c.counts, i := 0, length := a.limit }
    ⟨most, lim, Nat.le_refl _, ⟨rfl, by have := complete.sum; rw [show n - total c.counts most = 0 by omega]; rfl, rfl, rfl, num, rooms, inside, by have := complete.sum; (try simp only); omega, by omega, fun p hp => by have := complete.sum; omega,
      fun x h1 h2 => by omega, fun x h1 h2 => by have := complete.sum; rw [show n - total c.counts most = 0 by omega]; rfl⟩⟩ (by (try simp only); omega)
  generalize loop fuel more1 (step1 fuel) _ = d at loop1 ⊢
  obtain ⟨⟨k, hk, km, g⟩, stop⟩ := loop1
  simp only [more1, decide_eq_false_iff_not] at stop
  have ke : k = 0 := by omega
  subst ke
  obtain ⟨-, sb, -, sc, -, -, -, -, -, range, long, -⟩ := g
  simp only [total, Nat.sub_zero] at range long sb
  refine ⟨?_, ?_, by rw [sc]; exact complete, by (try simp only); rw [sb, sumTo_order (f := fun v => a.uses v * d.lengths v) has]⟩
  · intro v hv
    obtain ⟨p, hp, e⟩ := has.1 v hv
    have := range p hp
    rwa [e] at this
  · intro x h1 h2
    rw [sc, ← long x (by omega) h2, tally_order (f := d.lengths) has]

end MakeLengths

end Kotsubu.Spec.Writer.Followed
