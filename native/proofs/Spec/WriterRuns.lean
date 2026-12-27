import Spec.WriterMade

/-! # The lengths of codes come back from their runs

`AddLengths.run` is the C function add_lengths() in native/vp8l-writer.c. The head of a WebP file has the length for each symbol of
the alphabet, and shorter ways for runs of zeros and of the last length. `expanded` is what a reader makes of them (RFC 9649,
3.7.2.1.2). For any list of symbols in their order, this gives the length of each symbol up to the last one, and 0 for those
that aren't in the list. -/

namespace Kotsubu.Spec.Writer.Followed

/-- The lengths for one number of the head, with its additional bits. `last` is the last length that isn't 0. -/
def expand (s x last : Nat) : List Nat :=
  if s = 16 then .replicate (3 + x) last else if s = 17 then .replicate (3 + x) 0 else if s = 18 then .replicate (11 + x) 0 else [s]

/-- The last length that isn't 0, after this number -/
def lastOf (s last : Nat) : Nat := if s = 0 ∨ 16 ≤ s then last else s

/-- The lengths for the first numbers, and the last one that isn't 0. It begins as 8. -/
def expanded (symbol extra : Nat → Nat) : Nat → List Nat × Nat
  | 0 => ([], 8)
  | n + 1 => ((expanded symbol extra n).1 ++ expand (symbol n) (extra n) (expanded symbol extra n).2, lastOf (symbol n) (expanded symbol extra n).2)

theorem expanded_same {s s' x x' : Nat → Nat} {n : Nat} (h : ∀ j < n, s j = s' j ∧ x j = x' j) : expanded s x n = expanded s' x' n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [expanded]; rw [ih fun j hj => h j (by omega), (h n (by omega)).1, (h n (by omega)).2]

/-- A number of the head, and as many additional bits as it has -/
def Fits (s x : Nat) : Prop := s ≤ 18 ∧ x < (if s = 16 then 4 else if s = 17 then 8 else if s = 18 then 128 else 1)

/-- These runs mean these lengths. -/
structure Says (r : Runs) (n : Nat) (all : List Nat) (last : Nat) : Prop where
  number : r.n = n
  means : expanded r.symbol r.extra n = (all, last)
  fits : ∀ j < n, Fits (r.symbol j) (r.extra j)

theorem AddRun.adds {a d : AddRun.State} {fuel n s x last : Nat} {all : List Nat} (is : AddRun.run fuel a = d) (says : Says a.r n all last)
    (symbol : a.symbol = s) (extra : a.extra = x) (fits : Fits s x) : Says d.r (n + 1) (all ++ expand s x last) (lastOf s last) := by
  obtain ⟨number, means, good⟩ := says
  have big : s < 256 ∧ x < 256 := by
    refine ⟨by have := fits.1; omega, ?_⟩
    have := fits.2; split at this <;> (try split at this) <;> (try split at this) <;> omega
  have at' : a.r.n.toNat = n := by omega
  have sn : d.r.symbol = fun j => if j = n then s else a.r.symbol j := by
    subst is; funext j; simp only [AddRun.run, at', symbol]; split
    · omega
    · rfl
  have xn : d.r.extra = fun j => if j = n then x else a.r.extra j := by
    subst is; funext j; simp only [AddRun.run, at', extra]; split
    · omega
    · rfl
  have nn : d.r.n = a.r.n + 1 := by subst is; rfl
  have before : expanded d.r.symbol d.r.extra n = (all, last) := by
    rw [← means]; exact expanded_same fun j hj => by rw [sn, xn]; simp only [show j ≠ n by omega, ite_false]; exact ⟨trivial, trivial⟩
  refine ⟨by omega, ?_, fun j hj => ?_⟩
  · simp only [expanded]; rw [before, sn, xn]; simp only [ite_true]
  · rw [sn, xn]
    by_cases e : j = n
    · simp only [e, ite_true]; exact fits
    · simp only [e, ite_false]; exact good j (by omega)

theorem expand_one {s last : Nat} (h : s ≤ 15) : expand s 0 last = [s] := by
  simp only [expand, show s ≠ 16 by omega, show s ≠ 17 by omega, show s ≠ 18 by omega, ite_false]

theorem fits_one {s : Nat} (h : s ≤ 15) : Fits s 0 := ⟨by omega, by simp only [show s ≠ 16 by omega, show s ≠ 17 by omega, show s ≠ 18 by omega, ite_false]; decide⟩

/-- Up to two times the same length -/
theorem AddLength.adds {a d : AddLength.State} {fuel n s times last : Nat} {all : List Nat} (is : AddLength.run fuel a = d) (says : Says a.r n all last)
    (length : a.length = s) (small : s ≤ 15) (same : lastOf s last = last) (number : a.times = times) (few : times ≤ 2) :
    ∃ n', Says d.r n' (all ++ .replicate times s) last := by
  subst is
  rcases (by omega : times = 0 ∨ times = 1 ∨ times = 2) with rfl | rfl | rfl
  · refine ⟨n, ?_⟩
    simp only [AddLength.run, number, show decide (((0 : Nat) : Int) > 0) = false from rfl, show decide (((0 : Nat) : Int) > 1) = false from rfl, Bool.false_eq_true, ite_false]
    simpa using says
  · refine ⟨n + 1, ?_⟩
    simp only [AddLength.run, number, show decide (((1 : Nat) : Int) > 0) = true from rfl, show decide (((1 : Nat) : Int) > 1) = false from rfl, Bool.false_eq_true, ite_false, ite_true]
    have one := AddRun.adds (a := { a.addRun with r := a.r, symbol := a.length, extra := 0 }) (fuel := fuel) (s := s) (x := 0) rfl says length rfl (fits_one small)
    rw [expand_one small, same] at one
    simpa using one
  · refine ⟨n + 1 + 1, ?_⟩
    simp only [AddLength.run, number, show decide (((2 : Nat) : Int) > 0) = true from rfl, show decide (((2 : Nat) : Int) > 1) = true from rfl, ite_true]
    have one := AddRun.adds (a := { a.addRun with r := a.r, symbol := a.length, extra := 0 }) (fuel := fuel) (s := s) (x := 0) rfl says length rfl (fits_one small)
    rw [expand_one small, same] at one
    generalize AddRun.run fuel _ = b at one ⊢
    have two := AddRun.adds (a := { b with r := b.r, symbol := a.length, extra := 0 }) (fuel := fuel) (s := s) (x := 0) rfl one length rfl (fits_one small)
    rw [expand_one small, same, List.append_assoc] at two
    exact two

theorem AddZeros.adds {a d : AddZeros.State} {fuel n zeros last : Nat} {all : List Nat} (is : AddZeros.run fuel a = d) (says : Says a.r n all last)
    (number : a.n = zeros) (enough : zeros ≤ fuel) : ∃ n', Says d.r n' (all ++ .replicate zeros 0) last := by
  have loop1 := loop_keeps (more := more1) (step := step1 fuel)
    (fun s => ∃ m k : Nat, s.n = k ∧ k ≤ zeros ∧ Says s.r m (all ++ .replicate (zeros - k) 0) last) (fun s => s.n.toNat) (by
    rintro s ⟨m, k, now, low, says⟩ more
    simp only [more1, decide_eq_true_eq] at more
    obtain ⟨part, is, p1, p2, p3⟩ : ∃ part : Nat, ((if (decide (s.n > 138)) then 138 else s.n) : Int) = part ∧ 11 ≤ part ∧ part ≤ 138 ∧ part ≤ k := by
      by_cases q : s.n > 138
      · exact ⟨138, by simp only [q, decide_true, ite_true]; rfl, by omega, by omega, by omega⟩
      · exact ⟨k, by simp only [q, decide_false, Bool.false_eq_true, ite_false]; exact now, by omega, by omega, by omega⟩
    have one := AddRun.adds (a := { s.addRun with r := s.r, symbol := 18, extra := ((part : Int) - 11) }) (fuel := fuel) (s := 18) (x := part - 11) rfl says rfl
      (by (try simp only); omega) ⟨by omega, by simp only [show (18 : Nat) ≠ 16 by omega, show (18 : Nat) ≠ 17 by omega, ite_true, ite_false]; omega⟩
    have grown : (all ++ .replicate (zeros - k) 0) ++ expand 18 (part - 11) last = all ++ List.replicate (zeros - (k - part)) 0 := by
      simp only [expand, show (18 : Nat) ≠ 16 by omega, show (18 : Nat) ≠ 17 by omega, ite_true, ite_false]
      rw [List.append_assoc, List.replicate_append_replicate]
      congr 2; omega
    rw [grown] at one
    simp only [step1, is]
    exact ⟨⟨m + 1, k - part, by (try simp only); omega, by omega, one⟩, by (try simp only); omega⟩) fuel a
    ⟨n, zeros, number, Nat.le_refl _, by simpa using says⟩ (by omega)
  simp only [run] at is
  generalize loop fuel more1 (step1 fuel) _ = b at loop1 is
  obtain ⟨⟨m, k, now, low, says⟩, stop⟩ := loop1
  simp only [more1, decide_eq_false_iff_not] at stop
  have whole : zeros - k + k = zeros := by omega
  by_cases q : b.n > 2
  · simp only [q, decide_true, ite_true] at is
    have one := AddRun.adds (a := { b.addRun with r := b.r, symbol := 17, extra := (b.n - 3) }) (fuel := fuel) (s := 17) (x := k - 3) rfl says rfl
      (by (try simp only); omega) ⟨by omega, by simp only [show (17 : Nat) ≠ 16 by omega, ite_true, ite_false]; omega⟩
    have grown : (all ++ .replicate (zeros - k) 0) ++ expand 17 (k - 3) last = all ++ List.replicate zeros 0 := by
      simp only [expand, show (17 : Nat) ≠ 16 by omega, ite_true, ite_false]
      rw [List.append_assoc, List.replicate_append_replicate]
      congr 2; omega
    rw [grown] at one
    subst is
    exact ⟨m + 1, one⟩
  · simp only [q, decide_false, Bool.false_eq_true, ite_false] at is
    obtain ⟨m', one⟩ := AddLength.adds (a := { b.addLength with r := b.r, length := 0, times := b.n }) (fuel := fuel) (s := 0) (times := k) rfl says rfl (by omega) rfl now (by omega)
    rw [List.append_assoc, List.replicate_append_replicate, whole] at one
    subst is
    exact ⟨m', one⟩

/-- The lengths up to some symbol, and then the same one for the next symbols -/
theorem range_more {dense : Nat → Nat} {m k c : Nat} (h : ∀ v, m ≤ v → v < m + k → dense v = c) :
    (List.range (m + k)).map dense = (List.range m).map dense ++ .replicate k c := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, List.range_succ, List.map_append, ih fun v h1 h2 => h v h1 (by omega), List.replicate_succ', List.append_assoc]
    simp only [List.map_cons, List.map_nil, h (m + k) (by omega) (by omega)]

namespace AddLengths

/-- **A reader gets the length of each symbol up to the last one.** -/
theorem says {a : State} {n size fuel : Nat} {dense : Nat → Nat} (empty : a.r.n = 0) (number : a.n = n) (is : a.size = size) (some : 1 ≤ n) (sizes : size ≤ 1304)
    (order : ∀ p q, p < q → q < n → a.symbols p < a.symbols q) (inside : ∀ p < n, a.symbols p < size)
    (long : ∀ p < n, 1 ≤ a.lengths p ∧ a.lengths p ≤ 15) (own : ∀ p < n, dense (a.symbols p) = a.lengths p)
    (others : ∀ v, (∀ p < n, a.symbols p ≠ v) → dense v = 0) (enough : 2000 ≤ fuel) :
    ∃ m last, Says (run fuel a).r m ((List.range (a.symbols (n - 1) + 1)).map dense) last := by
  let Same := fun s : State => s.symbols = a.symbols ∧ s.lengths = a.lengths ∧ s.n = n ∧ s.size = size
  -- The symbols grow by at least one each time, so there are at most as many as the alphabet has.
  have far : ∀ p q, p ≤ q → q < n → a.symbols p + (q - p) ≤ a.symbols q := by
    intro p q pq
    induction q with
    | zero => intro _; have : p = 0 := by omega
              subst this; simp
    | succ q ih =>
      intro hq
      by_cases e : p = q + 1
      · subst e; simp
      · have := ih (by omega) (by omega); have := order q (q + 1) (by omega) hq; omega
  have most : n ≤ size := by have := far 0 (n - 1) (by omega) (by omega); have := inside (n - 1) (by omega); omega
  have all := loop_keeps (more := more1) (step := step1 fuel)
    (fun s => Same s ∧ s.broken1 = false ∧ ∃ k e m last : Nat, s.i = k ∧ k ≤ n ∧ s.«end» = e ∧ e ≤ size ∧ (k = 0 ∧ e = 0 ∨ 1 ≤ k ∧ e = a.symbols (k - 1) + 1) ∧ s.last = last ∧
      1 ≤ last ∧ last ≤ 15 ∧ Says s.r m ((List.range e).map dense) last) (fun s => (s.n - s.i).toNat) (by
    rintro s ⟨⟨h1, h2, h3, h4⟩, whole, k, e, m, last, now, low, se, es, before, sl, l1, l2, says⟩ go
    simp only [more1, whole, Bool.not_false, Bool.true_and, decide_eq_true_eq] at go
    have lt : k < n := by omega
    have at' : s.i.toNat = k := by omega
    have ek : e ≤ a.symbols k := by
      rcases before with ⟨-, rfl⟩ | ⟨k1, rfl⟩
      · exact Nat.zero_le _
      · exact order (k - 1) k (by omega) lt
    have sk := inside k lt
    have fine : ((decide ((((s.symbols s.i.toNat : Nat)) : Int) < s.«end»)) || (decide ((((s.symbols s.i.toNat : Nat)) : Int) ≥ s.size))) = false := by
      rw [h1, at', se, h4]; simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    simp only [step1, fine, Bool.false_eq_true, ite_false]
    -- How many symbols follow with the same length
    have loop2 := loop_keeps (more := more2) (step := step2 fuel)
      (fun t => Same t ∧ t.i = s.i ∧ t.first = a.symbols k ∧ t.length = a.lengths k ∧ t.r = s.r ∧ t.«end» = s.«end» ∧ t.last = s.last ∧ t.broken1 = false ∧
        ∃ d : Nat, t.run = d ∧ 1 ≤ d ∧ k + d ≤ n ∧ ∀ j < d, a.symbols (k + j) = a.symbols k + j ∧ a.lengths (k + j) = a.lengths k)
      (fun t => (t.n - t.run).toNat) (by
      rintro t ⟨⟨g1, g2, g3, g4⟩, ti, tf, tl, tr, te, tla, tb, d, run, d1, d2, same⟩ go
      simp only [more2, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at go
      obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := go
      have kd : (t.i + t.run).toNat = k + d := by omega
      rw [kd, g1, tf, run] at c2
      rw [kd, g2, tl] at c4
      have up : (step2 fuel t).run = t.run + 1 := rfl
      refine ⟨⟨⟨g1, g2, g3, g4⟩, ti, tf, tl, tr, te, tla, tb, d + 1, by rw [up]; omega, by omega, by omega, fun j hj => ?_⟩, by
        show (t.n - (t.run + 1)).toNat < (t.n - t.run).toNat; omega⟩
      by_cases q : j = d
      · subst q; omega
      · exact same j (by omega)) fuel
      { s with first := ((s.symbols s.i.toNat : Nat) : Int), length := ((s.lengths s.i.toNat : Nat) : Int), run := 1 }
      ⟨⟨h1, h2, h3, h4⟩, rfl, by (try simp only); rw [h1, at'], by (try simp only); rw [h2, at'], rfl, rfl, rfl, whole, 1, rfl, by omega, by omega, fun j hj => by
        have : j = 0 := by omega
        subst this; simp⟩ (by (try simp only); omega)
    generalize loop fuel more2 (step2 fuel) _ = t at loop2 ⊢
    obtain ⟨⟨⟨g1, g2, g3, g4⟩, ti, tf, tl, tr, te, tla, tb, d, run, d1, d2, same⟩, -⟩ := loop2
    have lk := long k lt
    -- Zeros up to this symbol
    have zeros := AddZeros.adds (a := { t.addZeros with r := t.r, n := (t.first - t.«end») }) (fuel := fuel) (zeros := a.symbols k - e) rfl (by (try simp only); rw [tr]; exact says)
      (by (try simp only); omega) (by omega)
    generalize AddZeros.run fuel _ = z at zeros ⊢
    obtain ⟨m1, zeros⟩ := zeros
    -- The symbols between two of the list have no code.
    have gap : (List.range e).map dense ++ List.replicate (a.symbols k - e) 0 = (List.range (a.symbols k)).map dense := by
      have := range_more (dense := dense) (m := e) (k := a.symbols k - e) (c := 0) fun v h1 h2 => others v fun p hp is => by
        rcases Nat.lt_trichotomy p k with l | l | l
        · rcases before with ⟨rfl, -⟩ | ⟨k1, rfl⟩
          · omega
          · have := far p (k - 1) (by omega) (by omega); omega
        · subst l; omega
        · have := order k p l hp; omega
      rw [show e + (a.symbols k - e) = a.symbols k by omega] at this
      exact this.symm
    rw [gap] at zeros
    have run' : (List.range (a.symbols k + d)).map dense = (List.range (a.symbols k)).map dense ++ .replicate d (a.lengths k) :=
      range_more fun v h1 h2 => by
        have := same (v - a.symbols k) (by omega)
        have o := own (k + (v - a.symbols k)) (by omega)
        rw [this.1, this.2, show a.symbols k + (v - a.symbols k) = v by omega] at o
        exact o
    -- The first of them, if its length isn't the last one
    have first : ∃ m2 d' : Nat, d' ≤ d ∧ ∃ u : State, u = (if (t.length != t.last) then
          { t with addZeros := z, r := (AddRun.run fuel { t.addRun with r := z.r, symbol := t.length, extra := 0 }).r, «end» := (t.first + t.run), i := (t.i + t.run),
                     addRun := AddRun.run fuel { t.addRun with r := z.r, symbol := t.length, extra := 0 }, run := (t.run - 1) }
        else { t with addZeros := z, r := z.r, «end» := (t.first + t.run), i := (t.i + t.run) }) ∧
        Same u ∧ u.i = t.i + t.run ∧ u.«end» = t.first + t.run ∧ u.length = t.length ∧ u.broken1 = false ∧ u.run = d' ∧
        Says u.r m2 ((List.range (a.symbols k)).map dense ++ .replicate (d - d') (a.lengths k)) (a.lengths k) := by
      by_cases q : t.length = t.last
      · refine ⟨m1, d, Nat.le_refl _, _, rfl, ?_⟩
        simp only [show (t.length != t.last) = false by simpa using q, Bool.false_eq_true, ite_false]
        have : a.lengths k = last := by omega
        exact ⟨⟨g1, g2, g3, g4⟩, trivial, trivial, trivial, tb, run, by rw [this]; simpa using zeros⟩
      · refine ⟨m1 + 1, d - 1, by omega, _, rfl, ?_⟩
        simp only [show (t.length != t.last) = true by simpa using q, ite_true]
        have one := AddRun.adds (a := { t.addRun with r := z.r, symbol := t.length, extra := 0 }) (fuel := fuel) (s := a.lengths k) (x := 0) rfl zeros tl rfl (fits_one lk.2)
        rw [expand_one lk.2, show lastOf (a.lengths k) last = a.lengths k by simp only [lastOf]; rw [ite_eq_right_iff]; omega] at one
        refine ⟨⟨g1, g2, g3, g4⟩, trivial, trivial, trivial, tb, by (try simp only); omega, ?_⟩
        rw [show d - (d - 1) = 1 by omega]; exact one
    obtain ⟨m2, d', dd, u, uis, ⟨g1, g2, g3, g4⟩, ui, ue, ul, ub, ur, first⟩ := first
    have shape : (if (t.length != t.last) = true then
          { t with addZeros := z, r := (AddRun.run fuel { t.addRun with r := z.r, symbol := t.length, extra := 0 }).r, «end» := (t.first + t.run), i := (t.i + t.run),
                     addRun := AddRun.run fuel { t.addRun with r := z.r, symbol := t.length, extra := 0 }, run := (t.run - 1) }
        else { t with addZeros := z, r := z.r, «end» := (t.first + t.run), i := (t.i + t.run) } : State) = u := uis.symm
    simp only [shape]
    clear uis shape
    have loop3 := loop_keeps (more := more3) (step := step3 fuel)
      (fun x => Same x ∧ x.i = u.i ∧ x.«end» = u.«end» ∧ x.length = u.length ∧ x.last = u.length ∧ x.broken1 = false ∧ ∃ m c : Nat, x.run = c ∧ c ≤ d ∧
        Says x.r m ((List.range (a.symbols k)).map dense ++ .replicate (d - c) (a.lengths k)) (a.lengths k))
      (fun x => x.run.toNat) (by
      rintro x ⟨⟨g1, g2, g3, g4⟩, xi, xe, xl, xa, xb, m, c, xr, cd, says⟩ go
      simp only [more3, decide_eq_true_eq] at go
      obtain ⟨part, is, p1, p2, p3⟩ : ∃ part : Nat, ((if (decide (x.run > 6)) then 6 else x.run) : Int) = part ∧ 3 ≤ part ∧ part ≤ 6 ∧ part ≤ c := by
        by_cases q : x.run > 6
        · exact ⟨6, by simp only [q, decide_true, ite_true]; rfl, by omega, by omega, by omega⟩
        · exact ⟨c, by simp only [q, decide_false, Bool.false_eq_true, ite_false]; exact xr, by omega, by omega, by omega⟩
      have one := AddRun.adds (a := { x.addRun with r := x.r, symbol := 16, extra := ((part : Int) - 3) }) (fuel := fuel) (s := 16) (x := part - 3) rfl says rfl
        (by (try simp only); omega) ⟨by omega, by simp only [ite_true]; omega⟩
      have grown : ((List.range (a.symbols k)).map dense ++ .replicate (d - c) (a.lengths k)) ++ expand 16 (part - 3) (a.lengths k) =
          (List.range (a.symbols k)).map dense ++ List.replicate (d - (c - part)) (a.lengths k) := by
        simp only [expand, ite_true]
        rw [List.append_assoc, List.replicate_append_replicate]
        congr 2; omega
      rw [grown, show lastOf 16 (a.lengths k) = a.lengths k by simp [lastOf]] at one
      simp only [step3, is]
      exact ⟨⟨⟨g1, g2, g3, g4⟩, xi, xe, xl, xa, xb, m + 1, c - part, by (try simp only); omega, by omega, one⟩, by (try simp only); omega⟩) fuel
      { u with last := u.length } ⟨⟨g1, g2, g3, g4⟩, rfl, rfl, rfl, rfl, ub, m2, d', ur, dd, first⟩ (by (try simp only); omega)
    generalize loop fuel more3 (step3 fuel) _ = x at loop3 ⊢
    obtain ⟨⟨⟨g1, g2, g3, g4⟩, xi, xe, xl, xa, xb, m3, c, xr, cd, says3⟩, stop⟩ := loop3
    simp only [more3, decide_eq_false_iff_not] at stop
    obtain ⟨m4, last4⟩ := AddLength.adds (a := { x.addLength with r := x.r, length := x.length, times := x.run }) (fuel := fuel) (s := a.lengths k) (times := c) rfl says3
      (by (try simp only); omega) lk.2 (by simp only [lastOf]; rw [ite_eq_right_iff]; omega) xr (by omega)
    rw [List.append_assoc, List.replicate_append_replicate, show d - c + c = d by omega, ← run'] at last4
    have after := (same (d - 1) (by omega)).1
    have top := inside (k + (d - 1)) (by omega)
    refine ⟨⟨⟨g1, g2, g3, g4⟩, xb, k + d, a.symbols k + d, m4, a.lengths k, by (try simp only); omega, d2, by (try simp only); omega, by omega,
      Or.inr ⟨by omega, by rw [show k + d - 1 = k + (d - 1) by omega]; omega⟩, by (try simp only); omega, lk.1, lk.2, last4⟩, by (try simp only); omega⟩) fuel
    { a with «end» := 0, last := 8, i := 0, broken1 := false }
    ⟨⟨rfl, rfl, number, is⟩, rfl, 0, 0, 0, 8, rfl, Nat.zero_le _, rfl, Nat.zero_le _, Or.inl ⟨rfl, rfl⟩, rfl, by omega, by omega, ⟨empty, rfl, fun j hj => by omega⟩⟩ (by (try simp only); omega)
  simp only [run]
  generalize loop fuel more1 (step1 fuel) _ = d at all ⊢
  obtain ⟨⟨⟨-, -, h3, -⟩, whole, k, e, m, last, now, low, -, -, before, -, -, -, says⟩, stop⟩ := all
  simp only [more1, whole, Bool.not_false, Bool.true_and, decide_eq_false_iff_not] at stop
  have kn : k = n := by omega
  subst kn
  rcases before with ⟨rfl, -⟩ | ⟨-, rfl⟩
  · omega
  · exact ⟨m, last, says⟩

end AddLengths

end Kotsubu.Spec.Writer.Followed
