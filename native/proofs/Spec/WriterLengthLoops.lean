import Spec.WriterWritten
import Spec.WriterListed

/-! # The first loops of write_lengths()

The runs of lengths have a prefix code themselves, and the file begins with the lengths of its codewords. These are the five loops of
write_lengths() in native/vp8l-writer.c up to there: count the numbers of the runs, list those that are used, put their lengths
where a reader looks for them, leave out the last ones that are 0, and write three bits for each. Each theorem also says that
its loop changes nothing else. -/

namespace Kotsubu.Spec.Writer.Followed.WriteLengths

/-- **Count.** `uses` has how many runs have each number. -/
theorem counted {a : State} {m fuel : Nat} (number : a.r.n = m) (small : ∀ j < m, a.r.symbol j ≤ 18) (many : m ≤ 2000) (none : a.uses = fun _ => 0) (begin : a.i = 0)
    (enough : m ≤ fuel) : ∃ u k, loop fuel more1 (step1 fuel) a = { a with uses := u, i := k } ∧ ∀ v, u v = tally a.r.symbol v m := by
  have all := loop_keeps (more := more1) (step := step1 fuel) (fun s => ∃ (u : Nat → Nat) (k : Nat), s = { a with uses := u, i := (k : Int) } ∧ k ≤ m ∧ ∀ v, u v = tally a.r.symbol v k)
    (fun s => (s.r.n - s.i).toNat) (by
    rintro s ⟨u, k, rfl, low, is⟩ go
    simp only [more1, decide_eq_true_eq] at go
    have lt : k < m := by omega
    have next : (step1 fuel { a with uses := u, i := (k : Int) }) =
        { a with uses := fun v => if v = a.r.symbol k then (u (a.r.symbol k) + 1) % 2 ^ 32 else u v, i := ((k + 1 : Nat) : Int) } := by
      simp only [step1, Int.toNat_natCast, cut (small k lt)]; rfl
    refine ⟨⟨_, k + 1, next, lt, fun v => ?_⟩, by rw [next]; (try simp only); omega⟩
    have few := SortUses.tally_bound a.r.symbol v k
    show (if v = a.r.symbol k then (u (a.r.symbol k) + 1) % 2 ^ 32 else u v) = tally a.r.symbol v k + if a.r.symbol k = v then 1 else 0
    by_cases e : v = a.r.symbol k
    · subst e; rw [if_pos rfl, if_pos rfl, is]; omega
    · rw [if_neg e, if_neg fun h => e h.symm, is]; rfl) fuel a
    ⟨a.uses, 0, by rw [show ((0 : Nat) : Int) = a.i from begin.symm], Nat.zero_le _, fun v => by rw [none]; rfl⟩ (by rw [number, begin]; omega)
  obtain ⟨⟨u, k, same, low, is⟩, over⟩ := all
  rw [same] at over
  simp only [more1, decide_eq_false_iff_not] at over
  obtain rfl : k = m := by omega
  exact ⟨u, _, same, is⟩

/-- **List.** `used` has the numbers with uses in their order, and `some` has how many uses each of them has. -/
theorem listed {a : State} {fuel : Nat} (begin : a.i = 0) (none : a.m = 0) (enough : 19 ≤ fuel) :
    ∃ p q n k, loop fuel more2 (step2 fuel) a = { a with used := p, some := q, m := ((n : Nat) : Int), i := k } ∧ FindSymbols.Listed a.uses p q n 19 := by
  have all := loop_keeps (more := more2) (step := step2 fuel) (fun s => ∃ (p q : Nat → Nat) (n k : Nat), s = { a with used := p, some := q, m := (n : Int), i := (k : Int) } ∧ k ≤ 19 ∧
      FindSymbols.Listed a.uses p q n k) (fun s => (19 - s.i).toNat) (by
    rintro s ⟨p, q, n, k, rfl, low, is⟩ go
    simp only [more2, decide_eq_true_eq] at go
    have lt : k < 19 := by omega
    by_cases some : a.uses k = 0
    · have next : (step2 fuel { a with used := p, some := q, m := (n : Int), i := (k : Int) }) = { a with used := p, some := q, m := (n : Int), i := ((k + 1 : Nat) : Int) } := by
        simp only [step2, Int.toNat_natCast, some, bne_self_eq_false, Bool.false_eq_true, if_false]; rfl
      have zero : ∀ v, k ≤ v → v < k + 1 → a.uses v = 0 := fun v h1 h2 => by rw [show v = k by omega]; exact some
      exact ⟨⟨p, q, n, k + 1, next, lt, is.skip (Nat.le_succ k) zero⟩, by rw [next]; (try simp only); omega⟩
    · have cut' : ((k : Int) % 2 ^ 16).toNat = k := by omega
      have next : (step2 fuel { a with used := p, some := q, m := (n : Int), i := (k : Int) }) =
          { a with used := fun j => if j = n then k else p j, some := fun j => if j = n then a.uses k else q j, m := ((n + 1 : Nat) : Int), i := ((k + 1 : Nat) : Int) } := by
        have yes : (a.uses k != 0) = true := by simpa using some
        simp only [step2, Int.toNat_natCast, yes, if_true, cut']; rfl
      exact ⟨⟨_, _, n + 1, k + 1, next, lt, is.add some⟩, by rw [next]; (try simp only); omega⟩) fuel a
    ⟨a.used, a.some, 0, 0, by cases a; simp only at begin none; subst begin; subst none; rfl, Nat.zero_le _,
      ⟨fun p h => absurd h (Nat.not_lt_zero p), fun p q _ h => absurd h (Nat.not_lt_zero q), fun v h => absurd h (Nat.not_lt_zero v), fun _ => rfl⟩⟩ (by rw [begin]; omega)
  obtain ⟨⟨p, q, n, k, same, low, is⟩, over⟩ := all
  rw [same] at over
  simp only [more2, decide_eq_false_iff_not] at over
  obtain rfl : k = 19 := by omega
  exact ⟨p, q, n, _, same, is⟩

/-- **Put.** `bits` has the length of each number that is used. The others keep what they have. -/
theorem spread {a : State} {n fuel : Nat} (number : a.m = n) (begin : a.i = 0) (small : ∀ p < n, a.used p < 19) (order : ∀ p q, p < q → q < n → a.used p < a.used q)
    (short : ∀ p < n, a.few p ≤ 7) (enough : n ≤ fuel) :
    ∃ b k, loop fuel more3 (step3 fuel) a = { a with bits := b, i := k } ∧ (∀ p < n, b (a.used p) = a.few p) ∧ ∀ v, (∀ p < n, a.used p ≠ v) → b v = a.bits v := by
  have all := loop_keeps (more := more3) (step := step3 fuel) (fun s => ∃ (b : Nat → Nat) (k : Nat), s = { a with bits := b, i := (k : Int) } ∧ k ≤ n ∧
      (∀ p < k, b (a.used p) = a.few p) ∧ ∀ v, (∀ p < k, a.used p ≠ v) → b v = a.bits v) (fun s => (s.m - s.i).toNat) (by
    rintro s ⟨b, k, rfl, low, done, others⟩ go
    simp only [more3, decide_eq_true_eq] at go
    have lt : k < n := by omega
    have at' : (Int.tmod ((a.used k : Nat) : Int) 32).toNat = a.used k := by
      have := small k lt
      rw [Int.tmod_eq_emod_of_nonneg (by omega)]; omega
    have value : a.few k % 2 ^ 8 = a.few k := by have := short k lt; omega
    have next : (step3 fuel { a with bits := b, i := (k : Int) }) = { a with bits := fun v => if v = a.used k then a.few k else b v, i := ((k + 1 : Nat) : Int) } := by
      simp only [step3, lengthAt, Int.toNat_natCast, at', value]; rfl
    refine ⟨⟨_, k + 1, next, lt, fun p hp => ?_, fun v hv => ?_⟩, by rw [next]; (try simp only); omega⟩
    · by_cases e : p = k
      · subst e; exact if_pos rfl
      · have := order p k (by omega) lt
        exact (if_neg (show a.used p ≠ a.used k by omega)).trans (done p (by omega))
    · exact (if_neg fun e => hv k (by omega) e.symm).trans (others v fun p hp => hv p (by omega))) fuel a
    ⟨a.bits, 0, by rw [show ((0 : Nat) : Int) = a.i from begin.symm], Nat.zero_le _, fun p h => absurd h (Nat.not_lt_zero p), fun _ _ => rfl⟩ (by rw [number, begin]; omega)
  obtain ⟨⟨b, k, same, low, done, others⟩, over⟩ := all
  rw [same] at over
  simp only [more3, decide_eq_false_iff_not] at over
  obtain rfl : k = n := by omega
  exact ⟨b, _, same, done, others⟩

/-- **Leave out.** Of the 19 lengths, all behind the first `listed` ones are 0. -/
theorem shortened {a : State} {fuel : Nat} (begin : a.listed = 19) (enough : 19 ≤ fuel) :
    ∃ k : Nat, loop fuel more4 (step4 fuel) a = { a with listed := (k : Int) } ∧ 4 ≤ k ∧ k ≤ 19 ∧ ∀ j, k ≤ j → j < 19 → a.bits lengthOrder[j]! = 0 := by
  have all := loop_keeps (more := more4) (step := step4 fuel) (fun s => ∃ k : Nat, s = { a with listed := (k : Int) } ∧ 4 ≤ k ∧ k ≤ 19 ∧ ∀ j, k ≤ j → j < 19 → a.bits lengthOrder[j]! = 0)
    (fun s => s.listed.toNat) (by
    rintro s ⟨k, rfl, low, high, zeros⟩ go
    simp only [more4, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, bne_eq_false_iff_eq] at go
    obtain ⟨more, zero⟩ := go
    obtain ⟨k, rfl⟩ : ∃ q, k = q + 1 := ⟨k - 1, by omega⟩
    have before : (((k + 1 : Nat) : Int) - 1) = (k : Int) := by omega
    have next : (step4 fuel { a with listed := ((k + 1 : Nat) : Int) }) = { a with listed := (k : Int) } := by simp only [step4, before]
    rw [before, Int.toNat_natCast] at zero
    refine ⟨⟨k, next, by omega, by omega, fun j h1 h2 => ?_⟩, by rw [next]; (try simp only); omega⟩
    by_cases e : j = k
    · subst e; exact zero
    · exact zeros j (by omega) h2) fuel a
    ⟨19, by rw [show ((19 : Nat) : Int) = a.listed from begin.symm], by decide, Nat.le_refl _, fun j h1 h2 => by omega⟩ (by rw [begin]; exact enough)
  exact all.1

/-- **Write.** Each length takes three bits, one behind the other. -/
theorem three_each {a : State} {start : Pointer} {n k fuel : Nat} {v : Nat → Bool} (before : Wrote start a.memory a.t n v) (used : a.t.used ≤ 29) (number : a.listed = k)
    (begin : a.i = 0) (short : ∀ x, a.bits x ≤ 7) (enough : k ≤ fuel) :
    ∃ v' memory t i, loop fuel more5 (step5 fuel) a = { a with memory := memory, t := t, i := i } ∧ Wrote start memory t (n + 3 * k) v' ∧ t.used ≤ 29 ∧ (∀ i < n, v' i = v i) ∧
      ∀ j < k, Holds v' (n + 3 * j) 3 (a.bits lengthOrder[j]!) := by
  have all := loop_keeps (more := more5) (step := step5 fuel) (fun s => ∃ (v' : Nat → Bool) (memory : Memory) (t : Bits) (j : Nat), s = { a with memory := memory, t := t, i := (j : Int) } ∧
      j ≤ k ∧ Wrote start memory t (n + 3 * j) v' ∧ t.used ≤ 29 ∧ (∀ i < n, v' i = v i) ∧ ∀ q < j, Holds v' (n + 3 * q) 3 (a.bits lengthOrder[q]!)) (fun s => (s.listed - s.i).toNat) (by
    rintro s ⟨w, memory, t, j, rfl, low, wrote, few, old, done⟩ go
    simp only [more5, decide_eq_true_eq] at go
    have lt : j < k := by omega
    have more := wrote.put (x := a.bits lengthOrder[j]!) (c := 3) (by have := short lengthOrder[j]!; omega) (by omega)
    have total : (put t (a.bits lengthOrder[j]!) 3).used = t.used + 3 := by
      show (t.used + 3) % 2 ^ 32 = _; exact Nat.mod_eq_of_lt (by omega)
    have clear := more.spill (by omega)
    have next : (step5 fuel { a with memory := memory, t := t, i := (j : Int) }) = { a with memory := (spill memory (put t (a.bits lengthOrder[j]!) 3)).1, t := (spill memory (put t (a.bits lengthOrder[j]!) 3)).2, i := ((j + 1 : Nat) : Int) } := by
      simp only [step5, lengthAt, Int.toNat_natCast]; rfl
    refine ⟨⟨_, _, _, j + 1, next, lt, clear, ?_, fun i h => ?_, fun q h => ?_⟩, by rw [next]; (try simp only); omega⟩
    · exact Nat.le_trans (Nat.and_le_right : _ &&& 7 ≤ 7) (by decide)
    · simp only [behind, show i < n + 3 * j by omega, if_true]; exact old i h
    · by_cases e : q = j
      · subst e; exact Holds.new _ _ _ _
      · exact (done q (by omega)).keep (by omega) _) fuel a
    ⟨v, a.memory, a.t, 0, by rw [show ((0 : Nat) : Int) = a.i from begin.symm], Nat.zero_le _, before, used, fun _ _ => rfl, fun q h => absurd h (Nat.not_lt_zero q)⟩ (by rw [number, begin]; omega)
  obtain ⟨⟨w, memory, t, j, same, low, wrote, few, old, done⟩, over⟩ := all
  rw [same] at over
  simp only [more5, decide_eq_false_iff_not] at over
  obtain rfl : j = k := by omega
  exact ⟨w, memory, t, _, same, wrote, few, old, done⟩

end Kotsubu.Spec.Writer.Followed.WriteLengths
