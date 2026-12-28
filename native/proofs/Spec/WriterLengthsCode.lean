import Spec.WriterLengthsWhole
import Spec.WriterMarks

/-! # The code for the runs of lengths

This is the middle part of write_lengths(). Each number that a run uses gets a codeword of up to 7 bits, or none if there is only
one number. A reader finds the number from these bits, with the tree for the lengths in `bits`. -/

namespace Kotsubu.Spec.Writer.Followed

/-- The list of all lengths, from the table of those that aren't 0 -/
theorem listed_is {s l b : Nat → Nat} {n size : Nat} (order : ∀ p q, p < q → q < n → s p < s q) (has : ∀ p < n, b (s p) = l p) (none : ∀ v, (∀ p < n, s p ≠ v) → b v = 0) :
    (listed size (tableOf s l n)).toList = (List.range size).map b := by
  simp only [listed]
  apply List.map_congr_left
  intro v _
  by_cases there : ∃ p < n, s p = v
  · obtain ⟨p, hp, rfl⟩ := there
    have := lookup_range s l n 0 (fun p q _ a b => Nat.ne_of_lt (order p q a (by omega))) p (Nat.zero_le _) (by omega)
    rw [show (tableOf s l n).lookup (s p) = some (l p) from this, has p hp]; rfl
  · have other : ∀ p < n, s p ≠ v := fun p hp e => there ⟨p, hp, e⟩
    have : (tableOf s l n).lookup v = Option.none := by
      rw [List.lookup_eq_none_iff]
      intro row mem
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mem
      have := other p (by have := List.mem_range'_1.mp hp; omega)
      simpa using fun e => this e.symm
    rw [this, none v other]; rfl

namespace WriteLengths

open Vp8l (Code codeOf)

/-- What the middle part leaves behind. `code` is the tree that the reader makes. -/
structure Middle (s d : State) (k : Nat) (code : Code) : Prop where
  same : d.r = s.r ∧ d.listed = s.listed ∧ d.b = s.b ∧ d.memory = s.memory
  tree : codeOf ((List.range 19).map d.bits) = .ok code
  small : ∀ v, d.bits v ≤ 7
  short : ∀ p < k, d.codes (s.used p) >>> 16 ≤ 7 ∧ d.codes (s.used p) &&& 65535 < 2 ^ (d.codes (s.used p) >>> 16)
  reads : ∀ p < k, ∀ (f : File) (i : Nat), (∀ j < d.codes (s.used p) >>> 16, lowBit f (i + j) = .ok ((d.codes (s.used p) &&& 65535).testBit j).toNat) →
    code.read f i = .ok (s.used p, i + d.codes (s.used p) >>> 16)
  marks : Vp8l.marksSingle ((List.range 19).map d.bits) = true

/-- With only one number, no run needs a bit. -/
theorem middle_one {a s : State} {m last fuel : Nat} {all : List Nat} (front : Front a s m 1 last all) : ∃ code, Middle s (middle fuel s) 1 code := by
  have low : s.used 0 < 19 := (front.list.inside 0 (by omega)).1
  have at' : (Int.tmod ((s.used 0 : Nat) : Int) 32).toNat = s.used 0 := by rw [Int.tmod_eq_emod_of_nonneg (by omega)]; omega
  have is : middle fuel s = { s with bits := fun v => if v = s.used 0 then 1 else 0 } := by
    have no : ¬ (decide (s.m > 1)) = true := by rw [front.number]; decide
    delta middle
    refine (if_neg no).trans ?_
    simp only [at', front.bits]
  rw [is]
  have order : ∀ p q, p < q → q < 1 → s.used p < s.used q := fun p q h1 h2 => by omega
  have list := listed_is (s := s.used) (l := fun _ => 1) (b := fun v => if v = s.used 0 then 1 else 0) (n := 1) (size := 19) order
    (fun p hp => by rw [show p = 0 by omega]; exact if_pos rfl) (fun v h => if_neg fun e => h 0 (by omega) e.symm)
  have row : tableOf s.used (fun _ => 1) 1 = [(s.used 0, 1)] := rfl
  rw [row] at list
  have tree := webp_one (size := 19) (s := s.used 0) (n := 1) ⟨by simpa using low, by simp, by simp⟩ (by decide)
  rw [list] at tree
  refine ⟨.symbol (s.used 0), ⟨rfl, rfl, rfl, rfl⟩, tree, fun v => ?_, fun p _ => ?_, fun p hp f i _ => ?_, ?_⟩
  · show (if v = s.used 0 then 1 else 0) ≤ 7; split <;> omega
  · show s.codes _ >>> 16 ≤ 7 ∧ s.codes _ &&& 65535 < _; rw [front.codes]; show 0 >>> 16 ≤ 7 ∧ 0 &&& 65535 < 2 ^ (0 >>> 16); decide
  · obtain rfl : p = 0 := by omega
    show Code.read _ f i = .ok (s.used 0, i + s.codes (s.used 0) >>> 16)
    rw [front.codes]; simp only [Code.read, Nat.zero_shiftRight, Nat.add_zero]; rfl
  · refine marks_one fun x hx => ?_
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hx
    show (if v = s.used 0 then 1 else 0) = 0 ∨ (if v = s.used 0 then 1 else 0) = 1
    split <;> simp

/-- With more numbers, they have a complete code. -/
theorem middle_more {a s : State} {m k last fuel : Nat} {all : List Nat} (front : Front a s m k last all) (two : 2 ≤ k) (many : m ≤ 2000) (enough : 2000 ≤ fuel) :
    ∃ code, Middle s (middle fuel s) k code := by
  have few : k ≤ 19 := front.list.many
  generalize hx : MakeLengths.run fuel { s.makeLengths with uses := s.some, n := s.m, room := 32, limit := 7, lengths := s.few, counts := s.counts } = x
  generalize hy : NumberCodes.run fuel { s.makeLengthCodes.numberCodes with symbols := s.used, n := s.m, lengths := x.lengths, limit := 7, counts := x.counts, codes := s.codes, size := 32 } = y
  have is : ∃ e : State, middle fuel s = loop fuel more3 (step3 fuel) e ∧ e.m = s.m ∧ e.i = 0 ∧ e.used = s.used ∧ e.few = x.lengths ∧ e.bits = s.bits ∧ e.codes = y.codes ∧
      e.r = s.r ∧ e.listed = s.listed ∧ e.b = s.b ∧ e.memory = s.memory := by
    have yes : (decide (s.m > 1)) = true := by rw [front.number]; simp; omega
    subst hy; subst hx
    exact ⟨_, if_pos yes, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨e, is, em, ei, eu, ef, eb, ec, r1, r2, r3, r4⟩ := is
  -- The uses are few enough for make_lengths().
  have bound : ∀ v, tally s.r.symbol v m ≤ m := fun v => SortUses.tally_bound _ _ _
  have weight : sumTo s.some k ≤ 19 * 2000 := by
    have := front.list.sum fun _ => 1
    simp only [Nat.mul_one] at this
    rw [← this, ← sumTo_times 2000 19]
    exact sumTo_less fun v _ => Nat.le_trans (bound v) many
  obtain ⟨long, counts, complete, -⟩ := MakeLengths.made (a := { s.makeLengths with uses := s.some, n := s.m, room := 32, limit := 7, lengths := s.few, counts := s.counts }) (most := 7) (n := k)
    (fuel := fuel) ⟨rfl, front.number, Or.inl rfl, two, by omega, by omega, Or.inl rfl, by (try simp only); omega,
      fun p hp => by have := (front.list.inside p hp).2.1; have := bound (s.used p); (try simp only at *); omega, by (try simp only); omega⟩ enough
  rw [hx] at long counts complete
  have inside : ∀ p < k, s.used p < 19 := fun p hp => (front.list.inside p hp).1
  have entries := NumberCodes.numbers (a := { s.makeLengthCodes.numberCodes with symbols := s.used, n := s.m, lengths := x.lengths, limit := 7, counts := x.counts, codes := s.codes, size := 32 })
    (n := k) (d := 3) (e := 5) (fuel := fuel) front.number (by decide) rfl (by decide) rfl (by omega) front.list.order (fun p hp => by have := inside p hp; (try simp only); omega)
    (fun p hp => by have := long p hp; (try simp only); omega) (fun v h1 h2 => Nat.le_of_eq (counts v h1 (by omega))) (fun v h1 h2 => codes_fit complete h1 (by omega)) enough
  rw [hy] at entries
  replace entries : ∀ p < k, y.codes (s.used p) = ordered (start x.counts (x.lengths p) + tally x.lengths (x.lengths p) p) (x.lengths p) := entries
  obtain ⟨code, tree, reads⟩ := code_back (k := .webpLengths) (s := s.used) (l := x.lengths) (c := x.counts) (codes := y.codes) (n := k) (size := 19) (Or.inr rfl) two front.list.order inside long
    counts complete entries
  obtain ⟨b, i, same, given, others⟩ := spread (a := e) (n := k) (fuel := fuel) (em.trans front.number) ei (by rw [eu]; exact inside) (by rw [eu]; exact front.list.order)
    (by rw [ef]; exact fun p hp => (long p hp).2) (by omega)
  rw [eu, ef] at given
  rw [eu, eb, front.bits] at others
  rw [listed_is (b := b) front.list.order given others] at tree
  have length : ∀ p < k, y.codes (s.used p) >>> 16 = x.lengths p := fun p hp => by
    have := long p hp
    rw [entries p hp]; exact ordered_length (by omega)
  rw [is, same]
  refine ⟨code, ⟨r1, r2, r3, r4⟩, tree, fun v => ?_, fun p hp => ?_, fun p hp f i bits => ?_, ?_⟩
  · show b v ≤ 7
    by_cases there : ∃ p < k, s.used p = v
    · obtain ⟨p, hp, rfl⟩ := there; rw [given p hp]; exact (long p hp).2
    · rw [others v fun p hp h => there ⟨p, hp, h⟩]; exact Nat.zero_le _
  · show e.codes _ >>> 16 ≤ 7 ∧ e.codes _ &&& 65535 < 2 ^ (e.codes _ >>> 16)
    have l := long p hp
    rw [ec, length p hp]
    refine ⟨l.2, ?_⟩
    have := codes_fit complete l.1 l.2
    have := counts _ l.1 l.2
    have := tally_less (z := x.lengths) (x := x.lengths p) hp rfl
    rw [entries p hp, ordered_value (by omega) (by omega)]
    exact reverse_lt _ _
  · show code.read f i = .ok (s.used p, i + e.codes (s.used p) >>> 16)
    replace bits : ∀ j < e.codes (s.used p) >>> 16, lowBit f (i + j) = .ok ((e.codes (s.used p) &&& 65535).testBit j).toNat := bits
    rw [ec, length p hp] at bits ⊢
    exact reads p hp f i bits
  · have g0 := given 0 (by omega)
    have g1 := given 1 (by omega)
    have l0 := long 0 (by omega)
    have l1 := long 1 (by omega)
    exact marks_two (b := b) (front.list.order 0 1 (by omega) (by omega)) (inside 1 (by omega)) (by omega) (by omega)

/-- **Each number of a run has a codeword that leads a reader to it.** -/
theorem middled {a s : State} {m k last fuel : Nat} {all : List Nat} (front : Front a s m k last all) (some : 1 ≤ m) (many : m ≤ 2000) (enough : 2000 ≤ fuel) :
    ∃ code, Middle s (middle fuel s) k code := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ 2 ≤ k) with rfl | rfl | two
  · exfalso
    have used : tally s.r.symbol (s.r.symbol 0) m ≠ 0 := by have := tally_less (z := s.r.symbol) (x := s.r.symbol 0) (j := 0) (n := m) (by omega) rfl; omega
    obtain ⟨p, hp, -⟩ := front.list.all (s.r.symbol 0) (by have := (front.says.fits 0 (by omega)).1; omega) used
    omega
  · exact middle_one front
  · exact middle_more front two many enough

end WriteLengths

end Kotsubu.Spec.Writer.Followed
