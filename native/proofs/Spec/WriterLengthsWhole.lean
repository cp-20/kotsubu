import Spec.WriterLengthLoops
import Spec.WriterReadable

/-! # write_lengths(), all of it

The function has three parts: the runs and which numbers they use, a code for these numbers, and what it writes. `run_is` says that
these parts are the translated C function. -/

namespace Kotsubu.Spec.Writer.Followed.WriteLengths

/-- The runs, and empty tables -/
def begin (fuel : Nat) (s : State) : State :=
  let s := { s with r := unknown "write_lengths.r" }
  let s := { s with r := { s.r with n := 0 } }
  let s := { s with addLengths := AddLengths.run fuel { s.addLengths with r := s.r, symbols := s.symbols, n := s.n, lengths := s.lengths, size := s.size } }
  let s := { s with r := s.addLengths.r }
  let s := { s with uses := fun _ => 0 }
  let s := { s with codes := fun _ => 0 }
  let s := { s with some := unknown "write_lengths.some" }
  let s := { s with counts := unknown "write_lengths.counts" }
  let s := { s with used := unknown "write_lengths.used" }
  let s := { s with bits := fun _ => 0 }
  let s := { s with few := unknown "write_lengths.few" }
  let s := { s with m := 0 }
  let s := { s with listed := 19 }
  let s := { s with i := 0 }
  s

/-- The runs, and the numbers that they use -/
def front (fuel : Nat) (s : State) : State :=
  loop fuel more2 (step2 fuel) { loop fuel more1 (step1 fuel) (begin fuel s) with i := 0 }

/-- The code of these numbers -/
def middle (fuel : Nat) (s : State) : State :=
  let s := if (decide (s.m > 1)) then
      let s := { s with makeLengths := MakeLengths.run fuel { s.makeLengths with uses := s.some, n := s.m, room := 32, limit := 7, lengths := s.few, counts := s.counts } }
      let s := { s with few := s.makeLengths.lengths }
      let s := { s with counts := s.makeLengths.counts }
      let s := { s with makeLengthCodes := MakeLengthCodes.run fuel { s.makeLengthCodes with symbols := s.used, n := s.m, lengths := s.few, counts := s.counts, codes := s.codes } }
      let s := { s with codes := s.makeLengthCodes.codes }
      let s := { s with i := 0 }
      let s := loop fuel more3 (step3 fuel) s
      s
    else
      let s := { s with bits := fun «array index» => if «array index» = (Int.tmod (((s.used 0) : Nat) : Int) 32).toNat then 1 else s.bits «array index» }
      s
  s

/-- What is written -/
def back (fuel : Nat) (s : State) : State :=
  let s := loop fuel more4 (step4 fuel) s
  let s := { s with t := s.b }
  let s := { s with t := (put s.t (((s.listed - 4) * 2 ^ 1) % 2 ^ 64).toNat 5) }
  let s := { s with i := 0 }
  let s := loop fuel more5 (step5 fuel) s
  let s := { s with more := (((if (decide (s.r.n > 2)) then (s.r.n - 2) else 0) : Int) % 2 ^ 32).toNat }
  let s := { s with wide := (((31 - (31 - Nat.log2 (s.more ||| 1) : Int)).tdiv 2) % 2 ^ 32).toNat }
  let s := { s with t := (put s.t (1 ||| ((s.wide <<< 1) % 2 ^ 32)) 4) }
  let s := { s with t := (put s.t s.more ((2 + ((2 * s.wide) % 2 ^ 32)) % 2 ^ 32)) }
  let s := { s with i := 0 }
  let s := loop fuel more6 (step6 fuel) s
  let after := spill s.memory s.t
  let s := { s with memory := after.1 }
  let s := { s with t := after.2 }
  let s := { s with b := s.t }
  s

theorem run_is (fuel : Nat) (a : State) : run fuel a = back fuel (middle fuel (front fuel a)) := rfl

/-- A complete code of at least two symbols has at least two runs. The file couldn't say that there is only one. -/
theorem two_runs {r : Runs} {m last n size : Nat} {symbols lengths c dense : Nat → Nat} (says : Says r m ((List.range (symbols (n - 1) + 1)).map dense) last) (two : 2 ≤ n)
    (order : ∀ p q, p < q → q < n → symbols p < symbols q) (inside : ∀ p < n, symbols p < size) (own : ∀ p < n, dense (symbols p) = lengths p)
    (long : ∀ p < n, 1 ≤ lengths p ∧ lengths p ≤ 15) (counts : ∀ x, 1 ≤ x → x ≤ 15 → tally lengths x n = c x) (complete : Complete c 15 n) : 2 ≤ m := by
  have far : 1 ≤ symbols (n - 1) := by have := order 0 (n - 1) (by omega) (by omega); omega
  have means := says.means
  rcases (by omega : m = 0 ∨ m = 1 ∨ 2 ≤ m) with rfl | rfl | h
  · simp only [expanded, Prod.mk.injEq] at means
    have := congrArg List.length means.1
    simp at this
  · exfalso
    simp only [expanded, List.nil_append, Prod.mk.injEq] at means
    have all := means.1
    have len := congrArg List.length all
    have fits := says.fits 0 (by omega)
    generalize r.symbol 0 = s at all len fits
    generalize r.extra 0 = x at all len fits
    -- The last symbol has a length, so it isn't in a run of zeros.
    have lastOne : ∀ y, expand s x 8 = List.replicate (symbols (n - 1) + 1) y → lengths (n - 1) = y := by
      intro y e
      rw [e] at all
      have := congrArg (fun l => l[symbols (n - 1)]?) all
      simp only [List.getElem?_replicate, show symbols (n - 1) < symbols (n - 1) + 1 by omega, if_true, List.getElem?_map, List.getElem?_range, Option.map_some, Option.some.injEq] at this
      rw [← own (n - 1) (by omega)]; exact this.symm
    simp only [List.length_map, List.length_range] at len
    by_cases a : s = 16
    · subst a
      have small := fits.2
      simp only [expand, if_true, List.length_replicate] at len small
      -- Then all lengths are 8, and there are at most six of them.
      have eight : ∀ p < n, lengths p = 8 := by
        intro p hp
        have inside' : symbols p < 3 + x := by
          by_cases e : p = n - 1
          · subst e; omega
          · have := order p (n - 1) (by omega) (by omega); omega
        have := congrArg (fun l => l[symbols p]?) all
        simp only [expand, if_true, List.getElem?_replicate, inside', List.getElem?_map] at this
        rw [List.getElem?_range (by omega)] at this
        simp only [Option.map_some, Option.some.injEq] at this
        rw [← own p hp]; exact this.symm
      have room : n ≤ 6 := by
        have grow : ∀ p, p < n → p ≤ symbols p := by
          intro p
          induction p with
          | zero => intro _; exact Nat.zero_le _
          | succ p ih => intro hp; have := ih (by omega); have := order p (p + 1) (by omega) hp; omega
        have := grow (n - 1) (by omega); omega
      have sum := space_filled (s := symbols) long
      rw [filled_same (d := c) counts, complete.full] at sum
      have most : ∀ q, q ≤ n → space 15 (tableOf symbols lengths q) = q * 128 := by
        intro q
        induction q with
        | zero => intro _; rfl
        | succ q ih =>
          intro hq
          rw [tableOf_succ]
          simp only [space, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, eight q (by omega)] at ih ⊢
          rw [ih (by omega)]; omega
      rw [most n (Nat.le_refl _)] at sum
      omega
    by_cases b : s = 17
    · subst b
      simp only [expand, a, if_true, if_false, List.length_replicate] at len
      have := lastOne 0 (by simp only [expand, a, if_true, if_false]; rw [len])
      have := (long (n - 1) (by omega)).1; omega
    by_cases d : s = 18
    · subst d
      simp only [expand, a, b, if_true, if_false, List.length_replicate] at len
      have := lastOne 0 (by simp only [expand, a, b, if_true, if_false]; rw [len])
      have := (long (n - 1) (by omega)).1; omega
    · simp only [expand, a, b, d, if_false, List.length_singleton] at len; omega
  · exact h

/-- What the first part leaves behind -/
structure Front (a s : State) (m k last : Nat) (all : List Nat) : Prop where
  says : Says s.r m all last
  list : FindSymbols.Listed (fun v => tally s.r.symbol v m) s.used s.some k 19
  number : s.m = k
  codes : s.codes = fun _ => 0
  bits : s.bits = fun _ => 0
  whole : s.listed = 19
  out : s.b = a.b ∧ s.memory = a.memory

theorem fronted {a : State} {n size fuel : Nat} {dense : Nat → Nat} (number : a.n = n) (size' : a.size = size) (some : 1 ≤ n) (sizes : size ≤ 1304)
    (order : ∀ p q, p < q → q < n → a.symbols p < a.symbols q) (inside : ∀ p < n, a.symbols p < size) (long : ∀ p < n, 1 ≤ a.lengths p ∧ a.lengths p ≤ 15)
    (own : ∀ p < n, dense (a.symbols p) = a.lengths p) (others : ∀ v, (∀ p < n, a.symbols p ≠ v) → dense v = 0) (enough : 2000 ≤ fuel) :
    ∃ m k last, Front a (front fuel a) m k last ((List.range (a.symbols (n - 1) + 1)).map dense) ∧ m ≤ size := by
  obtain ⟨m, last, says⟩ := AddLengths.says (a := { a.addLengths with r := { (unknown "write_lengths.r" : Runs) with n := 0 }, symbols := a.symbols, n := a.n, lengths := a.lengths, size := a.size })
    (n := n) (size := size) (fuel := fuel) (dense := dense) rfl number size' some sizes order inside long own others enough
  have r : (begin fuel a).r = (AddLengths.run fuel { a.addLengths with r := { (unknown "write_lengths.r" : Runs) with n := 0 }, symbols := a.symbols, n := a.n, lengths := a.lengths, size := a.size }).r := rfl
  have empty : (begin fuel a).uses = (fun _ => 0) ∧ (begin fuel a).codes = (fun _ => 0) ∧ (begin fuel a).bits = (fun _ => 0) ∧ (begin fuel a).listed = 19 ∧ (begin fuel a).b = a.b ∧
      (begin fuel a).memory = a.memory ∧ (begin fuel a).i = 0 ∧ (begin fuel a).m = 0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [← r] at says
  unfold front
  generalize begin fuel a = o at says empty ⊢
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8⟩ := empty
  -- Each run has at least one length.
  have many : m ≤ size := by
    have := expanded_grows o.r.symbol o.r.extra 0 m
    rw [Nat.zero_add, says.means] at this
    simp only [expanded, List.length_nil, List.length_map, List.length_range] at this
    have := inside (n - 1) (by omega); omega
  obtain ⟨u, k1, same1, uses⟩ := counted (a := o) (m := m) (fuel := fuel) says.number (fun j h => (says.fits j h).1) (by omega) z1 z7 (by omega)
  rw [same1]
  obtain ⟨p, q, k, k2, same2, list⟩ := listed (a := { o with uses := u, i := 0 }) (fuel := fuel) rfl z8 (by omega)
  have uses' : u = fun v => tally o.r.symbol v m := funext uses
  rw [show ({ o with uses := u, i := 0 } : State).uses = fun v => tally o.r.symbol v m from uses'] at list
  refine ⟨m, k, last, ?_, many⟩
  rw [show loop fuel more2 (step2 fuel) { ({ o with uses := u, i := k1 } : State) with i := 0 } = _ from same2]
  exact ⟨says, list, rfl, z2, z3, z4, z5, z6⟩

end Kotsubu.Spec.Writer.Followed.WriteLengths
