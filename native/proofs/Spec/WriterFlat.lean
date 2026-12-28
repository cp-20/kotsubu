import Spec.WriterCodeWritten

/-! # The code with 8 bits for each byte

write_flat_code() is for noise, where no code saves anything. All 256 lengths are 8, and the code for the lengths has a single symbol,
so that they take no bits at all. -/

namespace Kotsubu.Spec.Writer.Followed

open Vp8l (Code codeOf readCode readLengths readBits readNormalCode)

theorem Holds.part {v : Nat → Bool} {p n x : Nat} (h : Holds v p n x) (c d : Nat) (inside : c + d ≤ n) : Holds v (p + c) d (x / 2 ^ c % 2 ^ d) := by
  obtain ⟨e, rfl⟩ : ∃ e, n = c + (d + e) := ⟨n - c - d, by omega⟩
  exact h.split.2.split.1

theorem two_eights (rest : List Nat) : Vp8l.marksSingle (8 :: 8 :: rest) = true := by
  unfold Vp8l.marksSingle
  rw [List.filter_cons_of_pos (by decide), List.filter_cons_of_pos (by decide)]

theorem tally_const (y x n : Nat) : tally (fun _ => y) x n = if y = x then n else 0 := by
  induction n with
  | zero => simp [tally]
  | succ n ih => simp only [tally, ih]; split <;> omega

theorem eights (n : Nat) : expanded (fun _ => 8) (fun _ => 0) n = (.replicate n 8, 8) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [expanded, ih]; rw [List.replicate_succ']; rfl

namespace WriteFlatCode

/-- What is written before the table is filled -/
def front (s : State) : State :=
  let after := spill s.memory s.b
  let s := { s with memory := after.1 }
  let s := { s with b := after.2 }
  let s := { s with b := (put s.b 16 5) }
  let s := { s with b := (put s.b 8589934592 36) }
  let s := { s with b := (put s.b (((if (s.green != 0) then 4071 else 0) : Int) % 2 ^ 64).toNat (((if (s.green != 0) then 12 else 1) : Int) % 2 ^ 32).toNat) }
  let after := spill s.memory s.b
  let s := { s with memory := after.1 }
  let s := { s with b := after.2 }
  let s := { s with i := 0 }
  s

theorem run_is (fuel : Nat) (a : State) : run fuel a = loop fuel more1 (step1 fuel) (front a) := rfl

theorem table {a : State} {fuel : Nat} (begin : a.i = 0) (enough : 256 ≤ fuel) :
    ∃ c k, loop fuel more1 (step1 fuel) a = { a with codes := c, i := k } ∧ ∀ v < 256, c v = ordered v 8 := by
  have all := loop_keeps (more := more1) (step := step1 fuel) (fun s => ∃ (c : Nat → Nat) (k : Nat), s = { a with codes := c, i := (k : Int) } ∧ k ≤ 256 ∧ ∀ v < k, c v = ordered v 8)
    (fun s => (256 - s.i).toNat) (by
    rintro s ⟨c, k, rfl, low, is⟩ go
    simp only [more1, decide_eq_true_eq] at go
    have lt : k < 256 := by omega
    have next : step1 fuel { a with codes := c, i := (k : Int) } = { a with codes := fun v => if v = k then ordered k 8 else c v, i := ((k + 1 : Nat) : Int) } := by
      have here : ((k : Int) % 2 ^ 32).toNat = k := by omega
      have here' : ((k : Int) % 4294967296).toNat = k := by omega
      simp only [step1, Int.toNat_natCast]
      first | rw [here'] | rw [here]
      rfl
    refine ⟨⟨_, k + 1, next, lt, fun v hv => ?_⟩, by rw [next]; (try simp only); omega⟩
    (try simp only)
    by_cases e : v = k
    · rw [if_pos e, e]
    · rw [if_neg e]; exact is v (by omega)) fuel a ⟨a.codes, 0, by rw [show ((0 : Nat) : Int) = a.i from begin.symm], Nat.zero_le _, fun v h => absurd h (by omega)⟩ (by rw [begin]; exact enough)
  obtain ⟨⟨c, k, same, low, is⟩, over⟩ := all
  rw [same] at over
  simp only [more1, decide_eq_false_iff_not] at over
  obtain rfl : k = 256 := by omega
  exact ⟨c, _, same, is⟩

/-- The lengths of the lengths: only 8 has one. -/
def only (v : Nat) : Nat := if [8].contains v then 1 else 0

theorem parts : ∀ j < 12, 8589934592 / 2 ^ (3 * j) % 2 ^ 3 = only lengthOrder[j]! := by decide
theorem others : ∀ j, 12 ≤ j → j < 19 → only lengthOrder[j]! = 0 := by
  have all : ∀ j < 19, 12 ≤ j → only lengthOrder[j]! = 0 := by decide
  exact fun j low high => all j high low

/-- The code that all these lengths make -/
theorem whole {codes : Nat → Nat} {most : Nat} (large : 256 ≤ most) (entries : ∀ v < 256, codes v = ordered v 8) :
    ∃ code, codeOf (.replicate 256 8 ++ .replicate (most - 256) 0) = .ok code ∧ ∀ uses, Leads codes code uses 256 := by
  obtain ⟨code, tree, reads⟩ := code_back (k := .webp) (s := fun p => p) (l := fun _ => 8) (c := fun x => if x = 8 then 256 else 0) (codes := codes) (n := 256) (size := most) (Or.inl rfl) (by decide)
    (fun p q h _ => h) (fun p hp => by omega) (fun _ _ => by decide) (fun x _ _ => by rw [tally_const]; by_cases h : x = 8 <;> simp [h, eq_comm]) ⟨by decide, by decide⟩
    (fun p hp => by rw [entries p hp, tally_const, if_pos rfl]; exact congrArg (ordered · 8) (Nat.zero_add p).symm)
  rw [listed_is (s := fun p => p) (l := fun _ => 8) (b := fun v => if v < 256 then 8 else 0) (n := 256) (size := most) (fun p q h _ => h) (fun p hp => if_pos hp)
    (fun v h => if_neg fun e => h v e rfl)] at tree
  have front := WriteLengths.zeros_behind (b := fun v => if v < 256 then 8 else 0) (k := 256) (size := most) large (fun v h => if_neg (by omega))
  rw [← front] at tree
  have ones : (List.range 256).map (fun v => if v < 256 then 8 else 0) = .replicate 256 8 := by
    rw [List.eq_replicate_iff]
    refine ⟨by simp, fun b h => ?_⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
    exact if_pos (List.mem_range.mp hv)
  rw [ones, List.length_replicate] at tree
  refine ⟨code, tree, fun uses v hv _ => ?_⟩
  have length : codes v >>> 16 = 8 := by rw [entries v hv]; exact ordered_length (by decide)
  rw [length]
  refine ⟨by decide, ?_, fun f i bits => reads v hv f i bits⟩
  rw [entries v hv, ordered_value (by omega) (by decide)]
  exact reverse_lt _ _

/-- **write_flat_code() writes a code with which a reader finds each byte.** -/
theorem written {a : State} {q most fuel : Nat} {uses : Nat → Nat} {start : Pointer} {v : Nat → Bool} (large : 256 ≤ most) (sizes : most ≤ 1304) (kind : a.green ≠ 0 ∨ most = 256)
    (before : Wrote start a.memory a.b q v) (used : a.b.used < 64) (enough : 2000 ≤ fuel) :
    ∃ v' stop code, CodeThere start (run fuel a).memory (run fuel a).b q v (run fuel a).codes uses 256 most v' stop code := by
  have p0 := before.spill used
  have u0 : (spill a.memory a.b).2.used ≤ 7 := by show a.b.used &&& 7 ≤ 7; exact Nat.and_le_right
  have b0 : (front a).b = (spill (spill a.memory a.b).1 (put (put (put (spill a.memory a.b).2 16 5) 8589934592 36) (((if (a.green != 0) then 4071 else 0) : Int) % 2 ^ 64).toNat (((if (a.green != 0) then 12 else 1) : Int) % 2 ^ 32).toNat)).2 := rfl
  have m0 : (front a).memory = (spill (spill a.memory a.b).1 (put (put (put (spill a.memory a.b).2 16 5) 8589934592 36) (((if (a.green != 0) then 4071 else 0) : Int) % 2 ^ 64).toNat (((if (a.green != 0) then 12 else 1) : Int) % 2 ^ 32).toNat)).1 := rfl
  obtain ⟨c, k, same, is⟩ := table (a := front a) (fuel := fuel) rfl (by omega)
  obtain ⟨code, tree, leads⟩ := whole large is
  rw [run_is, same]
  show ∃ v' stop code, CodeThere start (front a).memory (front a).b q v c uses 256 most v' stop code
  rw [b0, m0]
  generalize spill a.memory a.b = e at p0 u0
  have p1 := p0.put (x := 16) (c := 5) (by decide) (by omega)
  have u1 : (put e.2 16 5).used = e.2.used + 5 := WriteLengths.put_total (by omega)
  have p2 := p1.put (x := 8589934592) (c := 36) (by decide) (by omega)
  have u2 : (put (put e.2 16 5) 8589934592 36).used = e.2.used + 5 + 36 := by rw [WriteLengths.put_total (by omega), u1]
  have one := WriteAnyCode.one_code (s := 8) (size := 19) (by decide)
  have marked : Vp8l.marksSingle ((List.range 19).map only) = true := by decide
  have marked' : ∀ m, Vp8l.marksSingle (.replicate 256 8 ++ .replicate (m - 256) 0) = true := fun m => by
    show Vp8l.marksSingle (.replicate (254 + 1 + 1) 8 ++ _) = true
    rw [List.replicate_succ, List.replicate_succ]
    exact two_eights _
  -- The runs take no bits.
  have runs : ∀ (f : File) (i m : Nat), m ≤ most → readLengths (.symbol 8) m most 8 f i = .ok (.replicate m 8 ++ .replicate (most - m) 0, i) := by
    intro f i m hm
    have := read_runs (code := .symbol 8) (f := f) (s := fun _ => 8) (x := fun _ => 0) (at' := fun _ => i) (m := m) (size := most) (fun j _ => ⟨i, rfl, rfl, rfl⟩) (fun j _ => by unfold Fits; decide)
      (by rw [eights, List.length_replicate]; exact hm)
    rw [eights, List.length_replicate] at this; exact this
  by_cases green : a.green = 0
  · obtain rfl : most = 256 := by
      rcases kind with h | h
      · exact absurd green h
      · exact h
    rw [green]
    have p3 := p2.put (x := 0) (c := 1) (by decide) (by omega)
    have u3 : (put (put (put e.2 16 5) 8589934592 36) 0 1).used = e.2.used + 5 + 36 + 1 := by rw [WriteLengths.put_total (by omega), u2]
    have p4 := p3.spill (by omega)
    refine ⟨_, _, code, ⟨by omega, by omega, p4, Nat.and_le_right, fun i hi => ?_, fun f i file => ?_, leads uses⟩⟩
    · simp only [behind, show i < q + 5 by omega, show i < q + 5 + 36 by omega, hi, if_true]
    · have h1 := ((Holds.new v q 5 16).keep (Nat.le_refl _) 8589934592).keep (show q + 5 ≤ q + 5 + 36 by omega) 0
      have h2 := (Holds.new (behind q v 16) (q + 5) 36 8589934592).keep (Nat.le_refl _) 0
      have h3 := Holds.new (behind (q + 5) (behind q v 16) 8589934592) (q + 5 + 36) 1 0
      have s1 := h1.split (c := 1) (d := 4)
      have r1 := file.number s1.1 (Nat.le_refl _) (by omega) (by decide)
      have r2 := file.number s1.2 (by omega) (by omega) (by decide)
      have r3 : ∀ j < 12, lowBits f (i + 5 + 3 * j) 3 = .ok (only lengthOrder[j]!) := fun j hj => by
        have := file.number (h2.part (3 * j) 3 (by omega)) (by omega) (by omega) (Nat.mod_lt _ (by decide))
        rw [parts j hj] at this
        rw [show i + 5 + 3 * j = i + (q + 5 + 3 * j - q) by omega]; exact this
      have r4 := file.number h3 (by omega) (by omega) (by decide)
      have := head_reads_all (f := f) (b := only) (i := i) (k := 12) (size := 256) (code := .symbol 8) (by decide) (by rw [show i = i + (q - q) by omega]; exact r1)
        (by rw [show i + 1 = i + (q + 1 - q) by omega]; exact r2) r3 others (by rw [show i + 5 + 3 * 12 = i + (q + 5 + 36 - q) by omega]; exact r4) one (runs f _ 256 (Nat.le_refl _)) tree marked (marked' 256)
      rw [show i + 5 + 3 * 12 + 1 = i + (q + 5 + 36 + 1 - q) by omega] at this; exact this
  · have yes : (a.green != 0) = true := by simpa using green
    rw [yes]
    have p3 := p2.put (x := 4071) (c := 12) (by decide) (by omega)
    have u3 : (put (put (put e.2 16 5) 8589934592 36) 4071 12).used = e.2.used + 5 + 36 + 12 := by rw [WriteLengths.put_total (by omega), u2]
    have p4 := p3.spill (by omega)
    refine ⟨_, _, code, ⟨by omega, by omega, p4, Nat.and_le_right, fun i hi => ?_, fun f i file => ?_, leads uses⟩⟩
    · simp only [behind, show i < q + 5 by omega, show i < q + 5 + 36 by omega, hi, if_true]
    · have h1 := ((Holds.new v q 5 16).keep (Nat.le_refl _) 8589934592).keep (show q + 5 ≤ q + 5 + 36 by omega) 4071
      have h2 := (Holds.new (behind q v 16) (q + 5) 36 8589934592).keep (Nat.le_refl _) 4071
      have h3 := Holds.new (behind (q + 5) (behind q v 16) 8589934592) (q + 5 + 36) 12 4071
      have s1 := h1.split (c := 1) (d := 4)
      have s3 := h3.split (c := 1) (d := 11)
      have s4 := s3.2.split (c := 3) (d := 8)
      have r1 := file.number s1.1 (Nat.le_refl _) (by omega) (by decide)
      have r2 := file.number s1.2 (by omega) (by omega) (by decide)
      have r3 : ∀ j < 12, lowBits f (i + 5 + 3 * j) 3 = .ok (only lengthOrder[j]!) := fun j hj => by
        have := file.number (h2.part (3 * j) 3 (by omega)) (by omega) (by omega) (Nat.mod_lt _ (by decide))
        rw [parts j hj] at this
        rw [show i + 5 + 3 * j = i + (q + 5 + 3 * j - q) by omega]; exact this
      have r4 := file.number s3.1 (by omega) (by omega) (by decide)
      have r5 := file.number s4.1 (by omega) (by omega) (by decide)
      have r6 := file.number s4.2 (by omega) (by omega) (by decide)
      have := head_reads (f := f) (b := only) (i := i) (k := 12) (m := 256) (wide := 3) (size := most) (code := .symbol 8) (by decide) ⟨by decide, large⟩ (by rw [show i = i + (q - q) by omega]; exact r1)
        (by rw [show i + 1 = i + (q + 1 - q) by omega]; exact r2) r3 others (by rw [show i + 5 + 3 * 12 = i + (q + 5 + 36 - q) by omega]; exact r4)
        (by rw [show i + 5 + 3 * 12 + 1 = i + (q + 5 + 36 + 1 - q) by omega]; exact r5) (by rw [show i + 5 + 3 * 12 + 1 + 3 = i + (q + 5 + 36 + 1 + 3 - q) by omega]; exact r6) one
        (runs f _ 256 large) tree marked (marked' most)
      rw [show i + 5 + 3 * 12 + 1 + 3 + (2 + 2 * 3) = i + (q + 5 + 36 + 12 - q) by omega] at this; exact this

end WriteFlatCode

end Kotsubu.Spec.Writer.Followed
