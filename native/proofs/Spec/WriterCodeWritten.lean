import Spec.WriterLengthsRead
import Spec.WriterListed

/-! # A code in the file, and the bits for each symbol

write_any_code() makes a code for all symbols that are used and writes it. `written` says that a reader gets a code from these bits
that finds each used symbol from the bits in its entry of the table. This is all that the rest of the writer needs to know. -/

namespace Kotsubu.Spec.Writer.Followed

open Vp8l (Code codeOf readCode)

/-- The entries of a table lead a reader with this code to each symbol that is used. -/
def Leads (codes : Nat → Nat) (code : Code) (uses : Nat → Nat) (size : Nat) : Prop := ∀ v < size, uses v ≠ 0 → codes v >>> 16 ≤ 15 ∧ codes v &&& 65535 < 2 ^ (codes v >>> 16) ∧
  ∀ (f : File) (i : Nat), (∀ j < codes v >>> 16, lowBit f (i + j) = .ok ((codes v &&& 65535).testBit j).toNat) → code.read f i = .ok (v, i + codes v >>> 16)

/-- Behind q bits that stay, there is this code for the symbols below `size`. The alphabet of the reader has `most` symbols. -/
structure CodeThere (start : Pointer) (memory : Memory) (b : Bits) (q : Nat) (v : Nat → Bool) (codes uses : Nat → Nat) (size most : Nat) (v' : Nat → Bool) (stop : Nat) (code : Code) : Prop where
  after : q ≤ stop
  few : stop ≤ q + 19000
  wrote : Wrote start memory b stop v'
  used : b.used ≤ 7
  old : ∀ i < q, v' i = v i
  reads : ∀ (f : File) (i : Nat), InFile f i q stop v' → Reads f most i code (i + (stop - q))
  leads : Leads codes code uses size

/-- The simple form for one or two symbols -/
theorem simple_read {f : File} {i m wide first second size : Nat} {code : Code} (small : m ≤ 1) (kind : lowBits f i 1 = .ok 1) (number : lowBits f (i + 1) 1 = .ok m)
    (eight : lowBits f (i + 1 + 1) 1 = .ok wide) (one : lowBits f (i + 1 + 1 + 1) (1 + 7 * wide) = .ok first) (two : m = 1 → lowBits f (i + 1 + 1 + 1 + (1 + 7 * wide)) 8 = .ok second)
    (in1 : first < size) (in2 : m = 1 → second < size) (final : codeOf ((List.range size).map fun s => if (if m = 1 then [first, second] else [first]).contains s then 1 else 0) = .ok code) :
    Reads f size i code (i + 3 + (1 + 7 * wide) + 8 * m) := by
  refine simple_strict ?_ kind
  rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
  · simp only [show ((0 : Nat) = 1) = False by simp, if_false] at final
    simp only [readCode, Vp8l.readSimpleCode, Vp8l.readBits, rule, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, kind, number, eight, one, if_true, if_false,
      Nat.zero_add, show ((1 : Nat) = 2) = False by simp, List.all_cons, List.all_nil, in1, decide_true, Bool.and_true, final, lifted, kept]
    rfl
  · simp only [if_true] at final
    have t := two rfl
    have s := in2 rfl
    simp only [readCode, Vp8l.readSimpleCode, Vp8l.readBits, rule, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, kind, number, eight, one, t, if_true,
      show 1 + 1 = 2 by rfl, List.all_cons, List.all_nil, in1, s, decide_true, Bool.and_true, final, lifted, kept]

namespace WriteAnyCode

/-- The symbols that are used -/
def found (fuel : Nat) (s : State) : State :=
  let s := { s with symbols := unknown "write_any_code.symbols" }
  let s := { s with some := unknown "write_any_code.some" }
  let s := { s with counts := unknown "write_any_code.counts" }
  let s := { s with lengths := unknown "write_any_code.lengths" }
  let s := { s with findSymbols := FindSymbols.run fuel { s.findSymbols with uses := s.uses, size := s.size, symbols := s.symbols, some := s.some } }
  let s := { s with symbols := s.findSymbols.symbols }
  let s := { s with some := s.findSymbols.some }
  let s := { s with n := s.findSymbols.result }
  s

/-- No symbol -/
def empty (s : State) : State :=
  let s := { s with b := (put s.b 1 4) }
  let after := spill s.memory s.b
  let s := { s with memory := after.1 }
  let s := { s with b := after.2 }
  { s with result := 0 }

/-- One or two symbols -/
def simple (s : State) : State :=
  let s := { s with first := (s.symbols 0) }
  let s := { s with wide := (decide (s.first > 1)).toNat }
  let s := { s with b := (put s.b (((Int.bmod (((1 ||| (((s.n - 1) * 2 ^ 1) % 2 ^ 32).toNat) : Nat) : Int) (2 ^ 32)) % 2 ^ 32).toNat ||| ((s.wide <<< 2) % 2 ^ 32)) 3) }
  let s := { s with b := (put s.b s.first (((if (s.wide != 0) then 8 else 1) : Int) % 2 ^ 32).toNat) }
  let s := { s with codes := fun «array index» => if «array index» = (s.first &&& ((s.entries - 1) % 2 ^ 32).toNat) then (((s.n - 1) * 2 ^ 16) % 2 ^ 32).toNat else s.codes «array index» }
  let s := if (s.n == 2) then
      let s := { s with b := (put s.b (s.symbols 1) 8) }
      let s := { s with codes := fun «array index» => if «array index» = (Int.bmod (((((((s.symbols 1) : Nat) : Int) % 2 ^ 32).toNat &&& ((s.entries - 1) % 2 ^ 32).toNat) : Nat) : Int) (2 ^ 32)).toNat then 65537 else s.codes «array index» }
      s
    else
      s
  let after := spill s.memory s.b
  let s := { s with memory := after.1 }
  let s := { s with b := after.2 }
  { s with result := ((if (s.n == 2) then (((s.some 0) + (s.some 1)) % 2 ^ 32) else 0) : Nat) }

/-- A single large symbol gets the symbol 0 as a partner. -/
def partner (s : State) : State :=
  if (s.n == 1) then
      let s := { s with symbols := fun «array index» => if «array index» = 1 then (s.symbols 0) else s.symbols «array index» }
      let s := { s with some := fun «array index» => if «array index» = 1 then (s.some 0) else s.some «array index» }
      let s := { s with symbols := fun «array index» => if «array index» = 0 then 0 else s.symbols «array index» }
      let s := { s with some := fun «array index» => if «array index» = 0 then 0 else s.some «array index» }
      let s := { s with n := 2 }
      s
    else
      s

/-- The lengths of a complete code -/
def measured (fuel : Nat) (s : State) : State :=
  let s := { s with makeLengths := MakeLengths.run fuel { s.makeLengths with uses := s.some, n := s.n, room := 2048, limit := 15, lengths := s.lengths, counts := s.counts } }
  let s := { s with lengths := s.makeLengths.lengths }
  let s := { s with counts := s.makeLengths.counts }
  let s := { s with bits := s.makeLengths.result }
  s

/-- Its codewords -/
def numbered (fuel : Nat) (s : State) : State :=
  if (s.entries == 256) then
      let s := { s with makeByteCodes := MakeByteCodes.run fuel { s.makeByteCodes with symbols := s.symbols, n := s.n, lengths := s.lengths, counts := s.counts, codes := s.codes } }
      let s := { s with codes := s.makeByteCodes.codes }
      s
    else
      let s := if (s.entries == 512) then
          let s := { s with makeTokenCodes := MakeTokenCodes.run fuel { s.makeTokenCodes with symbols := s.symbols, n := s.n, lengths := s.lengths, counts := s.counts, codes := s.codes } }
          let s := { s with codes := s.makeTokenCodes.codes }
          s
        else
          let s := { s with makeWideCodes := MakeWideCodes.run fuel { s.makeWideCodes with symbols := s.symbols, n := s.n, lengths := s.lengths, counts := s.counts, codes := s.codes } }
          let s := { s with codes := s.makeWideCodes.codes }
          s
      s

/-- And all of it in the file -/
def headed (fuel : Nat) (s : State) : State :=
  let s := { s with writeLengths := WriteLengths.run fuel { s.writeLengths with b := s.b, symbols := s.symbols, n := s.n, lengths := s.lengths, size := s.size, memory := s.memory } }
  let s := { s with memory := s.writeLengths.memory }
  let s := { s with b := s.writeLengths.b }
  { s with result := s.bits }

theorem run_is (fuel : Nat) (a : State) : run fuel a = if (!((found fuel a).n != 0)) then empty (found fuel a) else
    if ((((found fuel a).n == 1) || ((found fuel a).n == 2)) && (decide (((((found fuel a).symbols ((found fuel a).n - 1).toNat) : Nat) : Int) < 256))) then simple (found fuel a)
    else headed fuel (numbered fuel (measured fuel (partner (found fuel a)))) := rfl

/-- The tables that write_any_code() can fill: 2 ^ e entries -/
def Entries (s : State) (e : Nat) : Prop := (e = 8 ∧ s.entries = 256) ∨ (e = 9 ∧ s.entries = 512) ∨ (e = 11 ∧ s.entries = 2048)

theorem numbered_is {s : State} {e : Nat} (which : Entries s e) (fuel : Nat) : ∃ x : NumberCodes.State,
    (numbered fuel s).codes = (NumberCodes.run fuel { x with symbols := s.symbols, n := s.n, lengths := s.lengths, limit := 15, counts := s.counts, codes := s.codes, size := ((2 ^ e : Nat) : Int) }).codes ∧
    (numbered fuel s).b = s.b ∧ (numbered fuel s).memory = s.memory ∧ (numbered fuel s).symbols = s.symbols ∧ (numbered fuel s).n = s.n ∧ (numbered fuel s).lengths = s.lengths ∧ (numbered fuel s).size = s.size := by
  rcases which with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · have : (s.entries == 256) = true := by rw [h]; rfl
    rw [show numbered fuel s = _ from if_pos this]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have no : ¬ (s.entries == 256) = true := by rw [h]; decide
    have yes : (s.entries == 512) = true := by rw [h]; rfl
    rw [show numbered fuel s = _ from (if_neg no).trans (if_pos yes)]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have no : ¬ (s.entries == 256) = true := by rw [h]; decide
    have also : ¬ (s.entries == 512) = true := by rw [h]; decide
    rw [show numbered fuel s = _ from (if_neg no).trans (if_neg also)]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **A complete code of two symbols and more** -/
theorem complete_there {s : State} {n q size most e fuel : Nat} {uses : Nat → Nat} {start : Pointer} {v : Nat → Bool} (which : Entries s e) (number : s.n = n) (size' : s.size = size) (two : 2 ≤ n)
    (many : n ≤ size) (larger : size ≤ most) (sizes : most ≤ 1304) (fits : size ≤ 2 ^ e) (order : ∀ p q, p < q → q < n → s.symbols p < s.symbols q) (inside : ∀ p < n, s.symbols p < size)
    (all : ∀ v < size, uses v ≠ 0 → ∃ p < n, s.symbols p = v) (weight : sumTo s.some n < 2 ^ 32 - 1) (before : Wrote start s.memory s.b q v) (used : s.b.used ≤ 24) (enough : 2000 ≤ fuel) :
    ∃ v' stop code, CodeThere start (headed fuel (numbered fuel (measured fuel s))).memory (headed fuel (numbered fuel (measured fuel s))).b q v (headed fuel (numbered fuel (measured fuel s))).codes uses size most v' stop code := by
  have small : e ≤ 11 := by rcases which with h | h | h <;> omega
  generalize hx : MakeLengths.run fuel { s.makeLengths with uses := s.some, n := s.n, room := 2048, limit := 15, lengths := s.lengths, counts := s.counts } = x
  obtain ⟨long, counts, complete, -⟩ := MakeLengths.made (a := { s.makeLengths with uses := s.some, n := s.n, room := 2048, limit := 15, lengths := s.lengths, counts := s.counts }) (most := 15) (n := n)
    (fuel := fuel) ⟨rfl, number, Or.inr rfl, two, by omega, by omega, Or.inr rfl, by (try simp only); omega,
      fun p hp => by have := sumTo_has (f := s.some) hp; (try simp only at *); omega, weight⟩ enough
  rw [hx] at long counts complete
  obtain ⟨m, hm⟩ : ∃ m, measured fuel s = m := ⟨_, rfl⟩
  have is : m.symbols = s.symbols ∧ m.n = s.n ∧ m.size = s.size ∧ m.lengths = x.lengths ∧ m.counts = x.counts ∧ m.b = s.b ∧ m.memory = s.memory ∧ m.entries = s.entries := by
    subst hm; subst hx; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [hm]
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩ := is
  obtain ⟨y, c1, c2, c3, c4, c5, c6, c7⟩ := numbered_is (s := m) (e := e) (by unfold Entries at which ⊢; rw [i8]; exact which) fuel
  have entries := NumberCodes.numbers (a := { y with symbols := m.symbols, n := m.n, lengths := m.lengths, limit := 15, counts := m.counts, codes := m.codes, size := ((2 ^ e : Nat) : Int) })
    (n := n) (d := 4) (e := e) (fuel := fuel) (i2.trans number) (by decide) rfl (by omega) rfl (by omega) (by (try simp only); rw [i1]; exact order)
    (fun p hp => by have := inside p hp; (try simp only); rw [i1]; omega) (fun p hp => by have := long p hp; (try simp only); rw [i4]; omega)
    (fun v h1 h2 => by (try simp only); rw [i4, i5]; exact Nat.le_of_eq (counts v h1 (by omega))) (fun v h1 h2 => by (try simp only); rw [i5]; exact codes_fit complete h1 (by omega)) enough
  rw [← c1] at entries
  obtain ⟨d, hd⟩ : ∃ d, numbered fuel m = d := ⟨_, rfl⟩
  rw [hd] at c1 c2 c3 c4 c5 c6 c7 entries ⊢
  replace entries : ∀ p < n, d.codes (s.symbols p) = ordered (Followed.start x.counts (x.lengths p) + tally x.lengths (x.lengths p) p) (x.lengths p) := by
    intro p hp
    have := entries p hp
    replace this : d.codes (m.symbols p) = ordered (Followed.start m.counts (m.lengths p) + tally m.lengths (m.lengths p) p) (m.lengths p) := this
    rw [i1, i4, i5] at this; exact this
  obtain ⟨code, tree, reads⟩ := code_back (k := .webp) (s := s.symbols) (l := x.lengths) (c := x.counts) (codes := d.codes) (n := n) (size := most) (Or.inl rfl) two order (fun p hp => Nat.lt_of_lt_of_le (inside p hp) larger) long counts complete entries
  have length : ∀ p < n, d.codes (s.symbols p) >>> 16 = x.lengths p := fun p hp => by
    have := long p hp
    rw [entries p hp]; exact ordered_length (by omega)
  obtain ⟨v', stop, h1, h0, h2, h3, h4, h5⟩ := WriteLengths.written (a := { d.writeLengths with b := d.b, symbols := d.symbols, n := d.n, lengths := d.lengths, size := d.size, memory := d.memory })
    (n := n) (q := q) (size := size) (most := most) (fuel := fuel) (c := x.counts) (start := start) (v := v) (by (try simp only); rw [c5, i2]; exact number) (by (try simp only); rw [c7, i3]; exact size') two larger sizes
    (by (try simp only); rw [c4, i1]; exact order) (by (try simp only); rw [c4, i1]; exact inside) (by (try simp only); rw [c6, i4]; exact long) (by (try simp only); rw [c6, i4]; exact counts) complete
    (by (try simp only); rw [c2, c3, i6, i7]; exact before) (by (try simp only); rw [c2, i6]; exact used) enough
  refine ⟨v', stop, code, h1, h0, h2, h3, h4, fun f i file => h5 f i code file ?_, fun w hw used' => ?_⟩
  · (try simp only); rw [c4, c6, i1, i4]; exact tree
  · obtain ⟨p, hp, rfl⟩ := all w hw used'
    show d.codes _ >>> 16 ≤ 15 ∧ d.codes _ &&& 65535 < 2 ^ (d.codes _ >>> 16) ∧ ∀ (f : File) (i : Nat), (∀ j < d.codes (s.symbols p) >>> 16, lowBit f (i + j) = .ok ((d.codes (s.symbols p) &&& 65535).testBit j).toNat) →
      code.read f i = .ok (s.symbols p, i + d.codes (s.symbols p) >>> 16)
    have l := long p hp
    rw [length p hp]
    refine ⟨l.2, ?_, fun f i bits => reads p hp f i bits⟩
    have := codes_fit complete l.1 l.2
    have := counts _ l.1 l.2
    have := tally_less (z := x.lengths) (x := x.lengths p) hp rfl
    rw [entries p hp, ordered_value (by omega) (by omega)]
    exact reverse_lt _ _

/-- What the first three bits say: one or two symbols, and whether the first one has 8 bits -/
def kindBits (n : Int) (w : Nat) : Nat := ((Int.bmod (((1 ||| (((n - 1) * 2 ^ 1) % 2 ^ 32).toNat) : Nat) : Int) (2 ^ 32)) % 2 ^ 32).toNat ||| ((w <<< 2) % 2 ^ 32)
def wideBits (w : Nat) : Nat := (((if (w != 0) then 8 else 1) : Int) % 2 ^ 32).toNat

theorem kindBits_one : ∀ w ≤ 1, kindBits 1 w = 1 + 4 * w := by decide
theorem kindBits_two : ∀ w ≤ 1, kindBits 2 w = 3 + 4 * w := by decide
theorem wideBits_is : ∀ w ≤ 1, wideBits w = 1 + 7 * w := by decide

theorem slot {s : State} {e x : Nat} (which : Entries s e) (h : x < 2 ^ e) : x &&& ((s.entries - 1) % 2 ^ 32).toNat = x := by
  rcases which with ⟨rfl, is⟩ | ⟨rfl, is⟩ | ⟨rfl, is⟩ <;> rw [is]
  · exact (Nat.and_two_pow_sub_one_eq_mod x 8).trans (Nat.mod_eq_of_lt h)
  · exact (Nat.and_two_pow_sub_one_eq_mod x 9).trans (Nat.mod_eq_of_lt h)
  · exact (Nat.and_two_pow_sub_one_eq_mod x 11).trans (Nat.mod_eq_of_lt h)

theorem slot_two {s : State} {e x : Nat} (which : Entries s e) (h : x < 2 ^ e) :
    (Int.bmod ((((((x : Nat) : Int) % 2 ^ 32).toNat &&& ((s.entries - 1) % 2 ^ 32).toNat) : Nat) : Int) (2 ^ 32)).toNat = x := by
  have : ∀ e ≤ 16, x < 2 ^ e → (Int.bmod ((((((x : Nat) : Int) % 2 ^ 32).toNat &&& ((((2 ^ e : Nat) : Int) - 1) % 2 ^ 32).toNat) : Nat) : Int) (2 ^ 32)).toNat = x := by
    intro e few h
    have := Nat.two_pow_pos e
    rw [masked_by h few (by omega)]; rfl
  rcases which with ⟨rfl, is⟩ | ⟨rfl, is⟩ | ⟨rfl, is⟩ <;> rw [is]
  · exact this 8 (by decide) h
  · exact this 9 (by decide) h
  · exact this 11 (by decide) h

theorem simple_one {s : State} (h : s.n = 1) :
    (simple s).codes = (fun v => if v = (s.symbols 0 &&& ((s.entries - 1) % 2 ^ 32).toNat) then 0 else s.codes v) ∧
    (simple s).memory = (spill s.memory (put (put s.b (kindBits 1 (decide (s.symbols 0 > 1)).toNat) 3) (s.symbols 0) (wideBits (decide (s.symbols 0 > 1)).toNat))).1 ∧
    (simple s).b = (spill s.memory (put (put s.b (kindBits 1 (decide (s.symbols 0 > 1)).toNat) 3) (s.symbols 0) (wideBits (decide (s.symbols 0 > 1)).toNat))).2 := by
  cases s; simp only at h; subst h
  exact ⟨rfl, rfl, rfl⟩

theorem simple_two {s : State} (h : s.n = 2) :
    (simple s).codes = (fun v => if v = (Int.bmod (((((((s.symbols 1) : Nat) : Int) % 2 ^ 32).toNat &&& ((s.entries - 1) % 2 ^ 32).toNat) : Nat) : Int) (2 ^ 32)).toNat then 65537 else
      if v = (s.symbols 0 &&& ((s.entries - 1) % 2 ^ 32).toNat) then 65536 else s.codes v) ∧
    (simple s).memory = (spill s.memory (put (put (put s.b (kindBits 2 (decide (s.symbols 0 > 1)).toNat) 3) (s.symbols 0) (wideBits (decide (s.symbols 0 > 1)).toNat)) (s.symbols 1) 8)).1 ∧
    (simple s).b = (spill s.memory (put (put (put s.b (kindBits 2 (decide (s.symbols 0 > 1)).toNat) 3) (s.symbols 0) (wideBits (decide (s.symbols 0 > 1)).toNat)) (s.symbols 1) 8)).2 := by
  cases s; simp only at h; subst h
  exact ⟨rfl, rfl, rfl⟩

/-- A code with a single symbol, which takes no bits -/
theorem one_code {s size : Nat} (h : s < size) : codeOf ((List.range size).map fun v => if [s].contains v then 1 else 0) = .ok (.symbol s) := by
  have list := listed_is (s := fun _ => s) (l := fun _ => 1) (b := fun v => if [s].contains v then 1 else 0) (n := 1) (size := size) (fun p q h1 h2 => by omega)
    (fun p _ => by simp) (fun v h => by have := h 0 (by omega); simp; exact fun e => this e.symm)
  have tree := webp_one (size := size) (s := s) (n := 1) ⟨by simpa using h, by simp, by simp⟩ (by decide)
  rw [show tableOf (fun _ => s) (fun _ => 1) 1 = [(s, 1)] from rfl] at list
  rw [list] at tree; exact tree

/-- The first three bits, and the first symbol -/
theorem wide_bits {first : Nat} (low : first < 256) : (decide (first > 1)).toNat ≤ 1 ∧ first < 2 ^ (1 + 7 * (decide (first > 1)).toNat) := by
  by_cases h : first > 1
  · simp only [h, decide_true, Bool.toNat_true]; exact ⟨by omega, by omega⟩
  · simp only [h, decide_false, Bool.toNat_false]; exact ⟨by omega, by omega⟩

theorem one_there {s : State} {q size most e : Nat} {uses : Nat → Nat} {start : Pointer} {v : Nat → Bool} (which : Entries s e) (number : s.n = 1) (inside : s.symbols 0 < size) (low : s.symbols 0 < 256) (larger : size ≤ most)
    (fits : size ≤ 2 ^ e) (all : ∀ v < size, uses v ≠ 0 → s.symbols 0 = v) (before : Wrote start s.memory s.b q v) (used : s.b.used ≤ 24) :
    ∃ v' stop code, CodeThere start (simple s).memory (simple s).b q v (simple s).codes uses size most v' stop code := by
  obtain ⟨c, m, b⟩ := simple_one number
  obtain ⟨w1, small⟩ := wide_bits low
  rw [slot which (by omega)] at c
  generalize (decide (s.symbols 0 > 1)).toNat = w at m b w1 small
  rw [kindBits_one w w1, wideBits_is w w1] at m b
  have p1 := before.put (x := 1 + 4 * w) (c := 3) (by omega) (by omega)
  have u1 : (put s.b (1 + 4 * w) 3).used = s.b.used + 3 := WriteLengths.put_total (by omega)
  have p2 := p1.put small (by omega)
  have u2 : (put (put s.b (1 + 4 * w) 3) (s.symbols 0) (1 + 7 * w)).used = s.b.used + 3 + (1 + 7 * w) := by rw [WriteLengths.put_total (by omega), u1]
  have p3 := p2.spill (by omega)
  rw [← m, ← b] at p3
  refine ⟨_, _, .symbol (s.symbols 0), by omega, by omega, p3, ?_, fun i hi => ?_, fun f i file => ?_, fun x hx used' => ?_⟩
  · rw [b]; exact Nat.and_le_right
  · simp only [behind, show i < q + 3 by omega, hi, if_true]
  · have h1 := (Holds.new v q 3 (1 + 4 * w)).keep (Nat.le_refl _) (s.symbols 0)
    have h2 := Holds.new (behind q v (1 + 4 * w)) (q + 3) (1 + 7 * w) (s.symbols 0)
    have a := h1.split (c := 1) (d := 2)
    have d := a.2.split (c := 1) (d := 1)
    rw [show (1 + 4 * w) % 2 ^ 1 = 1 by omega] at a
    rw [show (1 + 4 * w) / 2 ^ 1 % 2 ^ 1 = 0 by omega, show (1 + 4 * w) / 2 ^ 1 / 2 ^ 1 = w by omega] at d
    have r1 := file.number a.1 (Nat.le_refl _) (by omega) (by decide)
    have r2 := file.number d.1 (by omega) (by omega) (by decide)
    have r3 := file.number d.2 (by omega) (by omega) (by omega)
    have r4 := file.number h2 (by omega) (by omega) small
    have := simple_read (f := f) (i := i) (m := 0) (wide := w) (first := s.symbols 0) (second := 0) (size := most) (code := .symbol (s.symbols 0)) (by decide)
      (by rw [show i = i + (q - q) by omega]; exact r1) (by rw [show i + 1 = i + (q + 1 - q) by omega]; exact r2) (by rw [show i + 1 + 1 = i + (q + 1 + 1 - q) by omega]; exact r3)
      (by rw [show i + 1 + 1 + 1 = i + (q + 3 - q) by omega]; exact r4) (fun h => absurd h (by decide)) (by omega) (fun h => absurd h (by decide)) (by rw [if_neg (by decide)]; exact one_code (by omega))
    rw [show i + 3 + (1 + 7 * w) + 8 * 0 = i + (q + 3 + (1 + 7 * w) - q) by omega] at this; exact this
  · obtain rfl := all x hx used'
    have zero : (simple s).codes (s.symbols 0) = 0 := by rw [c]; exact if_pos rfl
    rw [zero]
    exact ⟨by decide, by decide, fun f i _ => rfl⟩

theorem two_there {s : State} {q size most e : Nat} {uses : Nat → Nat} {start : Pointer} {v : Nat → Bool} (which : Entries s e) (number : s.n = 2) (order : s.symbols 0 < s.symbols 1) (inside : s.symbols 1 < size)
    (low : s.symbols 1 < 256) (larger : size ≤ most) (fits : size ≤ 2 ^ e) (all : ∀ v < size, uses v ≠ 0 → s.symbols 0 = v ∨ s.symbols 1 = v) (before : Wrote start s.memory s.b q v) (used : s.b.used ≤ 24) :
    ∃ v' stop code, CodeThere start (simple s).memory (simple s).b q v (simple s).codes uses size most v' stop code := by
  obtain ⟨c, m, b⟩ := simple_two number
  obtain ⟨w1, small⟩ := wide_bits (show s.symbols 0 < 256 by omega)
  rw [slot_two which (by omega), slot which (by omega)] at c
  generalize (decide (s.symbols 0 > 1)).toNat = w at m b w1 small
  rw [kindBits_two w w1, wideBits_is w w1] at m b
  have p1 := before.put (x := 3 + 4 * w) (c := 3) (by omega) (by omega)
  have u1 : (put s.b (3 + 4 * w) 3).used = s.b.used + 3 := WriteLengths.put_total (by omega)
  have p2 := p1.put small (by omega)
  have u2 : (put (put s.b (3 + 4 * w) 3) (s.symbols 0) (1 + 7 * w)).used = s.b.used + 3 + (1 + 7 * w) := by rw [WriteLengths.put_total (by omega), u1]
  have p3 := p2.put (x := s.symbols 1) (c := 8) (by omega) (by omega)
  have u3 : (put (put (put s.b (3 + 4 * w) 3) (s.symbols 0) (1 + 7 * w)) (s.symbols 1) 8).used = s.b.used + 3 + (1 + 7 * w) + 8 := by rw [WriteLengths.put_total (by omega), u2]
  have p4 := p3.spill (by omega)
  rw [← m, ← b] at p4
  -- Both codewords have one bit.
  have order' : ∀ p q, p < q → q < 2 → s.symbols p < s.symbols q := fun p q h1 h2 => by
    obtain rfl : p = 0 := by omega
    obtain rfl : q = 1 := by omega
    exact order
  have both : ∀ p < 2, p = 0 ∨ p = 1 := fun p hp => by omega
  have entry : ∀ p < 2, (simple s).codes (s.symbols p) = 65536 + p := by
    intro p hp
    rw [c]
    rcases both p hp with rfl | rfl
    · simp only [show s.symbols 0 ≠ s.symbols 1 by omega, if_false, if_true, Nat.add_zero]
    · simp only [if_true]
  obtain ⟨code, tree, reads⟩ := code_back (k := .webp) (s := s.symbols) (l := fun _ => 1) (c := fun x => if x = 1 then 2 else 0) (codes := (simple s).codes) (n := 2) (size := most) (Or.inl rfl)
    (Nat.le_refl _) order' (fun p hp => by rcases both p hp with rfl | rfl <;> omega) (fun _ _ => by decide) (fun x _ _ => by simp only [tally]; by_cases h : x = 1 <;> simp [h, eq_comm]) ⟨by decide, by decide⟩
    (fun p hp => by rw [entry p hp]; rcases both p hp with rfl | rfl <;> rfl)
  have list := listed_is (s := s.symbols) (l := fun _ => 1) (b := fun v => if [s.symbols 0, s.symbols 1].contains v then 1 else 0) (n := 2) (size := most) order'
    (fun p hp => by rcases both p hp with rfl | rfl <;> simp) (fun v h => by
      have h0 := h 0 (by omega)
      have h1 := h 1 (by omega)
      show (if [s.symbols 0, s.symbols 1].contains v then 1 else 0) = 0
      rw [if_neg]
      intro c
      simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at c
      rcases c with e | e
      · exact h0 e.symm
      · exact h1 e.symm)
  rw [list] at tree
  refine ⟨_, _, code, by omega, by omega, p4, ?_, fun i hi => ?_, fun f i file => ?_, fun x hx used' => ?_⟩
  · rw [b]; exact Nat.and_le_right
  · simp only [behind, show i < q + 3 + (1 + 7 * w) by omega, show i < q + 3 by omega, hi, if_true]
  · have h1 := ((Holds.new v q 3 (3 + 4 * w)).keep (Nat.le_refl _) (s.symbols 0)).keep (show q + 3 ≤ q + 3 + (1 + 7 * w) by omega) (s.symbols 1)
    have h2 := (Holds.new (behind q v (3 + 4 * w)) (q + 3) (1 + 7 * w) (s.symbols 0)).keep (Nat.le_refl _) (s.symbols 1)
    have h3 := Holds.new (behind (q + 3) (behind q v (3 + 4 * w)) (s.symbols 0)) (q + 3 + (1 + 7 * w)) 8 (s.symbols 1)
    have a := h1.split (c := 1) (d := 2)
    have d := a.2.split (c := 1) (d := 1)
    rw [show (3 + 4 * w) % 2 ^ 1 = 1 by omega] at a
    rw [show (3 + 4 * w) / 2 ^ 1 % 2 ^ 1 = 1 by omega, show (3 + 4 * w) / 2 ^ 1 / 2 ^ 1 = w by omega] at d
    have r1 := file.number a.1 (Nat.le_refl _) (by omega) (by decide)
    have r2 := file.number d.1 (by omega) (by omega) (by decide)
    have r3 := file.number d.2 (by omega) (by omega) (by omega)
    have r4 := file.number h2 (by omega) (by omega) small
    have r5 := file.number h3 (by omega) (by omega) (by omega)
    have := simple_read (f := f) (i := i) (m := 1) (wide := w) (first := s.symbols 0) (second := s.symbols 1) (size := most) (code := code) (by decide)
      (by rw [show i = i + (q - q) by omega]; exact r1) (by rw [show i + 1 = i + (q + 1 - q) by omega]; exact r2) (by rw [show i + 1 + 1 = i + (q + 1 + 1 - q) by omega]; exact r3)
      (by rw [show i + 1 + 1 + 1 = i + (q + 3 - q) by omega]; exact r4) (fun _ => by rw [show i + 1 + 1 + 1 + (1 + 7 * w) = i + (q + 3 + (1 + 7 * w) - q) by omega]; exact r5) (by omega) (fun _ => by omega)
      (by rw [if_pos rfl]; exact tree)
    rw [show i + 3 + (1 + 7 * w) + 8 * 1 = i + (q + 3 + (1 + 7 * w) + 8 - q) by omega] at this; exact this
  · have back : ∀ p < 2, (simple s).codes (s.symbols p) >>> 16 = 1 ∧ (simple s).codes (s.symbols p) &&& 65535 < 2 ^ 1 := fun p hp => by
      rw [entry p hp]; rcases both p hp with rfl | rfl <;> decide
    obtain ⟨p, hp, rfl⟩ : ∃ p < 2, s.symbols p = x := by
      rcases all x hx used' with h | h
      · exact ⟨0, by omega, h⟩
      · exact ⟨1, by omega, h⟩
    rw [(back p hp).1]
    exact ⟨by decide, (back p hp).2, fun f i bits => reads p hp f i bits⟩

/-- No symbol is used: this is a code for the symbol 0. -/
theorem none_there {s : State} {q size most : Nat} {uses : Nat → Nat} {start : Pointer} {v : Nat → Bool} (some : 1 ≤ most) (all : ∀ v < size, uses v = 0) (before : Wrote start s.memory s.b q v)
    (used : s.b.used ≤ 24) : ∃ v' stop code, CodeThere start (empty s).memory (empty s).b q v (empty s).codes uses size most v' stop code := by
  have p1 := before.put (x := 1) (c := 4) (by decide) (by omega)
  have u1 : (put s.b 1 4).used = s.b.used + 4 := WriteLengths.put_total (by omega)
  have p2 := p1.spill (by omega)
  refine ⟨_, _, .symbol 0, by omega, by omega, p2, ?_, fun i hi => ?_, fun f i file => ?_, fun x hx used' => absurd (all x hx) used'⟩
  · show (put s.b 1 4).used &&& 7 ≤ 7; exact Nat.and_le_right
  · simp only [behind, hi, if_true]
  · have h := Holds.new v q 4 1
    have a := h.split (c := 1) (d := 3)
    have d := a.2.split (c := 1) (d := 2)
    have g := d.2.split (c := 1) (d := 1)
    have r1 := file.number a.1 (Nat.le_refl _) (by omega) (by decide)
    have r2 := file.number d.1 (by omega) (by omega) (by decide)
    have r3 := file.number g.1 (by omega) (by omega) (by decide)
    have r4 := file.number g.2 (by omega) (by omega) (by decide)
    have := simple_read (f := f) (i := i) (m := 0) (wide := 0) (first := 0) (second := 0) (size := most) (code := .symbol 0) (by decide)
      (by rw [show i = i + (q - q) by omega]; exact r1) (by rw [show i + 1 = i + (q + 1 - q) by omega]; exact r2) (by rw [show i + 1 + 1 = i + (q + 1 + 1 - q) by omega]; exact r3)
      (by rw [show i + 1 + 1 + 1 = i + (q + 1 + 1 + 1 - q) by omega]; exact r4) (fun h => absurd h (by decide)) (by omega) (fun h => absurd h (by decide)) (by rw [if_neg (by decide)]; exact one_code (by omega))
    rw [show i + 3 + (1 + 7 * 0) + 8 * 0 = i + (q + 4 - q) by omega] at this; exact this

theorem partner_is {s : State} (h : s.n = 1) : (partner s).n = 2 ∧ (partner s).symbols 0 = 0 ∧ (partner s).symbols 1 = s.symbols 0 ∧ (partner s).some 0 = 0 ∧ (partner s).some 1 = s.some 0 ∧
    (partner s).b = s.b ∧ (partner s).memory = s.memory ∧ (partner s).size = s.size ∧ (partner s).entries = s.entries := by
  have yes : (s.n == 1) = true := by rw [h]; rfl
  rw [show partner s = _ from if_pos yes]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **write_any_code() writes a code with which a reader finds each used symbol**, whatever bits were there before, and nothing else. -/
theorem written {a : State} {q size most e fuel : Nat} {start : Pointer} {v : Nat → Bool} (which : Entries a e) (size' : a.size = size) (four : size % 4 = 0) (large : 1 ≤ size) (larger : size ≤ most) (sizes : most ≤ 1304) (fits : size ≤ 2 ^ e)
    (weight : sumTo a.uses size < 2 ^ 32 - 1) (before : Wrote start a.memory a.b q v) (used : a.b.used ≤ 24) (enough : 2000 ≤ fuel) :
    ∃ v' stop code, CodeThere start (run fuel a).memory (run fuel a).b q v (run fuel a).codes a.uses size most v' stop code := by
  obtain ⟨n, hn, list⟩ := FindSymbols.listed (a := { a.findSymbols with uses := a.uses, size := a.size, symbols := unknown "write_any_code.symbols", some := unknown "write_any_code.some" }) (size := size)
    (fuel := fuel) size' four (by omega) enough
  have is : (found fuel a).n = n ∧ FindSymbols.Listed a.uses (found fuel a).symbols (found fuel a).some n size ∧ (found fuel a).b = a.b ∧ (found fuel a).memory = a.memory ∧ (found fuel a).size = size ∧
      (found fuel a).entries = a.entries := ⟨hn, list, rfl, rfl, size', rfl⟩
  rw [run_is]
  generalize found fuel a = s at is ⊢
  obtain ⟨number, list, b, m, size'', entries⟩ := is
  replace which : Entries s e := by unfold Entries at which ⊢; rw [entries]; exact which
  rw [← b, ← m] at before
  rw [← b] at used
  have many := list.many
  have light : sumTo s.some n < 2 ^ 32 - 1 := by
    have := list.sum fun _ => 1
    simp only [Nat.mul_one] at this
    rw [← this]; exact weight
  by_cases none : n = 0
  · subst none
    rw [if_pos (by rw [number]; rfl)]
    exact none_there (by omega) (fun v hv => Classical.byContradiction fun h => by obtain ⟨p, hp, -⟩ := list.all v hv h; omega) before used
  rw [if_neg (by rw [number]; simp; omega)]
  by_cases one : n = 1
  · subst one
    have only : ∀ v < size, a.uses v ≠ 0 → s.symbols 0 = v := fun v hv u => by
      obtain ⟨p, hp, h⟩ := list.all v hv u
      obtain rfl : p = 0 := by omega
      exact h
    have inside := (list.inside 0 (by omega)).1
    by_cases low : s.symbols 0 < 256
    · rw [if_pos (by rw [number]; simp; omega)]
      exact one_there which number inside low larger fits only before used
    · rw [if_neg (by rw [number]; simp; omega)]
      obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := partner_is number
      have both : ∀ p < 2, p = 0 ∨ p = 1 := fun p hp => by omega
      refine complete_there (s := partner s) (n := 2) (by unfold Entries at which ⊢; rw [p9]; exact which) p1 (p8.trans size'') (Nat.le_refl _) (by omega) larger sizes fits (fun p q h1 h2 => ?_) (fun p hp => ?_)
        (fun v hv u => ⟨1, by omega, p3.trans (only v hv u)⟩) ?_ (by rw [p6, p7]; exact before) (by rw [p6]; exact used) enough
      · obtain rfl : p = 0 := by omega
        obtain rfl : q = 1 := by omega
        rw [p2, p3]; omega
      · rcases both p hp with rfl | rfl
        · rw [p2]; omega
        · rw [p3]; exact inside
      · simp only [sumTo] at light ⊢; rw [p4, p5]; omega
  · have same : partner s = s := by
      have no : ¬ (s.n == 1) = true := by rw [number]; simp; omega
      exact if_neg no
    rw [same]
    by_cases two : n = 2 ∧ s.symbols 1 < 256
    · obtain ⟨rfl, low⟩ := two
      rw [if_pos (by rw [number]; simp; omega)]
      exact two_there which number (list.order 0 1 (by omega) (by omega)) (list.inside 1 (by omega)).1 low larger fits (fun v hv u => by
        obtain ⟨p, hp, h⟩ := list.all v hv u
        rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
        · exact Or.inl h
        · exact Or.inr h) before used
    · rw [if_neg (by
        rw [number]
        intro h
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        obtain ⟨h1, h2⟩ := h
        have e : n = 2 := by omega
        subst e
        exact two ⟨rfl, by simp at h2; omega⟩)]
      exact complete_there which number size'' (by omega) many larger sizes fits list.order (fun p hp => (list.inside p hp).1) list.all light before used enough

end WriteAnyCode

end Kotsubu.Spec.Writer.Followed
