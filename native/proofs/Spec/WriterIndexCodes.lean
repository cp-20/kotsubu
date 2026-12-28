import Spec.WriterEntries
import Spec.WriterPlainRead

/-! # The codes for pictures with a table of colors

`WriteIndexCodes.run` is the C function write_index_codes() in native/vp8l-any.c. The writer counts the colors in the order of their
first use, and the file has them in another order. So the code is for the numbers in the file, and the table for writing leads from the
other number to it. Red, blue and alpha are always 0 and take no bits. -/

namespace Kotsubu.Spec.Writer.Followed

open Vp8l (Code Group)

/-- Place j of the table has the codeword with which a reader gets this symbol. It has c bits with the values x. -/
def Codeword (table : Nat → Nat) (j : Nat) (code : Code) (symbol : Nat) : Prop := ∃ c x, Entry (table j) c x ∧ c ≤ 15 ∧
  ∀ (f : File) (i : Nat), (∀ k < c, lowBit f (i + k) = .ok (x k).toNat) → code.read f i = .ok (symbol, i + c)

theorem Leads.codeword {codes uses table : Nat → Nat} {code : Code} {size s j : Nat} (h : Leads codes code uses size) (low : s < size) (some : uses s ≠ 0) (is : table j = entry (codes s)) :
    Codeword table j code s := by
  obtain ⟨few, small, reads⟩ := h s low some
  exact ⟨_, _, by rw [is]; exact entry_code few small, few, reads⟩

theorem sumTo_set {f : Nat → Nat} {w n y : Nat} (h : w < n) : sumTo (fun v => if v = w then y else f v) n + f w = sumTo f n + y := by
  have before : ∀ m, m ≤ w → sumTo (fun v => if v = w then y else f v) m = sumTo f m := fun m hm => sumTo_same fun j hj => if_neg (by omega)
  induction n with
  | zero => omega
  | succ n ih =>
    show sumTo _ n + (if n = w then y else f n) + f w = sumTo f n + f n + y
    by_cases e : n = w
    · subst e; rw [before n (Nat.le_refl _), if_pos rfl]; omega
    · have := ih (by omega); rw [if_neg e]; omega

theorem InFile.behind {f : File} {i n stop p : Nat} {v : Nat → Bool} (file : InFile f i n stop v) (low : n ≤ p) : InFile f (i + (p - n)) p stop v := fun j h1 h2 => by
  rw [show i + (p - n) + (j - p) = i + (j - n) by omega]; exact file j (by omega) h2

theorem InFile.front {f : File} {i n stop p : Nat} {v w : Nat → Bool} (file : InFile f i n stop v) (high : p ≤ stop) (same : ∀ j < p, v j = w j) : InFile f i n p w := fun j h1 h2 => by
  rw [file j h1 (by omega), same j h2]

/-- The code of the distances, and its entries -/
theorem WriteDistances.written {a : WriteDistances.State} {start : Pointer} {q fuel : Nat} {v : Nat → Bool} (weight : sumTo a.uses 40 < 2 ^ 32 - 1) (before : Wrote start a.memory a.b q v)
    (used : a.b.used ≤ 24) (enough : 2000 ≤ fuel) : ∃ codes v' stop code, CodeThere start (WriteDistances.run fuel a).memory (WriteDistances.run fuel a).b q v codes a.uses 40 40 v' stop code ∧
      ∀ j, (WriteDistances.run fuel a).entries j = if j < 40 then entry (codes j) else a.entries j := by
  obtain ⟨v', stop, code, there⟩ := WriteAnyCode.written (a := { a.writeTokenCode.writeAnyCode with b := a.b, uses := a.uses, size := 40, codes := fun _ => 0, entries := 512, memory := a.memory })
    (e := 9) (size := 40) (most := 40) (fuel := fuel) (Or.inr (Or.inl ⟨rfl, rfl⟩)) rfl (by decide) (by decide) (by decide) (by decide) (by decide) weight before used enough
  exact ⟨_, v', stop, code, there, fun j => FillEntries.filled (a := { a.fillEntries with codes := _, n := 40, entries := a.entries }) (n := 40) rfl (by omega) j⟩

/-- Three codes that only have the symbol 0 -/
theorem zeros_there {start : Pointer} {memory : Memory} {b : Bits} {n : Nat} {v : Nat → Bool} (before : Wrote start memory b n v) (used : b.used ≤ 24) :
    ∃ v', Wrote start (spill memory (putZeros b)).1 (spill memory (putZeros b)).2 (n + 12) v' ∧ (spill memory (putZeros b)).2.used ≤ 7 ∧ (∀ i < n, v' i = v i) ∧
      Holds v' n 4 1 ∧ Holds v' (n + 4) 4 1 ∧ Holds v' (n + 8) 4 1 := by
  have u1 : (put b 1 4).used = b.used + 4 := WriteLengths.put_total (by omega)
  have u2 : (put (put b 1 4) 1 4).used = b.used + 8 := by rw [WriteLengths.put_total (by omega), u1]
  have u3 : (put (put (put b 1 4) 1 4) 1 4).used = b.used + 12 := by rw [WriteLengths.put_total (by omega), u2]
  have p1 := before.put (x := 1) (c := 4) (by decide) (by omega)
  have p2 := p1.put (x := 1) (c := 4) (by decide) (by omega)
  have p3 := p2.put (x := 1) (c := 4) (by decide) (by omega)
  have p4 := p3.spill (by omega)
  refine ⟨_, p4, seven _, fun i hi => ?_, ((Holds.new v n 4 1).keep (n := n + 4) (Nat.le_refl _) 1).keep (n := n + 4 + 4) (by omega) 1, (Holds.new _ (n + 4) 4 1).keep (n := n + 4 + 4) (Nat.le_refl _) 1, Holds.new _ (n + 4 + 4) 4 1⟩
  simp only [behind, show i < n + 4 + 4 by omega, show i < n + 4 by omega, hi, if_true]

namespace WriteIndexCodes

/-- The uses in the order of the file -/
def counted (fuel : Nat) (s : State) : State := loop fuel more1 (step1 fuel) { s with sorted := fun _ => 0, codes := fun _ => 0, i := 0 }

/-- With those of the lengths -/
def joined (s : State) : State :=
  { s with sorted := fun «array index» => if 256 ≤ «array index» ∧ «array index» < 256 + 24 then (fun «array index» => s.uses (256 + «array index»)) («array index» - 256) else s.sorted «array index» }

/-- The code for green -/
def greened (fuel : Nat) (s : State) : State :=
  let s := { s with writeTokenCode := WriteTokenCode.run fuel { s.writeTokenCode with b := s.b, uses := s.sorted, size := 280, codes := s.codes, memory := s.memory } }
  let s := { s with memory := s.writeTokenCode.memory }
  let s := { s with b := s.writeTokenCode.b }
  let s := { s with codes := s.writeTokenCode.codes }
  let s := { s with bits := s.writeTokenCode.result }
  { s with i := 0 }

/-- The entries of the indices -/
def indexed (fuel : Nat) (s : State) : State := loop fuel more2 (step2 fuel) s

/-- The entries of the lengths, and the other codes -/
def ended (fuel : Nat) (s : State) : State :=
  let s := { s with fillEntries := FillEntries.run fuel { s.fillEntries with codes := (fun «array index» => s.codes (256 + «array index»)), n := 24, entries := (fun «array index» => s.table (256 + «array index»)) } }
  let s := { s with table := fun «array index» => if 256 ≤ «array index» then s.fillEntries.entries («array index» - 256) else s.table «array index» }
  let s := { s with b := (putZeros s.b) }
  let after := spill s.memory s.b
  let s := { s with memory := after.1 }
  let s := { s with b := after.2 }
  let s := { s with writeDistances := WriteDistances.run fuel { s.writeDistances with b := s.b, uses := s.fars, entries := (fun «array index» => s.table (2072 + «array index»)), memory := s.memory } }
  let s := { s with memory := s.writeDistances.memory }
  let s := { s with b := s.writeDistances.b }
  let s := { s with table := fun «array index» => if 2072 ≤ «array index» then s.writeDistances.entries («array index» - 2072) else s.table «array index» }
  { s with result := ((s.bits + s.writeDistances.result) % 2 ^ 32) }

theorem run_is (fuel : Nat) (a : State) : run fuel a = ended fuel (indexed fuel (greened fuel (joined (counted fuel a)))) := rfl

/-- What the first loop leaves as it was -/
structure Rest (a s : State) : Prop where
  b : s.b = a.b
  memory : s.memory = a.memory
  uses : s.uses = a.uses
  fars : s.fars = a.fars
  symbols : s.symbols = a.symbols
  table : s.table = a.table

/-- No use gets lost in the new order. -/
theorem counted_is {a : State} {fuel : Nat} (inside : ∀ i < 256, a.symbols i < 256) (weight : sumTo a.uses 256 < 2 ^ 32) (enough : 256 ≤ fuel) :
    Rest a (counted fuel a) ∧ (counted fuel a).codes = (fun _ => 0) ∧ sumTo (counted fuel a).sorted 256 = sumTo a.uses 256 ∧ ∀ i < 256, a.uses i ≤ (counted fuel a).sorted (a.symbols i) := by
  have all := loop_keeps (more := more1) (step := step1 fuel)
    (fun s => Rest a s ∧ s.codes = (fun _ => 0) ∧ ∃ k : Nat, s.i = k ∧ k ≤ 256 ∧ sumTo s.sorted 256 = sumTo a.uses k ∧ ∀ i < k, a.uses i ≤ s.sorted (a.symbols i)) (fun s => (256 - s.i).toNat) (by
    rintro s ⟨rest, codes, k, now, less, sum, each⟩ m
    simp only [more1, decide_eq_true_eq] at m
    have lt : k < 256 := by omega
    have at' : s.i.toNat = k := by omega
    have new : (step1 fuel s).sorted = fun j => if j = a.symbols k then (s.sorted (a.symbols k) + a.uses k) % 2 ^ 32 else s.sorted j := by
      show (fun j => if j = s.symbols s.i.toNat then (s.sorted (s.symbols s.i.toNat) + s.uses s.i.toNat) % 2 ^ 32 else s.sorted j) = _
      rw [at', rest.symbols, rest.uses]
    have have1 : s.sorted (a.symbols k) ≤ sumTo s.sorted 256 := sumTo_has (inside k lt)
    have have2 : sumTo a.uses k + a.uses k ≤ sumTo a.uses 256 := sumTo_small (f := a.uses) (m := k + 1) (by omega)
    have exact' : (s.sorted (a.symbols k) + a.uses k) % 2 ^ 32 = s.sorted (a.symbols k) + a.uses k := Nat.mod_eq_of_lt (by omega)
    rw [exact'] at new
    refine ⟨⟨⟨rest.b, rest.memory, rest.uses, rest.fars, rest.symbols, rest.table⟩, codes, k + 1, by show s.i + 1 = _; omega, by omega, ?_, fun i hi => ?_⟩, by show (256 - (s.i + 1)).toNat < _; omega⟩
    · rw [new]
      have := sumTo_set (f := s.sorted) (y := s.sorted (a.symbols k) + a.uses k) (inside k lt)
      show _ = sumTo a.uses k + a.uses k
      omega
    · rw [new]
      show _ ≤ if a.symbols i = a.symbols k then _ else _
      by_cases e : i = k
      · subst e; rw [if_pos rfl]; omega
      · have := each i (by omega)
        by_cases same : a.symbols i = a.symbols k
        · rw [if_pos same]; rw [same] at this; omega
        · rw [if_neg same]; exact this)
    fuel { a with sorted := fun _ => 0, codes := fun _ => 0, i := 0 } ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, 0, rfl, Nat.zero_le _, sumTo_none fun _ _ => rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    (by show (256 - (0 : Int)).toNat ≤ _; omega)
  show Rest a (loop fuel more1 (step1 fuel) _) ∧ (loop fuel more1 (step1 fuel) _).codes = _ ∧ sumTo (loop fuel more1 (step1 fuel) _).sorted 256 = _ ∧ ∀ i < 256, _ ≤ (loop fuel more1 (step1 fuel) _).sorted _
  generalize loop fuel more1 (step1 fuel) _ = s at all
  obtain ⟨⟨rest, codes, k, now, less, sum, each⟩, stop⟩ := all
  simp only [more1, decide_eq_false_iff_not] at stop
  obtain rfl : k = 256 := by omega
  exact ⟨rest, codes, sum, each⟩

/-- Each index gets the entry of its number in the file. -/
theorem indexed_is {a : State} {fuel : Nat} (begin : a.i = 0) (enough : 256 ≤ fuel) :
    (indexed fuel a).b = a.b ∧ (indexed fuel a).memory = a.memory ∧ (indexed fuel a).fars = a.fars ∧ (indexed fuel a).codes = a.codes ∧
      ∀ j, (indexed fuel a).table j = if j < 256 then entry (a.codes (a.symbols j)) else a.table j := by
  have all := loop_keeps (more := more2) (step := step2 fuel)
    (fun s => (s.b = a.b ∧ s.memory = a.memory ∧ s.fars = a.fars ∧ s.codes = a.codes ∧ s.symbols = a.symbols) ∧ ∃ k : Nat, s.i = k ∧ k ≤ 256 ∧ ∀ j, s.table j = if j < k then entry (a.codes (a.symbols j)) else a.table j)
    (fun s => (256 - s.i).toNat) (by
    rintro s ⟨rest, k, now, less, done⟩ m
    simp only [more2, decide_eq_true_eq] at m
    refine ⟨⟨rest, k + 1, by show s.i + 1 = _; omega, by omega, fun j => ?_⟩, by show (256 - (s.i + 1)).toNat < _; omega⟩
    show (if j = s.i.toNat then entry (s.codes (s.symbols s.i.toNat)) else s.table j) = _
    rw [show s.i.toNat = k by omega, rest.2.2.2.1, rest.2.2.2.2, done j]
    by_cases e : j = k
    · subst e; rw [if_pos rfl, if_pos (by omega)]
    · by_cases l : j < k
      · rw [if_neg e, if_pos l, if_pos (by omega)]
      · rw [if_neg e, if_neg l, if_neg (by omega)])
    fuel a ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, 0, begin, Nat.zero_le _, fun j => by rw [if_neg (by omega)]⟩ (by rw [begin]; show (256 - (0 : Int)).toNat ≤ _; omega)
  unfold indexed
  generalize loop fuel more2 (step2 fuel) a = s at all ⊢
  obtain ⟨⟨rest, k, now, less, done⟩, stop⟩ := all
  simp only [more2, decide_eq_false_iff_not] at stop
  obtain rfl : k = 256 := by omega
  exact ⟨rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1, done⟩

/-- Behind q bits that stay, there is a group of codes for indices, lengths and distances, and the table leads to them. -/
structure There (start : Pointer) (memory : Memory) (b : Bits) (q : Nat) (v : Nat → Bool) (table first uses fars symbols : Nat → Nat) (v' : Nat → Bool) (stop : Nat) (g : Group) : Prop where
  after : q ≤ stop
  few : stop ≤ q + 40000
  wrote : Wrote start memory b stop v'
  used : b.used ≤ 7
  old : ∀ i < q, v' i = v i
  reads : ∀ (f : File) (i : Nat), InFile f i q stop v' → Vp8l.readGroup 0 f i = .ok (g, i + (stop - q)) ∧ Vp8l.strictGroup f 0 i = .ok (i + (stop - q))
  empty : g.red = .symbol 0 ∧ g.blue = .symbol 0 ∧ g.alpha = .symbol 0
  index : ∀ i < 256, uses i ≠ 0 → Codeword table i g.green (symbols i)
  length : ∀ i < 24, uses (256 + i) ≠ 0 → Codeword table (256 + i) g.green (256 + i)
  far : ∀ i < 40, fars i ≠ 0 → Codeword table (2072 + i) g.distance i
  others : ∀ j, 2112 ≤ j → table j = first j

/-- **write_index_codes() writes codes with which a reader finds each index, length and distance that is used.** -/
theorem written {a : State} {start : Pointer} {q fuel : Nat} {v : Nat → Bool} (inside : ∀ i < 256, a.symbols i < 256) (weight : sumTo a.uses 280 < 2 ^ 32 - 1) (weight' : sumTo a.fars 40 < 2 ^ 32 - 1)
    (before : Wrote start a.memory a.b q v) (used : a.b.used ≤ 24) (enough : 2000 ≤ fuel) :
    ∃ v' stop g, There start (run fuel a).memory (run fuel a).b q v (run fuel a).table a.table a.uses a.fars a.symbols v' stop g := by
  have part : sumTo a.uses 256 ≤ sumTo a.uses 280 := sumTo_small (by decide)
  obtain ⟨rest, codes, sum, each⟩ := counted_is (a := a) (fuel := fuel) inside (by omega) (by omega)
  rw [run_is]
  generalize counted fuel a = s at rest codes sum each ⊢
  -- The uses in the order of the file, with the lengths
  have low : ∀ j < 256, (joined s).sorted j = s.sorted j := fun j hj => if_neg (by omega)
  have high : ∀ j < 24, (joined s).sorted (256 + j) = a.uses (256 + j) := fun j hj => by
    show (if 256 ≤ 256 + j ∧ 256 + j < 256 + 24 then s.uses (256 + (256 + j - 256)) else _) = _
    rw [if_pos (by omega), rest.uses, show 256 + (256 + j - 256) = 256 + j by omega]
  have total : ∀ d ≤ 24, sumTo (joined s).sorted (256 + d) = sumTo a.uses (256 + d) := by
    intro d
    induction d with
    | zero => intro _; rw [Nat.add_zero, sumTo_same low]; exact sum
    | succ d ih => intro hd; show sumTo _ (256 + d) + (joined s).sorted (256 + d) = sumTo _ (256 + d) + a.uses (256 + d); rw [ih (by omega), high d (by omega)]
  have full := total 24 (Nat.le_refl _)
  obtain ⟨v1, p1, green, one⟩ := WriteAnyCode.written (a := { s.writeTokenCode.writeAnyCode with b := s.b, uses := (joined s).sorted, size := 280, codes := s.codes, entries := 512, memory := s.memory })
    (e := 9) (size := 280) (most := 280) (fuel := fuel) (q := q) (v := v) (start := start) (Or.inr (Or.inl ⟨rfl, rfl⟩)) rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by show sumTo (joined s).sorted (256 + 24) < _; rw [full]; exact weight) (by show Wrote start s.memory s.b q v; rw [rest.b, rest.memory]; exact before) (by show s.b.used ≤ 24; rw [rest.b]; exact used) enough
  have g1 : (greened fuel (joined s)).b = (WriteAnyCode.run fuel { s.writeTokenCode.writeAnyCode with b := s.b, uses := (joined s).sorted, size := 280, codes := s.codes, entries := 512, memory := s.memory }).b := rfl
  have g2 : (greened fuel (joined s)).memory = (WriteAnyCode.run fuel { s.writeTokenCode.writeAnyCode with b := s.b, uses := (joined s).sorted, size := 280, codes := s.codes, entries := 512, memory := s.memory }).memory := rfl
  have g3 : (greened fuel (joined s)).codes = (WriteAnyCode.run fuel { s.writeTokenCode.writeAnyCode with b := s.b, uses := (joined s).sorted, size := 280, codes := s.codes, entries := 512, memory := s.memory }).codes := rfl
  have g4 : (greened fuel (joined s)).i = 0 ∧ (greened fuel (joined s)).fars = a.fars ∧ (greened fuel (joined s)).symbols = a.symbols ∧ (greened fuel (joined s)).table = a.table := ⟨rfl, rest.fars, rest.symbols, rest.table⟩
  rw [← g1, ← g2, ← g3] at one
  generalize greened fuel (joined s) = t at one g4 ⊢
  obtain ⟨begin, tf, ts, tt⟩ := g4
  obtain ⟨i1, i2, i3, i4, i5⟩ := indexed_is (a := t) (fuel := fuel) begin (by omega)
  rw [ts, tt] at i5
  rw [← i1, ← i2, ← i4] at one
  rw [← i4] at i5
  rw [tf] at i3
  generalize indexed fuel t = u at one i3 i5 ⊢
  replace one : CodeThere start u.memory u.b q v u.codes (joined s).sorted 280 280 v1 p1 green := one
  -- The other codes
  obtain ⟨v2, w2, u2, o2, z1, z2, z3⟩ := zeros_there one.wrote (Nat.le_trans one.used (by decide))
  obtain ⟨codes3, v3, stop, dist, far, entries⟩ := WriteDistances.written (fuel := fuel)
    (a := { u.writeDistances with b := (spill u.memory (putZeros u.b)).2, uses := u.fars, entries := fun j => (fun j => if 256 ≤ j then (FillEntries.run fuel { u.fillEntries with codes := fun j => u.codes (256 + j), n := 24, entries := fun j => u.table (256 + j) }).entries (j - 256) else u.table j) (2072 + j), memory := (spill u.memory (putZeros u.b)).1 })
    (by show sumTo u.fars 40 < _; rw [i3]; exact weight') w2 (Nat.le_trans u2 (by decide)) enough
  have lengths := FillEntries.filled (a := { u.fillEntries with codes := fun j => u.codes (256 + j), n := 24, entries := fun j => u.table (256 + j) }) (n := 24) (fuel := fuel) rfl (by omega)
  have table : (ended fuel u).table = fun j => if 2072 ≤ j then (WriteDistances.run fuel { u.writeDistances with b := (spill u.memory (putZeros u.b)).2, uses := u.fars, entries := fun j => (fun j => if 256 ≤ j then (FillEntries.run fuel { u.fillEntries with codes := fun j => u.codes (256 + j), n := 24, entries := fun j => u.table (256 + j) }).entries (j - 256) else u.table j) (2072 + j), memory := (spill u.memory (putZeros u.b)).1 }).entries (j - 2072)
      else if 256 ≤ j then (FillEntries.run fuel { u.fillEntries with codes := fun j => u.codes (256 + j), n := 24, entries := fun j => u.table (256 + j) }).entries (j - 256) else u.table j := rfl
  have a1 := one.after; have a2 := far.after; have f1 := one.few; have f2 := far.few
  have t1 : ∀ j < 256, (ended fuel u).table j = entry (u.codes (a.symbols j)) := fun j hj => by
    rw [table]; show (if 2072 ≤ j then _ else if 256 ≤ j then _ else _) = _
    rw [if_neg (by omega), if_neg (by omega), i5 j, if_pos hj]
  have t2 : ∀ j < 24, (ended fuel u).table (256 + j) = entry (u.codes (256 + j)) := fun j hj => by
    rw [table]; show (if 2072 ≤ 256 + j then _ else if 256 ≤ 256 + j then _ else _) = _
    rw [if_neg (by omega), if_pos (by omega), lengths, if_pos (by omega)]
    show entry (u.codes (256 + (256 + j - 256))) = _
    rw [show 256 + (256 + j - 256) = 256 + j by omega]
  have t3 : ∀ j < 40, (ended fuel u).table (2072 + j) = entry (codes3 j) := fun j hj => by
    rw [table]; show (if 2072 ≤ 2072 + j then _ else _) = _
    rw [if_pos (by omega), entries, show 2072 + j - 2072 = j by omega, if_pos hj]
  have t4 : ∀ j, 2112 ≤ j → (ended fuel u).table j = a.table j := fun j hj => by
    rw [table]; show (if 2072 ≤ j then _ else _) = _
    rw [if_pos (by omega), entries, if_neg (by omega)]
    have big : 256 ≤ 2072 + (j - 2072) := by omega
    have behind' : ¬ 2072 + (j - 2072) - 256 < 24 := by omega
    have back : 256 + (2072 + (j - 2072) - 256) = j := by omega
    have not : ¬ j < 256 := by omega
    simp only [big, if_true, lengths, behind', if_false, back, i5 j, not]
  refine ⟨v3, stop, ⟨green, .symbol 0, .symbol 0, .symbol 0, dist⟩, by omega, by omega, far.wrote, far.used, fun i hi => ?_, fun f i file => ?_, ⟨rfl, rfl, rfl⟩, fun i hi u' => ?_, fun i hi u' => ?_, fun i hi u' => ?_, t4⟩
  · rw [far.old i (by omega), o2 i (by omega)]; exact one.old i hi
  · have r0 := one.reads f i (file.front (by omega) fun j hj => by rw [far.old j (by omega), o2 j hj])
    have both : InFile f i q (p1 + 12) v2 := file.front (by omega) fun j hj => far.old j hj
    have r1 := zero_read (size := 256) both z1 (by omega) (by omega) (by decide)
    have r2 := zero_read (size := 256) both z2 (by omega) (by omega) (by decide)
    have r3 := zero_read (size := 256) both z3 (by omega) (by omega) (by decide)
    have r4 := far.reads f _ (file.behind (p := p1 + 12) (by omega))
    rw [show p1 + 4 + 4 = p1 + 8 by omega] at r2
    rw [show p1 + 8 + 4 = p1 + 12 by omega] at r3
    rw [show i + (p1 + 12 - q) + (stop - (p1 + 12)) = i + (stop - q) by omega] at r4
    exact five_codes (g := ⟨green, .symbol 0, .symbol 0, .symbol 0, dist⟩) r0 r1 r2 r3 r4
  · have some : (joined s).sorted (a.symbols i) ≠ 0 := by rw [low _ (inside i hi)]; have := each i hi; omega
    exact one.leads.codeword (Nat.lt_of_lt_of_le (inside i hi) (by decide)) some (t1 i hi)
  · exact one.leads.codeword (by omega) (by rw [high i hi]; exact u') (t2 i hi)
  · exact far.leads.codeword hi (by show u.fars i ≠ 0; rw [i3]; exact u') (t3 i hi)

end WriteIndexCodes

end Kotsubu.Spec.Writer.Followed
