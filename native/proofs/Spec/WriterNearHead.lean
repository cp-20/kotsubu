import Spec.WriterNearTokens
import Spec.WriterTableFile

/-! # write_token_head() writes everything in front of the tokens

`WriteTokenHead.run` is the C function write_token_head() in native/vp8l.c, for a picture with a table of colors whose copies only come
from the row above or from the left. The colors in the file have another order than the indices of the tokens. So the function counts the
uses in the order of the file, writes a code for these, and gives each index the codeword of its number in the file. -/

namespace Kotsubu.Spec.Writer.Followed

open Vp8l (Code Group codeOf)

/-- put_near_codes() writes three codes that only have the symbol 0, and one with the symbols 0 and 1. -/
theorem near_there {start : Pointer} {memory : Memory} {b : Bits} {n : Nat} {v : Nat → Bool} (before : Wrote start memory b n v) (used : b.used ≤ 24) :
    ∃ v', Wrote start (putNearCodes memory b).1 (putNearCodes memory b).2 (n + 24) v' ∧ (putNearCodes memory b).2.used ≤ 7 ∧ (∀ i < n, v' i = v i) ∧
      Holds v' n 4 1 ∧ Holds v' (n + 4) 4 1 ∧ Holds v' (n + 8) 4 1 ∧ Holds v' (n + 12) 12 19 := by
  have u1 : (put b 1 4).used = b.used + 4 := WriteLengths.put_total (by omega)
  have u2 : (put (put b 1 4) 1 4).used = b.used + 8 := by rw [WriteLengths.put_total (by omega), u1]
  have u3 : (put (put (put b 1 4) 1 4) 1 4).used = b.used + 12 := by rw [WriteLengths.put_total (by omega), u2]
  have u4 : (put (put (put (put b 1 4) 1 4) 1 4) 19 12).used = b.used + 24 := by rw [WriteLengths.put_total (by omega), u3]
  have p1 := before.put (x := 1) (c := 4) (by decide) (by omega)
  have p2 := p1.put (x := 1) (c := 4) (by decide) (by omega)
  have p3 := p2.put (x := 1) (c := 4) (by decide) (by omega)
  have p4 := p3.put (x := 19) (c := 12) (by decide) (by omega)
  have p5 := p4.spill (by omega)
  refine ⟨_, p5, seven _, fun i hi => ?_, ?_, ?_, ?_, Holds.new _ (n + 4 + 4 + 4) 12 19⟩
  · simp only [behind, show i < n by omega, show i < n + 4 by omega, show i < n + 4 + 4 by omega, show i < n + 4 + 4 + 4 by omega, if_true]
  · exact (((Holds.new v n 4 1).keep (n := n + 4) (Nat.le_refl _) 1).keep (n := n + 4 + 4) (by omega) 1).keep (n := n + 4 + 4 + 4) (by omega) 19
  · exact ((Holds.new _ (n + 4) 4 1).keep (n := n + 4 + 4) (Nat.le_refl _) 1).keep (n := n + 4 + 4 + 4) (by omega) 19
  · exact (Holds.new _ (n + 4 + 4) 4 1).keep (n := n + 4 + 4 + 4) (Nat.le_refl _) 19

theorem near_is : codeOf ((List.range 40).map fun s => if [0, 1].contains s then 1 else 0) = .ok nearCode := by rfl

/-- **A reader gets the code of the two distances from the last of these bits.** -/
theorem near_reads {f : File} {i n stop p : Nat} {v : Nat → Bool} (file : InFile f i n stop v) (h : Holds v p 12 19) (low : n ≤ p) (high : p + 12 ≤ stop) :
    Reads f 40 (i + (p - n)) nearCode (i + (p + 12 - n)) := by
  have a := h.split (c := 1) (d := 11)
  have b := a.2.split (c := 1) (d := 10)
  have c := b.2.split (c := 1) (d := 9)
  have d := c.2.split (c := 1) (d := 8)
  have r1 := file.number a.1 (by omega) (by omega) (by decide)
  have r2 := file.number b.1 (by omega) (by omega) (by decide)
  have r3 := file.number c.1 (by omega) (by omega) (by decide)
  have r4 := file.number d.1 (by omega) (by omega) (by decide)
  have r5 := file.number d.2 (by omega) (by omega) (by decide)
  have := simple_read (f := f) (i := i + (p - n)) (m := 1) (wide := 0) (first := 0) (second := 1) (size := 40) (code := nearCode) (by decide) r1
    (by rw [show i + (p - n) + 1 = i + (p + 1 - n) by omega]; exact r2) (by rw [show i + (p - n) + 1 + 1 = i + (p + 1 + 1 - n) by omega]; exact r3)
    (by rw [show i + (p - n) + 1 + 1 + 1 = i + (p + 1 + 1 + 1 - n) by omega]; exact r4)
    (fun _ => by rw [show i + (p - n) + 1 + 1 + 1 + (1 + 7 * 0) = i + (p + 1 + 1 + 1 + 1 - n) by omega]; exact r5) (by decide) (fun _ => by decide) (by rw [if_pos rfl]; exact near_is)
  rw [show i + (p - n) + 3 + (1 + 7 * 0) + 8 * 1 = i + (p + 12 - n) by omega] at this
  exact this

/-- The number of a symbol in the file: an index gets the new numbers of its colors, and a length stays as it is. -/
def NewNumber (ranks : Nat → Nat) (b symbol y : Nat) : Prop := (symbol < 256 → ∃ x, Joined ranks b symbol 8 x ∧ y = x % 256) ∧ (256 ≤ symbol → y = symbol)

theorem NewNumber.same {ranks : Nat → Nat} {b symbol y z : Nat} (h : NewNumber ranks b symbol y) (g : NewNumber ranks b symbol z) : y = z := by
  by_cases low : symbol < 256
  · obtain ⟨x, h1, h2⟩ := h.1 low
    obtain ⟨x', g1, g2⟩ := g.1 low
    have : x = x' := Nat.eq_of_testBit_eq fun j => by rw [h1 j, g1 j]
    rw [h2, g2, this]
  · rw [h.2 (by omega), g.2 (by omega)]

theorem NewNumber.small {ranks : Nat → Nat} {b symbol y : Nat} (h : NewNumber ranks b symbol y) (low : symbol < 280) : y < 280 := by
  by_cases index : symbol < 256
  · obtain ⟨x, -, is⟩ := h.1 index; omega
  · rw [h.2 (by omega)]; exact low

/-- sorted_symbol() gives this number. -/
theorem SortedSymbol.gives {a : SortedSymbol.State} {b fuel : Nat} (bits : a.bits = b) (which : b = 1 ∨ b = 2 ∨ b = 4 ∨ b = 8) (small : ∀ i < 2 ^ b, a.ranks i < 2 ^ b) (enough : 8 ≤ fuel) :
    NewNumber a.ranks b a.symbol (SortedSymbol.run fuel a).result := by
  refine ⟨fun low => SortedSymbol.joined bits which small low enough, fun high => ?_⟩
  unfold SortedSymbol.run
  rw [if_pos (decide_eq_true high)]

namespace WriteTokenHead

/-- The uses in the order of the file -/
def counted (fuel : Nat) (s : State) : State := loop fuel more1 (step1 fuel) { s with sortedUses := fun _ => 0, sortedCodes := fun _ => 0, i := 0 }

/-- What write_table_head() gets -/
def headOf (s : State) : WriteTableHead.State := { s.writeTableHead with b := s.b, w := s.w, h := s.h, «opaque» := s.«opaque», colors := s.colors, count := s.count, memory := s.memory }

/-- The head of the file, and all codes -/
def coded (fuel : Nat) (s : State) : State :=
  let s := { s with writeTableHead := WriteTableHead.run fuel (headOf s) }
  let s := { s with memory := s.writeTableHead.memory }
  let s := { s with b := s.writeTableHead.b }
  let s := { s with b := (put s.b 0 3) }
  let s := { s with writeTokenCode := WriteTokenCode.run fuel { s.writeTokenCode with b := s.b, uses := s.sortedUses, size := 280, codes := s.sortedCodes, memory := s.memory } }
  let s := { s with memory := s.writeTokenCode.memory }
  let s := { s with b := s.writeTokenCode.b }
  let s := { s with sortedCodes := s.writeTokenCode.codes }
  let s := { s with size := s.writeTokenCode.result }
  let after := putNearCodes s.memory s.b
  let s := { s with memory := after.1 }
  let s := { s with b := after.2 }
  { s with i := 0 }

theorem run_is (fuel : Nat) (a : State) : run fuel a = { loop fuel more2 (step2 fuel) (coded fuel (counted fuel a)) with result := (loop fuel more2 (step2 fuel) (coded fuel (counted fuel a))).size } := rfl

/-- What the first loop leaves as it was -/
structure Rest (a s : State) : Prop where
  head : s.b = a.b ∧ s.memory = a.memory ∧ s.w = a.w ∧ s.h = a.h ∧ s.«opaque» = a.«opaque» ∧ s.colors = a.colors ∧ s.count = a.count
  ranks : s.ranks = a.ranks
  bits : s.bits = a.bits
  uses : s.uses = a.uses

/-- Each symbol that is used is also used with its number in the file. -/
theorem counted_is {a : State} {b fuel : Nat} (bits : a.bits = b) (which : b = 1 ∨ b = 2 ∨ b = 4 ∨ b = 8) (small : ∀ i < 2 ^ b, a.ranks i < 2 ^ b) (enough : 280 ≤ fuel) :
    Rest a (counted fuel a) ∧ sumTo (counted fuel a).sortedUses 280 ≤ sumTo a.uses 280 ∧ ∀ i < 280, a.uses i ≠ 0 → ∀ y, NewNumber a.ranks b i y → (counted fuel a).sortedUses y ≠ 0 := by
  have all := loop_keeps (more := more1) (step := step1 fuel)
    (fun s => Rest a s ∧ ∃ k : Nat, s.i = k ∧ k ≤ 280 ∧ sumTo s.sortedUses 280 ≤ sumTo a.uses k ∧ ∀ i < k, a.uses i ≠ 0 → ∀ y, NewNumber a.ranks b i y → s.sortedUses y ≠ 0)
    (fun s => (280 - s.i).toNat) (by
    rintro s ⟨rest, k, now, less, sum, each⟩ m
    simp only [more1, decide_eq_true_eq] at m
    have lt : k < 280 := by omega
    have at' : s.i.toNat = k := by omega
    have word : (s.i % 2 ^ 32).toNat = k := by omega
    by_cases none : a.uses k = 0
    · have skip : step1 fuel s = { s with i := s.i + 1 } := by
        have : ((s.uses s.i.toNat) != 0) = false := by rw [at', rest.uses, none]; rfl
        unfold step1
        rw [this]; rfl
      rw [skip]
      refine ⟨⟨⟨rest.head, rest.ranks, rest.bits, rest.uses⟩, k + 1, by show s.i + 1 = _; omega, by omega, ?_, fun i hi u y new => ?_⟩, by show (280 - (s.i + 1)).toNat < _; omega⟩
      · show sumTo s.sortedUses 280 ≤ sumTo a.uses k + a.uses k; omega
      · by_cases e : i = k
        · subst e; exact absurd none u
        · exact each i (by omega) u y new
    · obtain ⟨y, new, is⟩ : ∃ y, NewNumber a.ranks b k y ∧ step1 fuel s = { s with sortedSymbol := SortedSymbol.run fuel { s.sortedSymbol with symbol := (s.i % 2 ^ 32).toNat, ranks := s.ranks, bits := s.bits }, sortedUses := (fun j => if j = y then a.uses k else s.sortedUses j), i := s.i + 1 } := by
        have given := SortedSymbol.gives (a := { s.sortedSymbol with symbol := (s.i % 2 ^ 32).toNat, ranks := s.ranks, bits := s.bits }) (b := b) (fuel := fuel) (by show s.bits = _; rw [rest.bits, bits]) which
          (fun i hi => by show s.ranks i < _; rw [rest.ranks]; exact small i hi) (by omega)
        have given : NewNumber s.ranks b (s.i % 2 ^ 32).toNat _ := given
        rw [rest.ranks, word] at given
        refine ⟨_, given, ?_⟩
        have : ((s.uses s.i.toNat) != 0) = true := by rw [at', rest.uses]; exact bne_iff_ne.mpr none
        have go : step1 fuel s = { s with sortedSymbol := SortedSymbol.run fuel { s.sortedSymbol with symbol := (s.i % 2 ^ 32).toNat, ranks := s.ranks, bits := s.bits }, sortedUses := (fun j => if j = (SortedSymbol.run fuel { s.sortedSymbol with symbol := (s.i % 2 ^ 32).toNat, ranks := s.ranks, bits := s.bits }).result then s.uses s.i.toNat else s.sortedUses j), i := s.i + 1 } := by
          unfold step1
          rw [this]; rfl
        rw [go, at', rest.uses, rest.ranks, word]
      have inside := new.small lt
      have set := sumTo_set (f := s.sortedUses) (y := a.uses k) inside
      rw [is]
      refine ⟨⟨⟨rest.head, rest.ranks, rest.bits, rest.uses⟩, k + 1, by show s.i + 1 = _; omega, by omega, ?_, fun i hi u z other => ?_⟩, by show (280 - (s.i + 1)).toNat < _; omega⟩
      · show sumTo (fun j => if j = y then a.uses k else s.sortedUses j) 280 ≤ sumTo a.uses k + a.uses k; omega
      · show (if z = y then a.uses k else s.sortedUses z) ≠ 0
        by_cases e : z = y
        · rw [if_pos e]; exact none
        · rw [if_neg e]
          by_cases e' : i = k
          · subst e'; exact absurd (other.same new) e
          · exact each i (by omega) u z other)
    fuel { a with sortedUses := fun _ => 0, sortedCodes := fun _ => 0, i := 0 } ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, 0, rfl, Nat.zero_le _, by rw [sumTo_none fun _ _ => rfl]; exact Nat.zero_le _, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    (by show (280 - (0 : Int)).toNat ≤ _; omega)
  unfold counted
  generalize loop fuel more1 (step1 fuel) _ = s at all ⊢
  obtain ⟨⟨rest, k, now, less, sum, each⟩, stop⟩ := all
  simp only [more1, decide_eq_false_iff_not] at stop
  obtain rfl : k = 280 := by omega
  exact ⟨rest, sum, each⟩

/-- Each symbol gets the codeword of its number in the file. -/
theorem numbered_is {a : State} {b fuel : Nat} (begin : a.i = 0) (bits : a.bits = b) (which : b = 1 ∨ b = 2 ∨ b = 4 ∨ b = 8) (small : ∀ i < 2 ^ b, a.ranks i < 2 ^ b) (enough : 280 ≤ fuel) :
    (loop fuel more2 (step2 fuel) a).b = a.b ∧ (loop fuel more2 (step2 fuel) a).memory = a.memory ∧
      ∀ i < 280, a.uses i ≠ 0 → ∀ y, NewNumber a.ranks b i y → (loop fuel more2 (step2 fuel) a).codes i = a.sortedCodes y := by
  have all := loop_keeps (more := more2) (step := step2 fuel)
    (fun s => (s.b = a.b ∧ s.memory = a.memory ∧ s.ranks = a.ranks ∧ s.bits = a.bits ∧ s.uses = a.uses ∧ s.sortedCodes = a.sortedCodes) ∧
      ∃ k : Nat, s.i = k ∧ k ≤ 280 ∧ ∀ i < k, a.uses i ≠ 0 → ∀ y, NewNumber a.ranks b i y → s.codes i = a.sortedCodes y)
    (fun s => (280 - s.i).toNat) (by
    rintro s ⟨⟨h1, h2, ranks, bits', uses, codes⟩, k, now, less, each⟩ m
    simp only [more2, decide_eq_true_eq] at m
    have lt : k < 280 := by omega
    have at' : s.i.toNat = k := by omega
    have word : (s.i % 2 ^ 32).toNat = k := by omega
    by_cases none : a.uses k = 0
    · have skip : step2 fuel s = { s with i := s.i + 1 } := by
        have : ((s.uses s.i.toNat) != 0) = false := by rw [at', uses, none]; rfl
        unfold step2
        rw [this]; rfl
      rw [skip]
      refine ⟨⟨⟨h1, h2, ranks, bits', uses, codes⟩, k + 1, by show s.i + 1 = _; omega, by omega, fun i hi u y new => ?_⟩, by show (280 - (s.i + 1)).toNat < _; omega⟩
      by_cases e : i = k
      · subst e; exact absurd none u
      · exact each i (by omega) u y new
    · obtain ⟨y, new, is⟩ : ∃ y, NewNumber a.ranks b k y ∧ step2 fuel s = { s with sortedSymbol := SortedSymbol.run fuel { s.sortedSymbol with symbol := (s.i % 2 ^ 32).toNat, ranks := s.ranks, bits := s.bits }, codes := (fun j => if j = k then a.sortedCodes y else s.codes j), i := s.i + 1 } := by
        have given := SortedSymbol.gives (a := { s.sortedSymbol with symbol := (s.i % 2 ^ 32).toNat, ranks := s.ranks, bits := s.bits }) (b := b) (fuel := fuel) (by show s.bits = _; rw [bits', bits]) which
          (fun i hi => by show s.ranks i < _; rw [ranks]; exact small i hi) (by omega)
        have given : NewNumber s.ranks b (s.i % 2 ^ 32).toNat _ := given
        rw [ranks, word] at given
        refine ⟨_, given, ?_⟩
        have : ((s.uses s.i.toNat) != 0) = true := by rw [at', uses]; exact bne_iff_ne.mpr none
        have go : step2 fuel s = { s with sortedSymbol := SortedSymbol.run fuel { s.sortedSymbol with symbol := (s.i % 2 ^ 32).toNat, ranks := s.ranks, bits := s.bits }, codes := (fun j => if j = s.i.toNat then s.sortedCodes (SortedSymbol.run fuel { s.sortedSymbol with symbol := (s.i % 2 ^ 32).toNat, ranks := s.ranks, bits := s.bits }).result else s.codes j), i := s.i + 1 } := by
          unfold step2
          rw [this]; rfl
        rw [go, at', ranks, word, codes]
      rw [is]
      refine ⟨⟨⟨h1, h2, ranks, bits', uses, codes⟩, k + 1, by show s.i + 1 = _; omega, by omega, fun i hi u z other => ?_⟩, by show (280 - (s.i + 1)).toNat < _; omega⟩
      show (if i = k then a.sortedCodes y else s.codes i) = _
      by_cases e : i = k
      · subst e; rw [if_pos rfl, other.same new]
      · rw [if_neg e]; exact each i (by omega) u z other)
    fuel a ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, 0, begin, Nat.zero_le _, fun i hi => absurd hi (Nat.not_lt_zero i)⟩ (by rw [begin]; show (280 - (0 : Int)).toNat ≤ _; omega)
  generalize loop fuel more2 (step2 fuel) a = s at all ⊢
  obtain ⟨⟨rest, k, now, less, each⟩, stop⟩ := all
  simp only [more2, decide_eq_false_iff_not] at stop
  obtain rfl : k = 280 := by omega
  exact ⟨rest.1, rest.2.1, each⟩

/-- What is in front of the tokens: the head of a file with a table of colors, and codes with which a reader gets the number of each symbol that is used -/
structure There (start : Pointer) (memory : Memory) (b : Bits) (codes colors ranks uses : Nat → Nat) (w h alpha n size : Nat) (v : Nat → Bool) (q stop : Nat) (g : Group) : Prop where
  inside : q + 3 ≤ stop
  wrote : Wrote start memory b stop v
  used : b.used ≤ 7
  head : TableHead v colors w h alpha n q
  reads : ∀ (f : File) (i : Nat), InFile f i (q + 3) stop v → Vp8l.readGroup 0 f i = .ok (g, i + (stop - (q + 3))) ∧ Vp8l.strictGroup f 0 i = .ok (i + (stop - (q + 3)))
  empty : g.red = .symbol 0 ∧ g.blue = .symbol 0 ∧ g.alpha = .symbol 0
  near : g.distance = nearCode
  leads : ∀ i < 280, uses i ≠ 0 → ∀ y, NewNumber ranks size i y → codes i >>> 16 ≤ 15 ∧ codes i &&& 65535 < 2 ^ (codes i >>> 16) ∧
    ∀ (f : File) (p : Nat), (∀ j < codes i >>> 16, lowBit f (p + j) = .ok ((codes i &&& 65535).testBit j).toNat) → g.green.read f p = .ok (y, p + codes i >>> 16)

/-- **write_token_head() writes the head of the file and all codes.** -/
theorem written {a : State} {start : Pointer} {w h n b fuel : Nat} {v : Nat → Bool} (width : a.w = w) (height : a.h = h) (count : a.count = n) (sizes : 1 ≤ w ∧ w ≤ 8192 ∧ 1 ≤ h ∧ h ≤ 8192) (few : 1 ≤ n ∧ n ≤ 256)
    (bits : a.bits = b) (which : b = 1 ∨ b = 2 ∨ b = 4 ∨ b = 8) (small : ∀ i < 2 ^ b, a.ranks i < 2 ^ b) (weight : sumTo a.uses 280 < 2 ^ 32 - 1) (before : Wrote start a.memory a.b 0 v) (used : a.b.used = 0) (enough : 2000 ≤ fuel) :
    ∃ v' q stop g, There start (run fuel a).memory (run fuel a).b (run fuel a).codes a.colors a.ranks a.uses w h (!(a.opaque != 0)).toNat n b v' q stop g := by
  obtain ⟨rest, sum, each⟩ := counted_is (a := a) (fuel := fuel) bits which small (by omega)
  rw [run_is]
  generalize counted fuel a = s at rest sum each ⊢
  obtain ⟨⟨r1, r2, r3, r4, r5, r6, r7⟩, ranks, bits', uses⟩ := rest
  obtain ⟨v1, q, wrote, low, front, table⟩ := WriteTableHead.written (a := headOf s) (start := start) (w := w) (h := h) (n := n) (fuel := fuel) (v := v) (r3.trans width) (r4.trans height) (r7.trans count) sizes few
    (by show Wrote start s.memory s.b 0 v; rw [r1, r2]; exact before) (by show s.b.used = 0; rw [r1]; exact used) enough
  have front : TableFront v1 w h (!(s.opaque != 0)).toNat n := front
  have table : TableAt 52 v1 s.colors n q := table
  rw [r5] at front; rw [r6] at table
  have after := table.after
  have p1 := wrote.put (x := 0) (c := 3) (by decide) (by omega)
  have u1 : (put (WriteTableHead.run fuel (headOf s)).b 0 3).used = (WriteTableHead.run fuel (headOf s)).b.used + 3 := WriteLengths.put_total (by omega)
  have zero := Holds.new v1 q 3 0
  have old : ∀ i < q, behind q v1 0 i = v1 i := fun i hi => by simp only [behind, hi, if_true]
  have head : TableHead (behind q v1 0) a.colors w h (!(a.opaque != 0)).toNat n q := by
    refine ⟨front.agree fun i hi => old i (by omega), table.agree old, fun j hj => by rw [zero j (by omega)], fun j hj => ?_⟩
    rw [Nat.add_assoc, zero (2 + j) (by omega), Nat.zero_testBit, Nat.zero_testBit]
  generalize behind q v1 0 = v2 at p1 head
  obtain ⟨v3, p2, green, one⟩ := WriteAnyCode.written (a := { s.writeTokenCode.writeAnyCode with b := put (WriteTableHead.run fuel (headOf s)).b 0 3, uses := s.sortedUses, size := 280, codes := s.sortedCodes, entries := 512, memory := (WriteTableHead.run fuel (headOf s)).memory })
    (e := 9) (size := 280) (most := 280) (fuel := fuel) (q := q + 3) (v := v2) (start := start) (Or.inr (Or.inl ⟨rfl, rfl⟩)) rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by show sumTo s.sortedUses 280 < _; omega) p1 (by show (put (WriteTableHead.run fuel (headOf s)).b 0 3).used ≤ 24; omega) enough
  obtain ⟨v4, w4, u4, o4, z1, z2, z3, z4⟩ := near_there one.wrote (Nat.le_trans one.used (by decide))
  obtain ⟨t1, t2, t3⟩ := numbered_is (a := coded fuel s) (b := b) (fuel := fuel) rfl (bits'.trans bits) which (by show ∀ i < _, s.ranks i < _; rw [ranks]; exact small) (by omega)
  have t3 : ∀ i < 280, s.uses i ≠ 0 → ∀ y, NewNumber s.ranks b i y → (loop fuel more2 (step2 fuel) (coded fuel s)).codes i = _ := t3
  rw [uses, ranks] at t3
  have a1 := one.after
  have same : ∀ i < q + 3, v4 i = v2 i := fun i hi => by rw [o4 i (by omega)]; exact one.old i hi
  refine ⟨v4, q, p2 + 24, ⟨green, .symbol 0, .symbol 0, .symbol 0, nearCode⟩, by omega, ?_, ?_, head.agree same, fun f i file => ?_, ⟨rfl, rfl, rfl⟩, rfl, fun i hi u y new => ?_⟩
  · show Wrote start (loop fuel more2 (step2 fuel) (coded fuel s)).memory (loop fuel more2 (step2 fuel) (coded fuel s)).b _ _
    rw [t1, t2]; exact w4
  · show (loop fuel more2 (step2 fuel) (coded fuel s)).b.used ≤ 7
    rw [t1]; exact u4
  · have r0 := one.reads f i (file.front (by omega) fun j hj => o4 j hj)
    have r1 := zero_read (size := 256) file z1 (by omega) (by omega) (by decide)
    have r2 := zero_read (size := 256) file z2 (by omega) (by omega) (by decide)
    have r3 := zero_read (size := 256) file z3 (by omega) (by omega) (by decide)
    have r4 := near_reads file z4 (by omega) (by omega)
    rw [show p2 + 4 + 4 = p2 + 8 by omega] at r2
    rw [show p2 + 8 + 4 = p2 + 12 by omega] at r3
    rw [show p2 + 12 + 12 = p2 + 24 by omega] at r4
    exact five_codes (g := ⟨green, .symbol 0, .symbol 0, .symbol 0, nearCode⟩) r0 r1 r2 r3 r4
  · show (loop fuel more2 (step2 fuel) (coded fuel s)).codes i >>> 16 ≤ 15 ∧ _
    have is := t3 i hi u y new
    have := one.leads y (new.small hi) (each i hi u y new)
    show (loop fuel more2 (step2 fuel) (coded fuel s)).codes i >>> 16 ≤ 15 ∧ (loop fuel more2 (step2 fuel) (coded fuel s)).codes i &&& 65535 < 2 ^ ((loop fuel more2 (step2 fuel) (coded fuel s)).codes i >>> 16) ∧
      ∀ (f : File) (p : Nat), (∀ j < (loop fuel more2 (step2 fuel) (coded fuel s)).codes i >>> 16, lowBit f (p + j) = .ok (((loop fuel more2 (step2 fuel) (coded fuel s)).codes i &&& 65535).testBit j).toNat) → green.read f p = .ok (y, p + (loop fuel more2 (step2 fuel) (coded fuel s)).codes i >>> 16)
    rw [is]; exact this

end WriteTokenHead

end Kotsubu.Spec.Writer.Followed
