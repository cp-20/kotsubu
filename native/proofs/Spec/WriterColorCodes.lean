import Spec.WriterPlainRead
import Spec.WriterTop

/-! # The table of colors in a lossless WebP file

`WriteColors.run` is the C function write_colors() in native/vp8l.c. The file has the difference of each color to the one before, for
each channel. `there` says that the four codes for them are in the output, and then the codewords of each color. -/

namespace Kotsubu.Spec.Writer.Followed

open Vp8l (Code Group)
open Vp8lPlanPlain (Codes Codes.more mostOf place_up)

/-- The color before color i, or 0 -/
def previous (colors : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => colors i

/-- How much channel c of color i differs from that of the color before -/
def changeAt (colors : Nat → Nat) (i c : Nat) : Nat := (((colors i >>> channelShift[c]!) + (2 ^ 32 - (previous colors i >>> channelShift[c]!))) % 2 ^ 32) &&& 255

theorem change_small (colors : Nat → Nat) (i c : Nat) : changeAt colors i c < 256 := by
  unfold changeAt; have := Nat.and_le_right (n := ((colors i >>> channelShift[c]!) + (2 ^ 32 - (previous colors i >>> channelShift[c]!))) % 2 ^ 32) (m := 255); omega

/-- How often each difference occurs in the first n colors -/
def usesOf (colors : Nat → Nat) (n c v : Nat) : Nat := tally (fun j => changeAt colors j c) v n

theorem tally_most (z : Nat → Nat) (x n : Nat) : tally z x n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => simp only [tally]; split <;> omega

theorem uses_light {colors : Nat → Nat} {n c : Nat} (few : n ≤ 256) : sumTo (usesOf colors n c) 256 < 2 ^ 32 - 1 := by
  have := sumTo_less (f := usesOf colors n c) (g := fun _ => 256) (n := 256) fun j _ => Nat.le_trans (tally_most _ _ _) few
  rw [sumTo_times] at this
  omega

theorem used {colors : Nat → Nat} {n c i : Nat} (h : i < n) : usesOf colors n c (changeAt colors i c) ≠ 0 := by
  have := tally_less (z := fun j => changeAt colors j c) h rfl
  unfold usesOf; omega

namespace WriteColorCodes

/-- What the inner loop leaves as it was -/
structure Rest (a s : State) : Prop where
  b : s.b = a.b
  memory : s.memory = a.memory
  colors : s.colors = a.colors
  n : s.n = a.n
  codes : s.codes = a.codes
  c : s.c = a.c

/-- The uses of one channel -/
theorem counted {a s : State} {n c fuel : Nat} (number : a.n = n) (few : n ≤ 256) (channel : a.c = c) (none : a.uses c = fun _ => 0) (is : loop fuel more2 (step2 fuel) { a with last := 0, i := 0 } = s) (enough : n ≤ fuel) :
    Rest a s ∧ s.uses = fun c' => if c' = c then usesOf a.colors n c else a.uses c' := by
  have all := loop_keeps (more := more2) (step := step2 fuel)
    (fun s => Rest a s ∧ ∃ i : Nat, s.i = i ∧ i ≤ n ∧ s.last = previous a.colors i >>> channelShift[c]! ∧ s.uses = fun c' => if c' = c then usesOf a.colors i c else a.uses c') (fun s => (s.n - s.i).toNat) (by
    rintro s ⟨rest, i, now, less, last, uses⟩ m
    simp only [more2, decide_eq_true_eq] at m
    have n' := rest.n; have c' := rest.c
    have at' : s.i.toNat = i := by omega
    have ch : s.c.toNat = c := by omega
    have lt : i < n := by omega
    have x : (step2 fuel s).last = a.colors i >>> channelShift[c]! := by
      show s.colors s.i.toNat >>> channelShift[s.c.toNat]! = _
      rw [rest.colors, at', ch]
    have small : usesOf a.colors i c (changeAt a.colors i c) ≤ i := tally_most _ _ _
    refine ⟨⟨⟨rest.b, rest.memory, rest.colors, rest.n, rest.codes, rest.c⟩, i + 1, by show s.i + 1 = _; omega, by omega, x, ?_⟩, by show (s.n - (s.i + 1)).toNat < _; omega⟩
    have new : (step2 fuel s).uses = fun d => if d = s.c.toNat then fun e => if e = (((s.colors s.i.toNat >>> channelShift[s.c.toNat]!) + (2 ^ 32 - s.last)) % 2 ^ 32) &&& 255 then
        (s.uses s.c.toNat ((((s.colors s.i.toNat >>> channelShift[s.c.toNat]!) + (2 ^ 32 - s.last)) % 2 ^ 32) &&& 255) + 1) % 2 ^ 32 else s.uses s.c.toNat e else s.uses d := rfl
    rw [new, at', ch, rest.colors, last, uses]
    show (fun d => if d = c then fun e => if e = changeAt a.colors i c then ((if c = c then usesOf a.colors i c else a.uses c) (changeAt a.colors i c) + 1) % 2 ^ 32 else (if c = c then usesOf a.colors i c else a.uses c) e
      else if d = c then usesOf a.colors i c else a.uses d) = _
    funext d
    by_cases same : d = c
    · subst same
      simp only [if_true]
      funext e
      show _ = usesOf a.colors i d e + if changeAt a.colors i d = e then 1 else 0
      by_cases hit : e = changeAt a.colors i d
      · subst hit; rw [if_pos rfl, if_pos rfl]; exact Nat.mod_eq_of_lt (by omega)
      · rw [if_neg hit, if_neg fun h => hit h.symm]; rfl
    · simp only [same, if_false])
    fuel { a with last := 0, i := 0 } ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, 0, rfl, Nat.zero_le _, (Nat.zero_shiftRight _).symm, by
      funext d
      by_cases same : d = c
      · subst same; rw [if_pos rfl]; exact none
      · rw [if_neg same]⟩ (by show (a.n - 0).toNat ≤ _; omega)
  rw [is] at all
  obtain ⟨⟨rest, i, now, less, last, uses⟩, stop⟩ := all
  simp only [more2, decide_eq_false_iff_not] at stop
  have n' := rest.n
  obtain rfl : i = n := by omega
  exact ⟨rest, uses⟩

/-- In front of the first channel -/
def begun (a : State) : State := { a with uses := fun _ => fun _ => 0, codes := fun «array index» => if 0 ≤ «array index» ∧ «array index» < 0 + 4 then (fun _ => 0) else a.codes «array index», c := 0 }

theorem run_is (fuel : Nat) (a : State) : run fuel a = loop fuel more1 (step1 fuel) (begun a) := rfl

/-- **The four codes for the differences** -/
theorem written {a : State} {start : Pointer} {q n fuel : Nat} {v : Nat → Bool} (number : a.n = n) (few : n ≤ 256) (before : Wrote start a.memory a.b q v) (low : a.b.used ≤ 8) (enough : 2000 ≤ fuel) :
    ∃ v' place code, Codes start (run fuel a).memory (run fuel a).b q v (run fuel a).codes (usesOf a.colors n) 4 v' place code := by
  have all := loop_keeps (more := more1) (step := step1 fuel)
    (fun t => t.colors = a.colors ∧ t.n = a.n ∧ ∃ (k : Nat) (v' : Nat → Bool) (place : Nat → Nat) (code : Nat → Code), t.c = k ∧ k ≤ 4 ∧ (∀ c, k ≤ c → t.uses c = fun _ => 0) ∧
      Codes start t.memory t.b q v t.codes (usesOf a.colors n) k v' place code) (fun t => (4 - t.c).toNat) (by
    rintro t ⟨tc, tn, k, v', place, code, now, less, none, there⟩ m
    simp only [more1, decide_eq_true_eq] at m
    have lt : k < 4 := by omega
    obtain ⟨u, isu⟩ : ∃ u, loop fuel more2 (step2 fuel) { t with last := 0, i := 0 } = u := ⟨_, rfl⟩
    obtain ⟨rest, uses⟩ := counted (tn.trans number) few now (none k (Nat.le_refl _)) isu (by omega)
    rw [tc] at uses
    have at' : u.c.toNat = k := by have := rest.c; omega
    obtain ⟨w, stop, next, one⟩ := WriteAnyCode.written (a := { u.writeByteCode.writeAnyCode with b := u.b, uses := u.uses u.c.toNat, size := 256, codes := u.codes u.c.toNat, entries := 256, memory := u.memory })
      (start := start) (q := place k) (v := v') (e := 8) (size := 256) (most := mostOf k) (fuel := fuel) (Or.inl ⟨rfl, rfl⟩) rfl (by decide) (by decide) (by unfold mostOf; split <;> omega) (by unfold mostOf; split <;> omega) (by decide)
      (by show sumTo (u.uses u.c.toNat) 256 < _; rw [at', uses]; show sumTo (if k = k then _ else _) 256 < _; rw [if_pos rfl]; exact uses_light few)
      (by show Wrote start u.memory u.b _ _; rw [rest.b, rest.memory]; exact there.wrote) (by show u.b.used ≤ 24; rw [rest.b]; exact Nat.le_trans there.used (by decide)) enough
    have step : step1 fuel t = (let s := { u with writeByteCode := WriteByteCode.run fuel { u.writeByteCode with b := u.b, uses := (u.uses u.c.toNat), codes := (u.codes u.c.toNat), memory := u.memory } }
        let s := { s with memory := s.writeByteCode.memory }
        let s := { s with b := s.writeByteCode.b }
        let s := { s with codes := fun «array index» => if «array index» = s.c.toNat then s.writeByteCode.codes else s.codes «array index» }
        { s with c := (s.c + 1) }) := by rw [← isu]; rfl
    have new : (step1 fuel t).codes = fun c => if c = u.c.toNat then
        (WriteAnyCode.run fuel { u.writeByteCode.writeAnyCode with b := u.b, uses := u.uses u.c.toNat, size := 256, codes := u.codes u.c.toNat, entries := 256, memory := u.memory }).codes else u.codes c := by rw [step]; rfl
    have memory : (step1 fuel t).memory = (WriteAnyCode.run fuel { u.writeByteCode.writeAnyCode with b := u.b, uses := u.uses u.c.toNat, size := 256, codes := u.codes u.c.toNat, entries := 256, memory := u.memory }).memory := by rw [step]; rfl
    have bits : (step1 fuel t).b = (WriteAnyCode.run fuel { u.writeByteCode.writeAnyCode with b := u.b, uses := u.uses u.c.toNat, size := 256, codes := u.codes u.c.toNat, entries := 256, memory := u.memory }).b := by rw [step]; rfl
    have up : (step1 fuel t).c = u.c + 1 := by rw [step]
    have us : (step1 fuel t).uses = u.uses := by rw [step]
    have cs : (step1 fuel t).colors = u.colors ∧ (step1 fuel t).n = u.n := by rw [step]; exact ⟨rfl, rfl⟩
    have used : (WriteAnyCode.State.uses { u.writeByteCode.writeAnyCode with b := u.b, uses := u.uses u.c.toNat, size := 256, codes := u.codes u.c.toNat, entries := 256, memory := u.memory }) = usesOf a.colors n k := by
      show u.uses u.c.toNat = _
      rw [at', uses]; exact if_pos rfl
    rw [used] at one
    generalize WriteAnyCode.run fuel _ = x at one new memory bits
    rw [at'] at new
    have c' := rest.c
    refine ⟨⟨cs.1.trans (rest.colors.trans tc), cs.2.trans (rest.n.trans tn), k + 1, _, _, _, by rw [up]; omega, lt, fun c hc => ?_,
      there.more (codes' := (step1 fuel t).codes) (by rw [memory, bits, new]; simp only [if_true]; exact one) (fun c hc => by rw [new]; simp only [show c ≠ k by omega, if_false]; rw [rest.codes])⟩, by rw [up]; omega⟩
    rw [us, uses]
    show (if c = k then _ else _) = _
    rw [if_neg (by omega)]; exact none c (by omega))
    fuel (begun a)
    ⟨rfl, rfl, 0, v, fun _ => q, fun _ => default, rfl, by omega, fun _ _ => rfl, ⟨rfl, fun c h => absurd h (Nat.not_lt_zero c), before, low, fun _ _ => rfl, fun c h => absurd h (Nat.not_lt_zero c), fun c h => absurd h (Nat.not_lt_zero c)⟩⟩
    (by show (4 - (0 : Int)).toNat ≤ _; omega)
  rw [run_is]
  generalize loop fuel more1 (step1 fuel) (begun a) = s at all ⊢
  obtain ⟨⟨-, -, k, v', place, code, now, less, -, there⟩, stop⟩ := all
  simp only [more1, decide_eq_false_iff_not] at stop
  obtain rfl : k = 4 := by omega
  exact ⟨v', place, code, there⟩

end WriteColorCodes

namespace WriteColors

/-- How many bits the codeword for channel c of color i has -/
def longAt (codes : Nat → Nat → Nat) (colors : Nat → Nat) (i c : Nat) : Nat := codes c (changeAt colors i c) >>> 16

/-- What none of the steps changes -/
structure Rest (a s : State) : Prop where
  colors : s.colors = a.colors
  n : s.n = a.n
  codes : s.codes = a.codes

/-- Behind bit p, there are the codewords of the first k channels of color i. -/
structure Channels (start : Pointer) (codes : Nat → Nat → Nat) (colors : Nat → Nat) (p : Nat) (old : Nat → Bool) (i k : Nat) (memory : Memory) (t : Bits) (v : Nat → Bool) : Prop where
  wrote : Wrote start memory t (p + sumTo (longAt codes colors i) k) v
  used : t.used ≤ 22
  old : ∀ j < p, v j = old j
  each : ∀ c < k, Holds v (p + sumTo (longAt codes colors i) c) (longAt codes colors i c) (codes c (changeAt colors i c) &&& 65535)

/-- The four codewords of a color -/
theorem channels {a s : State} {start : Pointer} {p i fuel : Nat} {old : Nat → Bool} (short : ∀ c < 4, longAt a.codes a.colors i c ≤ 15 ∧ a.codes c (changeAt a.colors i c) &&& 65535 < 2 ^ longAt a.codes a.colors i c)
    (color : a.i = i) (last : a.last = previous a.colors i) (before : Wrote start a.memory a.t p old) (used : a.t.used ≤ 22) (enough : 4 ≤ fuel) (is : loop fuel more2 (step2 fuel) { a with c := 0 } = s) :
    Rest a s ∧ s.i = a.i ∧ ∃ v, Channels start a.codes a.colors p old i 4 s.memory s.t v := by
  have all := loop_keeps (more := more2) (step := step2 fuel)
    (fun s => Rest a s ∧ s.i = a.i ∧ s.last = a.last ∧ ∃ (k : Nat) (v : Nat → Bool), s.c = k ∧ k ≤ 4 ∧ Channels start a.codes a.colors p old i k s.memory s.t v) (fun s => (4 - s.c).toNat) (by
    rintro s ⟨rest, same, last', k, v, now, less, there⟩ m
    simp only [more2, decide_eq_true_eq] at m
    have lt : k < 4 := by omega
    obtain ⟨few, small⟩ := short k lt
    have code : (step2 fuel s).code = a.codes k (changeAt a.colors i k) := by
      show s.codes s.c.toNat ((((s.colors s.i.toNat >>> channelShift[s.c.toNat]!) + (2 ^ 32 - (s.last >>> channelShift[s.c.toNat]!))) % 2 ^ 32) &&& 255) = _
      rw [rest.codes, rest.colors, last', last, show s.c.toNat = k by omega, show s.i.toNat = i by omega]; rfl
    have mask : a.codes k (changeAt a.colors i k) >>> 16 &&& 15 = longAt a.codes a.colors i k := by
      show longAt a.codes a.colors i k &&& 15 = _
      rw [show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
    have t' : (step2 fuel s).t = put (spill s.memory s.t).2 (a.codes k (changeAt a.colors i k) &&& 65535) (longAt a.codes a.colors i k) := by
      rw [← mask, ← code]; rfl
    have low : (spill s.memory s.t).2.used ≤ 7 := seven _
    have wrote := (there.wrote.spill (by have := there.used; omega)).put small (by omega)
    refine ⟨⟨⟨rest.colors, rest.n, rest.codes⟩, same, last', k + 1, behind (p + sumTo (longAt a.codes a.colors i) k) v (a.codes k (changeAt a.colors i k) &&& 65535), by show s.c + 1 = _; omega, lt, ?_, ?_, fun j hj => ?_, fun c hc => ?_⟩, by show (4 - (s.c + 1)).toNat < _; omega⟩
    · rw [t']; rw [Nat.add_assoc] at wrote; exact wrote
    · rw [t', WriteLengths.put_total (by omega)]; omega
    · simp only [behind, show j < p + sumTo (longAt a.codes a.colors i) k by omega, if_true]; exact there.old j hj
    · by_cases e : c = k
      · subst e; exact Holds.new _ _ _ _
      · have : sumTo (longAt a.codes a.colors i) (c + 1) ≤ sumTo (longAt a.codes a.colors i) k := sumTo_small (by omega)
        exact (there.each c (by omega)).keep (by simp only [sumTo] at this; omega) _)
    fuel { a with c := 0 } ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, 0, old, rfl, by omega, before, used, fun _ _ => rfl, fun c hc => absurd hc (Nat.not_lt_zero c)⟩ (by show (4 - (0 : Int)).toNat ≤ _; omega)
  rw [is] at all
  obtain ⟨⟨rest, same, -, k, v, now, less, there⟩, stop⟩ := all
  simp only [more2, decide_eq_false_iff_not] at stop
  obtain rfl : k = 4 := by omega
  exact ⟨rest, same, v, there⟩

/-- Behind bit p, there are the codewords of the first k colors. -/
structure Colors (start : Pointer) (codes : Nat → Nat → Nat) (colors : Nat → Nat) (p : Nat) (old : Nat → Bool) (k : Nat) (memory : Memory) (t : Bits) (v : Nat → Bool) : Prop where
  wrote : Wrote start memory t (p + sumTo (fun i => sumTo (longAt codes colors i) 4) k) v
  used : t.used ≤ 22
  old : ∀ j < p, v j = old j
  each : ∀ i < k, ∀ c < 4, Holds v (p + sumTo (fun i => sumTo (longAt codes colors i) 4) i + sumTo (longAt codes colors i) c) (longAt codes colors i c) (codes c (changeAt colors i c) &&& 65535)

theorem all_colors {a s : State} {start : Pointer} {p n fuel : Nat} {old : Nat → Bool} (number : a.n = n) (short : ∀ i < n, ∀ c < 4, longAt a.codes a.colors i c ≤ 15 ∧ a.codes c (changeAt a.colors i c) &&& 65535 < 2 ^ longAt a.codes a.colors i c)
    (begin : a.i = 0) (last : a.last = 0) (before : Wrote start a.memory a.t p old) (used : a.t.used ≤ 22) (enough : n ≤ fuel ∧ 4 ≤ fuel) (is : loop fuel more1 (step1 fuel) a = s) :
    ∃ v, Colors start a.codes a.colors p old n s.memory s.t v := by
  have all := loop_keeps (more := more1) (step := step1 fuel)
    (fun s => Rest a s ∧ ∃ (k : Nat) (v : Nat → Bool), s.i = k ∧ k ≤ n ∧ s.last = previous a.colors k ∧ Colors start a.codes a.colors p old k s.memory s.t v) (fun s => (s.n - s.i).toNat) (by
    rintro s ⟨rest, k, v, now, less, last', there⟩ m
    simp only [more1, decide_eq_true_eq] at m
    have n' := rest.n
    have lt : k < n := by omega
    obtain ⟨u, isu⟩ : ∃ u, loop fuel more2 (step2 fuel) { s with c := 0 } = u := ⟨_, rfl⟩
    have step : step1 fuel s = { u with last := u.colors u.i.toNat, i := u.i + 1 } := by rw [← isu]; rfl
    obtain ⟨rest', same, w, four⟩ := channels (a := s) (i := k) (by rw [rest.codes, rest.colors]; exact short k lt) now (by rw [rest.colors]; exact last') there.wrote there.used enough.2 isu
    rw [rest.codes, rest.colors] at four
    rw [step]
    refine ⟨⟨⟨rest'.colors.trans rest.colors, rest'.n.trans rest.n, rest'.codes.trans rest.codes⟩, k + 1, w, by show u.i + 1 = _; omega, lt, ?_, ?_, four.used, fun j hj => ?_, fun i hi c hc => ?_⟩, by
      show (u.n - (u.i + 1)).toNat < _; have := rest'.n; omega⟩
    · show u.colors u.i.toNat = a.colors k
      rw [rest'.colors, rest.colors, show u.i.toNat = k by omega]
    · have := four.wrote; rw [Nat.add_assoc] at this; exact this
    · rw [four.old j (by omega)]; exact there.old j hj
    · by_cases e : i = k
      · subst e; exact four.each c hc
      · have g1 : sumTo (fun i => sumTo (longAt a.codes a.colors i) 4) (i + 1) ≤ sumTo (fun i => sumTo (longAt a.codes a.colors i) 4) k := sumTo_small (by omega)
        have g2 : sumTo (longAt a.codes a.colors i) (c + 1) ≤ sumTo (longAt a.codes a.colors i) 4 := sumTo_small (by omega)
        have g3 : sumTo (fun i => sumTo (longAt a.codes a.colors i) 4) (i + 1) = sumTo (fun i => sumTo (longAt a.codes a.colors i) 4) i + sumTo (longAt a.codes a.colors i) 4 := rfl
        have g4 : sumTo (longAt a.codes a.colors i) (c + 1) = sumTo (longAt a.codes a.colors i) c + longAt a.codes a.colors i c := rfl
        exact (there.each i (by omega) c hc).agree four.old (by omega))
    fuel a ⟨⟨rfl, rfl, rfl⟩, 0, old, begin, Nat.zero_le _, last, before, used, fun _ _ => rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩ (by rw [begin]; show (a.n - 0).toNat ≤ _; omega)
  rw [is] at all
  obtain ⟨⟨rest, k, v, now, less, -, there⟩, stop⟩ := all
  simp only [more1, decide_eq_false_iff_not] at stop
  have n' := rest.n
  obtain rfl : k = n := by omega
  exact ⟨v, there⟩

end WriteColors

end Kotsubu.Spec.Writer.Followed
