import Spec.WriterLengthsCode
import Spec.WriterHeadRead

/-! # A reader gets the lengths that write_lengths() writes

This is the last part of write_lengths(), and then all of it: whatever bits were there before, `readCode`, the definition of the
format, reads the code with the given lengths behind them, and ends behind the last bit that was written. -/

namespace Kotsubu.Spec.Writer.Followed

open Vp8l (Code codeOf readLengths)

theorem Holds.agree {v w : Nat → Bool} {p c x n : Nat} (h : Holds v p c x) (same : ∀ i < n, w i = v i) (inside : p + c ≤ n) : Holds w p c x := fun j hj => by
  rw [same (p + j) (by omega)]; exact h j hj

/-- A number in two parts -/
theorem Holds.split {v : Nat → Bool} {p c d x : Nat} (h : Holds v p (c + d) x) : Holds v p c (x % 2 ^ c) ∧ Holds v (p + c) d (x / 2 ^ c) := by
  constructor
  · intro j hj
    rw [h j (by omega), Nat.testBit_mod_two_pow]; simp only [hj, decide_true, Bool.true_and]
  · intro j hj
    rw [show p + c + j = p + (c + j) by omega, h (c + j) (by omega), ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]

/-- Bits from n on are in this file, from place i on. -/
def InFile (f : File) (i n stop : Nat) (v : Nat → Bool) : Prop := ∀ j, n ≤ j → j < stop → lowBit f (i + (j - n)) = .ok (v j).toNat

theorem InFile.number {f : File} {i n stop p c x : Nat} {v : Nat → Bool} (all : InFile f i n stop v) (h : Holds v p c x) (low : n ≤ p) (high : p + c ≤ stop) (small : x < 2 ^ c) :
    lowBits f (i + (p - n)) c = .ok x := number_read small fun j hj => by
  have := all (p + j) (by omega) (by omega)
  rw [show i + (p - n) + j = i + (p + j - n) by omega, this, h j hj]

namespace WriteLengths

/-- The number of lengths, and the lengths -/
def head5 (fuel : Nat) (s : State) : State :=
  loop fuel more5 (step5 fuel) { s with t := put s.b (((s.listed - 4) * 2 ^ 1) % 2 ^ 64).toNat 5, i := 0 }

/-- The number of runs -/
def count6 (s : State) : State :=
  let more := (((if (decide (s.r.n > 2)) then (s.r.n - 2) else 0) : Int) % 2 ^ 32).toNat
  let wide := (((31 - (31 - Nat.log2 (more ||| 1) : Int)).tdiv 2) % 2 ^ 32).toNat
  { s with more := more, wide := wide, t := put (put s.t (1 ||| ((wide <<< 1) % 2 ^ 32)) 4) more ((2 + ((2 * wide) % 2 ^ 32)) % 2 ^ 32), i := 0 }

def close (s : State) : State := { s with memory := (spill s.memory s.t).1, t := (spill s.memory s.t).2, b := (spill s.memory s.t).2 }

theorem back_is (fuel : Nat) (d : State) : back fuel d = close (loop fuel more6 (step6 fuel) (count6 (head5 fuel (loop fuel more4 (step4 fuel) d)))) := rfl

/-- How many bits the number of runs takes: 2 + 2 * wide, and that is enough. -/
theorem wide_enough {m : Nat} (two : 2 ≤ m) (many : m ≤ 1304) :
    let w := Nat.log2 ((m - 2) ||| 1) / 2
    w ≤ 5 ∧ m - 2 < 2 ^ (2 + 2 * w) := by
  intro w
  have some : (m - 2) ||| 1 ≠ 0 := by have := Nat.right_le_or (n := m - 2) (m := 1); omega
  have small : (m - 2) ||| 1 < 2 ^ 11 := Nat.or_lt_two_pow (by omega) (by decide)
  have log : Nat.log2 ((m - 2) ||| 1) < 11 := (Nat.log2_lt some).mpr small
  have less : (m - 2) ||| 1 < 2 ^ (Nat.log2 ((m - 2) ||| 1) + 1) := Nat.lt_log2_self
  have left := Nat.left_le_or (n := m - 2) (m := 1)
  have grow : 2 ^ (Nat.log2 ((m - 2) ||| 1) + 1) ≤ 2 ^ (2 + 2 * w) := Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨by omega, by omega⟩

theorem count6_is {s : State} {m : Nat} (number : s.r.n = m) (two : 2 ≤ m) (many : m ≤ 1304) :
    ∃ more wide, count6 s = { s with more := more, wide := wide, t := put (put s.t (1 + 2 * (Nat.log2 ((m - 2) ||| 1) / 2)) 4) (m - 2) (2 + 2 * (Nat.log2 ((m - 2) ||| 1) / 2)), i := 0 } := by
  have one : (((if (decide (s.r.n > 2)) then (s.r.n - 2) else 0) : Int) % 2 ^ 32).toNat = m - 2 := by
    rw [number]
    by_cases h : ((m : Int) > 2)
    · rw [if_pos (by simpa using h)]; omega
    · rw [if_neg (by simpa using h)]; omega
  have w5 := (wide_enough two many).1
  have two' : (((31 - (31 - (Nat.log2 ((m - 2) ||| 1) : Nat) : Int)).tdiv 2) % 2 ^ 32).toNat = Nat.log2 ((m - 2) ||| 1) / 2 := by
    generalize Nat.log2 ((m - 2) ||| 1) = q at w5 ⊢
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
  have three : ∀ w ≤ 5, 1 ||| ((w <<< 1) % 2 ^ 32) = 1 + 2 * w := by decide
  have four : (2 + ((2 * (Nat.log2 ((m - 2) ||| 1) / 2)) % 2 ^ 32)) % 2 ^ 32 = 2 + 2 * (Nat.log2 ((m - 2) ||| 1) / 2) := by omega
  refine ⟨m - 2, Nat.log2 ((m - 2) ||| 1) / 2, ?_⟩
  simp only [count6, one, two', three _ w5, four]

theorem put_total {b : Bits} {x c : Nat} (h : b.used + c < 2 ^ 32) : (put b x c).used = b.used + c := Nat.mod_eq_of_lt h

/-- A run has at most 14 bits. -/
theorem place_most {r : Runs} {codes : Nat → Nat} {m : Nat} (n : Nat) (short : ∀ j < m, codes (r.symbol j) >>> 16 ≤ 7) : placeOf r codes n m ≤ n + 14 * m := by
  induction m with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    have one := ih fun j hj => short j (by omega)
    have two := short m (by omega)
    have three : moreBits (r.symbol m) ≤ 7 := by unfold moreBits; split <;> (try split) <;> (try split) <;> omega
    simp only [placeOf, wordBits]; omega

/-- **All parts of the head follow each other, so a reader gets the lengths.** -/
theorem backed {a s d : State} {m k last n size fuel : Nat} {all : List Nat} {code : Code} {start : Pointer} {v : Nat → Bool} (front : Front a s m k last all)
    (mid : Middle s d k code) (before : Wrote start d.memory d.b n v) (used : d.b.used ≤ 24) (two : 2 ≤ m) (many : m ≤ size) (sizes : size ≤ 1304) (room : all.length ≤ size)
    (enough : 2000 ≤ fuel) :
    ∃ v' stop, n ≤ stop ∧ stop ≤ n + 19000 ∧ Wrote start (back fuel d).memory (back fuel d).b stop v' ∧ (back fuel d).b.used ≤ 7 ∧ (∀ i < n, v' i = v i) ∧
      ∀ (f : File) (i : Nat) (result : Code), InFile f i n stop v' → codeOf (all ++ .replicate (size - all.length) 0) = .ok result →
        Vp8l.marksSingle (all ++ .replicate (size - all.length) 0) = true → Reads f size i result (i + (stop - n)) := by
  obtain ⟨r1, r2, r3, r4⟩ := mid.same
  have says : Says d.r m all last := by rw [r1]; exact front.says
  obtain ⟨h, same4, h4, h19, zeros⟩ := shortened (a := d) (fuel := fuel) (r2.trans front.whole) (by omega)
  -- The number of lengths
  have value : (((((h : Nat) : Int) - 4) * 2 ^ 1) % 2 ^ 64).toNat = (h - 4) * 2 := by omega
  have w1 := before.put (x := (h - 4) * 2) (c := 5) (by omega) (by omega)
  have u1 : (put d.b ((h - 4) * 2) 5).used = d.b.used + 5 := put_total (by omega)
  -- The lengths
  obtain ⟨v2, memory2, t2, i2, same5, w2, u2, old2, each⟩ := three_each (a := { d with listed := (h : Int), t := put d.b ((h - 4) * 2) 5, i := 0 }) (n := n + 5) (k := h) (fuel := fuel) w1
    (by show (put d.b ((h - 4) * 2) 5).used ≤ 29; omega) rfl rfl mid.small (by omega)
  -- The number of runs
  obtain ⟨small, fits⟩ := wide_enough two (by omega : m ≤ 1304)
  obtain ⟨more, wide, same6⟩ := count6_is (s := { d with listed := (h : Int), memory := memory2, t := t2, i := i2 }) says.number two (by omega)
  generalize Nat.log2 ((m - 2) ||| 1) / 2 = w at small fits same6
  have w3 := w2.put (x := 1 + 2 * w) (c := 4) (by omega) (by omega)
  have u3 : (put t2 (1 + 2 * w) 4).used = t2.used + 4 := put_total (by omega)
  have w4 := w3.put fits (by omega)
  have u4 : (put (put t2 (1 + 2 * w) 4) (m - 2) (2 + 2 * w)).used = t2.used + 4 + (2 + 2 * w) := by rw [put_total (by omega), u3]
  -- The runs
  have known : ∀ j < m, ∃ p < k, s.used p = d.r.symbol j := by
    intro j hj
    have some := tally_less (z := s.r.symbol) (x := s.r.symbol j) hj rfl
    rw [r1]
    exact front.list.all (s.r.symbol j) (by have := (front.says.fits j hj).1; omega) (by (try simp only); omega)
  obtain ⟨v5, w5, u5, old5, there⟩ := runs_written (a := { d with listed := (h : Int), memory := memory2, more := more, wide := wide, t := put (put t2 (1 + 2 * w) 4) (m - 2) (2 + 2 * w), i := 0 }) (m := m) (fuel := fuel) w4 (by show (put (put t2 (1 + 2 * w) 4) (m - 2) (2 + 2 * w)).used ≤ 60; omega) rfl says.number says.fits
    (fun j hj => by obtain ⟨p, hp, e⟩ := known j hj
                    show d.codes (d.r.symbol j) >>> 16 ≤ 7 ∧ _
                    rw [← e]; exact mid.short p hp) (by omega)
  have w6 := w5.spill (by omega)
  have whole : back fuel d = close (loop fuel more6 (step6 fuel) { d with listed := (h : Int), memory := memory2, more := more, wide := wide, t := put (put t2 (1 + 2 * w) 4) (m - 2) (2 + 2 * w), i := 0 }) := by
    rw [back_is, same4]
    have : head5 fuel { d with listed := (h : Int) } = { d with listed := (h : Int), memory := memory2, t := t2, i := i2 } := by
      unfold head5; simp only [value]; exact same5
    rw [this, same6]
  rw [whole]
  generalize loop fuel more6 (step6 fuel) _ = e at w5 u5 w6
  have end' := place_most (n + 5 + 3 * h + 4 + (2 + 2 * w)) (r := d.r) (codes := d.codes) (m := m) fun j hj => by
    obtain ⟨p, hp, e⟩ := known j hj
    rw [← e]; exact (mid.short p hp).1
  have begin := place_grows d.r d.codes (n + 5 + 3 * h + 4 + (2 + 2 * w)) (Nat.zero_le m)
  simp only [placeOf] at begin
  refine ⟨v5, placeOf d.r d.codes (n + 5 + 3 * h + 4 + (2 + 2 * w)) m, by omega, by omega, w6, ?_, fun i hi => ?_, fun f i result file final marks => ?_⟩
  · show e.t.used &&& 7 ≤ 7; exact Nat.and_le_right
  · rw [old5 i (by omega)]
    simp only [behind, show i < n + 5 + 3 * h by omega, show i < n + 5 + 3 * h + 4 by omega, if_true]
    rw [old2 i (by omega)]; simp only [behind, hi, if_true]
  · -- Where everything is
    have a1 : Holds v5 n 5 ((h - 4) * 2) := by
      have := (Holds.new v n 5 ((h - 4) * 2)).agree old2 (Nat.le_refl _)
      exact ((this.keep (by omega) _).keep (by omega) _).agree old5 (by omega)
    have a2 : ∀ j < h, Holds v5 (n + 5 + 3 * j) 3 (d.bits lengthOrder[j]!) := fun j hj => (((each j hj).keep (by omega) _).keep (by omega) _).agree old5 (by omega)
    have a3 : Holds v5 (n + 5 + 3 * h) 4 (1 + 2 * w) := ((Holds.new _ _ _ _).keep (Nat.le_refl _) _).agree old5 (by omega)
    have a4 : Holds v5 (n + 5 + 3 * h + 4) (2 + 2 * w) (m - 2) := (Holds.new _ _ _ _).agree old5 (Nat.le_refl _)
    have b1 := a1.split (c := 1) (d := 4)
    have b3 := a3.split (c := 1) (d := 3)
    rw [show (h - 4) * 2 % 2 ^ 1 = 0 by omega, show (h - 4) * 2 / 2 ^ 1 = h - 4 by omega] at b1
    rw [show (1 + 2 * w) % 2 ^ 1 = 1 by omega, show (1 + 2 * w) / 2 ^ 1 = w by omega] at b3
    have c1 := file.number b1.1 (Nat.le_refl _) (by omega) (by decide)
    have c2 := file.number b1.2 (by omega) (by omega) (by omega)
    have c3 := file.number b3.1 (by omega) (by omega) (by decide)
    have c4 := file.number b3.2 (by omega) (by omega) (by omega)
    have c5 := file.number a4 (by omega) (by omega) fits
    -- The runs are where a reader looks for them.
    have runs := read_runs (code := code) (f := f) (s := d.r.symbol) (x := d.r.extra) (at' := fun j => i + (placeOf d.r d.codes (n + 5 + 3 * h + 4 + (2 + 2 * w)) j - n)) (m := m) (size := size)
      (fun j hj => by
        have p1 := place_grows d.r d.codes (n + 5 + 3 * h + 4 + (2 + 2 * w)) (Nat.zero_le j)
        have p2 := place_grows d.r d.codes (n + 5 + 3 * h + 4 + (2 + 2 * w)) (show j + 1 ≤ m by omega)
        simp only [placeOf] at p1 p2
        obtain ⟨t1, t2'⟩ := there j hj
        replace t1 : Holds v5 (placeOf d.r d.codes (n + 5 + 3 * h + 4 + (2 + 2 * w)) j) (wordBits d.r d.codes j) (d.codes (d.r.symbol j) &&& 65535) := t1
        replace t2' : Holds v5 (placeOf d.r d.codes (n + 5 + 3 * h + 4 + (2 + 2 * w)) j + wordBits d.r d.codes j) (moreBits (d.r.symbol j)) (d.r.extra j) := t2'
        obtain ⟨p, hp, e⟩ := known j hj
        have word := mid.reads p hp f (i + (placeOf d.r d.codes (n + 5 + 3 * h + 4 + (2 + 2 * w)) j - n)) (fun q hq => by
          rw [e] at hq ⊢
          have := file (placeOf d.r d.codes (n + 5 + 3 * h + 4 + (2 + 2 * w)) j + q) (by omega) (by simp only [wordBits] at p2; omega)
          rw [show i + (placeOf d.r d.codes (n + 5 + 3 * h + 4 + (2 + 2 * w)) j - n) + q = i + (placeOf d.r d.codes (n + 5 + 3 * h + 4 + (2 + 2 * w)) j + q - n) by omega, this, t1 q hq])
        rw [e] at word
        refine ⟨_, word, ?_, ?_⟩
        · have := file.number t2' (by omega) (by omega) (fits_bits (says.fits j hj))
          rw [show i + (placeOf d.r d.codes (n + 5 + 3 * h + 4 + (2 + 2 * w)) j - n) + d.codes (d.r.symbol j) >>> 16 =
            i + (placeOf d.r d.codes (n + 5 + 3 * h + 4 + (2 + 2 * w)) j + wordBits d.r d.codes j - n) by simp only [wordBits]; omega]
          exact this
        · simp only [placeOf, wordBits]; omega) says.fits (by rw [says.means]; exact room)
    rw [says.means] at runs
    simp only [placeOf] at runs
    refine head_reads (b := d.bits) (k := h) (m := m) (wide := w) (code := code) ⟨h4, h19⟩ ⟨two, many⟩ ?_ ?_ (fun j hj => ?_) zeros ?_ ?_ ?_ mid.tree ?_ final mid.marks marks
    · rw [show i = i + (n - n) by omega]; exact c1
    · rw [show i + 1 = i + (n + 1 - n) by omega]; exact c2
    · have := file.number (a2 j hj) (by omega) (by omega) (by have := mid.small lengthOrder[j]!; omega)
      rw [show i + 5 + 3 * j = i + (n + 5 + 3 * j - n) by omega]; exact this
    · rw [show i + 5 + 3 * h = i + (n + 5 + 3 * h - n) by omega]; exact c3
    · rw [show i + 5 + 3 * h + 1 = i + (n + 5 + 3 * h + 1 - n) by omega]; exact c4
    · rw [show i + 5 + 3 * h + 1 + 3 = i + (n + 5 + 3 * h + 4 - n) by omega]; exact c5
    · rw [show i + 5 + 3 * h + 1 + 3 + (2 + 2 * w) = i + (n + 5 + 3 * h + 4 + (2 + 2 * w) - n) by omega]; exact runs

/-- The length of each symbol, or 0 -/
theorem dense_there {s l : Nat → Nat} {n : Nat} (order : ∀ p q, p < q → q < n → s p < s q) : ∃ b : Nat → Nat, (∀ p < n, b (s p) = l p) ∧ ∀ v, (∀ p < n, s p ≠ v) → b v = 0 := by
  refine ⟨fun v => ((tableOf s l n).lookup v).getD 0, fun p hp => ?_, fun v other => ?_⟩
  · have := lookup_range s l n 0 (fun p q _ a b => Nat.ne_of_lt (order p q a (by omega))) p (Nat.zero_le _) (by omega)
    show ((tableOf s l n).lookup (s p)).getD 0 = l p
    rw [show (tableOf s l n).lookup (s p) = some (l p) from this]; rfl
  · have : (tableOf s l n).lookup v = Option.none := by
      rw [List.lookup_eq_none_iff]
      intro row mem
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mem
      have := other p (by have := List.mem_range'_1.mp hp; omega)
      simpa using fun e => this e.symm
    show ((tableOf s l n).lookup v).getD 0 = 0
    rw [this]; rfl

theorem zeros_behind {b : Nat → Nat} {k size : Nat} (h : k ≤ size) (zero : ∀ v, k ≤ v → b v = 0) :
    (List.range k).map b ++ .replicate (size - ((List.range k).map b).length) 0 = (List.range size).map b := by
  apply List.ext_getElem
  · simp only [List.length_append, List.length_map, List.length_range, List.length_replicate]; omega
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h2
    by_cases low : i < k
    · rw [List.getElem_append_left (by simpa using low)]; simp only [List.getElem_map, List.getElem_range]
    · rw [List.getElem_append_right (by simpa using low)]; simp only [List.getElem_replicate, List.getElem_map, List.getElem_range]; exact (zero i (by omega)).symm

/-- **write_lengths() writes a code that a reader reads as the same one**, whatever bits were there before, and nothing else.
The alphabet of the reader can be larger: it has 280 symbols for green, also where only 256 can occur. -/
theorem written {a : State} {n q size most fuel : Nat} {c : Nat → Nat} {start : Pointer} {v : Nat → Bool} (number : a.n = n) (size' : a.size = size) (two : 2 ≤ n) (larger : size ≤ most) (sizes : most ≤ 1304)
    (order : ∀ p q, p < q → q < n → a.symbols p < a.symbols q) (inside : ∀ p < n, a.symbols p < size) (long : ∀ p < n, 1 ≤ a.lengths p ∧ a.lengths p ≤ 15)
    (counts : ∀ x, 1 ≤ x → x ≤ 15 → tally a.lengths x n = c x) (complete : Complete c 15 n) (before : Wrote start a.memory a.b q v) (used : a.b.used ≤ 24) (enough : 2000 ≤ fuel) :
    ∃ v' stop, q ≤ stop ∧ stop ≤ q + 19000 ∧ Wrote start (run fuel a).memory (run fuel a).b stop v' ∧ (run fuel a).b.used ≤ 7 ∧ (∀ i < q, v' i = v i) ∧
      ∀ (f : File) (i : Nat) (result : Code), InFile f i q stop v' → codeOf (Writer.listed most (tableOf a.symbols a.lengths n)).toList = .ok result → Reads f most i result (i + (stop - q)) := by
  obtain ⟨dense, own, others⟩ := dense_there (l := a.lengths) order
  obtain ⟨m, k, last, begun, many⟩ := fronted (a := a) number size' (by omega) (by omega) order inside long own others enough
  have runs := two_runs begun.says two order inside own long counts complete
  obtain ⟨code, mid⟩ := middled begun (by omega) (by omega) enough
  obtain ⟨r1, r2, r3, r4⟩ := mid.same
  have low := inside (n - 1) (by omega)
  have far : ∀ v, a.symbols (n - 1) + 1 ≤ v → dense v = 0 := fun v h => others v fun p hp e => by
    by_cases l : p = n - 1
    · subst l; omega
    · have := order p (n - 1) (by omega) (by omega); omega
  have rest := zeros_behind (b := dense) (show a.symbols (n - 1) + 1 ≤ most by omega) far
  rw [← begun.out.1, ← begun.out.2, ← r3, ← r4] at before
  rw [← begun.out.1, ← r3] at used
  obtain ⟨v', stop, h1, h0, h2, h3, h4, h5⟩ := backed begun mid before used runs (Nat.le_trans many larger) sizes (by simp only [List.length_map, List.length_range]; omega) enough
  rw [← run_is] at h2 h3
  refine ⟨v', stop, h1, h0, h2, h3, h4, fun f i result file final => h5 f i result file ?_ ?_⟩
  · rw [rest, ← listed_is order own others]; exact final
  · rw [rest]
    have l0 := long 0 (by omega)
    have l1 := long 1 (by omega)
    exact marks_two (order 0 1 (by omega) (by omega)) (Nat.lt_of_lt_of_le (inside 1 (by omega)) larger) (by rw [own 0 (by omega)]; omega) (by rw [own 1 (by omega)]; omega)

end WriteLengths

end Kotsubu.Spec.Writer.Followed
