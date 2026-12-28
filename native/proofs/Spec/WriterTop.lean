import Spec.WriterPuts
import Spec.WriterTreeBuilt

/-! # Bits that wait at the top of a word

The fast writers of lossless WebP (`APPEND`, `FLUSH` and `FOUR` in native/vp8l-any.c) keep the bits that wait at the top of a word, so
that all shifts are to the right. A table has the bits of each symbol at the top of an entry, and their number in its lowest bits. This
number stays in the word below the bits that count, and never reaches them. Up to four entries become one part of the word before it is
written. Here is that the same bits come out, one behind the other. -/

namespace Kotsubu.Spec.Writer.Followed

/-- The upper `used` bits of a word. The first one is the lowest of them. Nothing is said about those below. -/
structure Upper (bits used : Nat) (w : Nat → Bool) : Prop where
  word : bits < 2 ^ 64
  bits : ∀ i < used, bits.testBit (64 - used + i) = w i

/-- An entry of a table: c bits with these values, their number, and zeros between them -/
structure Entry (e c : Nat) (x : Nat → Bool) : Prop where
  word : e < 2 ^ 64
  count : e % 256 = c
  few : c ≤ 51
  bits : ∀ i < c, e.testBit (64 - c + i) = x i
  between : ∀ i, 6 ≤ i → i < 64 - c → e.testBit i = false

theorem Entry.low {e c : Nat} {x : Nat → Bool} (h : Entry e c x) : e &&& 63 = c := by
  have := h.count; have := h.few
  rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- The values of one part, and then of the next one -/
def after (n : Nat) (v w : Nat → Bool) : Nat → Bool := fun i => if i < n then v i else w (i - n)

theorem after_after (n m : Nat) (u v w : Nat → Bool) : after n u (after m v w) = after (n + m) (after n u v) w := by
  funext i
  unfold after
  by_cases a : i < n
  · rw [if_pos a, if_pos (by omega), if_pos a]
  · by_cases b : i - n < m
    · rw [if_neg a, if_pos b, if_pos (by omega), if_neg a]
    · rw [if_neg a, if_neg b, if_neg (by omega), show i - n - m = i - (n + m) by omega]

/-- **An entry comes behind the bits that wait.** -/
theorem Upper.append {bits used e c : Nat} {w x : Nat → Bool} (h : Upper bits used w) (entry : Entry e c x) (room : used + c ≤ 58) :
    Upper (bits >>> c ||| e) (used + c) (after used w x) := by
  refine ⟨Nat.or_lt_two_pow (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) h.word) entry.word, fun i hi => ?_⟩
  rw [Nat.testBit_or, Nat.testBit_shiftRight]
  unfold after
  by_cases early : i < used
  · rw [if_pos early, entry.between _ (by omega) (by omega), Bool.or_false, show c + (64 - (used + c) + i) = 64 - used + i by omega]
    exact h.bits i early
  · rw [if_neg early, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h.word (Nat.pow_le_pow_right (by decide) (by omega))), Bool.false_or,
      show 64 - (used + c) + i = 64 - c + (i - used) by omega]
    exact entry.bits _ (by omega)

theorem Upper.rolled {bits used : Nat} {w : Nat → Bool} (h : Upper bits used w) {i : Nat} (hi : i < used) : (Spec.rolled 64 bits used).testBit i = w i := by
  unfold Spec.rolled
  rw [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, h.bits i hi]
  simp only [show ¬ used ≤ i by omega, ge_iff_le, decide_false, Bool.false_and, Bool.and_false, Bool.false_or]

/-- Since `start`, n bits were written, and these are their values. The last ones still wait at the top of a word. -/
def Topped (start : Pointer) (memory : Memory) (out : Pointer) (bits used n : Nat) (v : Nat → Bool) : Prop :=
  ∃ k : Nat, out.block = start.block ∧ out.place = start.place + (k : Int) ∧ n = 8 * k + used ∧ (∀ i < 8 * k, bitFrom start memory i = v i) ∧
    Upper bits used (fun i => v (8 * k + i))

/-- More bits in the word -/
theorem Topped.more {start out : Pointer} {memory : Memory} {bits used n c e : Nat} {v x : Nat → Bool} (h : Topped start memory out bits used n v) (entry : Entry e c x)
    (room : used + c ≤ 58) : Topped start memory out (bits >>> c ||| e) (used + c) (n + c) (after n v x) := by
  obtain ⟨k, block, place, number, done, waits⟩ := h
  refine ⟨k, block, place, by omega, fun i h => ?_, ?_⟩
  · rw [done i h]; simp only [after, show i < n by omega, if_true]
  · have next := waits.append entry room
    refine ⟨next.word, fun i hi => ?_⟩
    rw [next.bits i hi]
    unfold after
    by_cases early : i < used
    · rw [if_pos early, if_pos (by omega)]
    · rw [if_neg early, if_neg (by omega), show 8 * k + i - n = i - used by omega]

/-- **`FLUSH` writes complete bytes and changes no bit.** -/
theorem Topped.flush {start out : Pointer} {memory : Memory} {bits used n : Nat} {v : Nat → Bool} (h : Topped start memory out bits used n v) (room : used ≤ 64) :
    Topped start (out.store memory 8 (rolled 64 bits used)) (out.move ((used >>> 3 : Nat) : Int)) bits (used &&& 7) n v := by
  obtain ⟨k, block, place, number, done, waits⟩ := h
  have low : used &&& 7 = used % 8 := by rw [show (7 : Nat) = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have bytes : used >>> 3 = used / 8 := by rw [Nat.shiftRight_eq_div_pow]
  rw [low, bytes]
  refine ⟨k + used / 8, block, ?_, by omega, fun i h => ?_, waits.word, fun i hi => ?_⟩
  · show out.place + ((used / 8 : Nat) : Int) = _; rw [place]; omega
  · show ((out.store memory 8 (rolled 64 bits used)) start.block (start.place + ((i / 8 : Nat) : Int))).testBit (i % 8) = v i
    by_cases old : i < 8 * k
    · have outside : ¬ (start.block = out.block ∧ out.place ≤ start.place + ((i / 8 : Nat) : Int) ∧ start.place + ((i / 8 : Nat) : Int) < out.place + ((8 : Nat) : Int)) := by
        rw [place]; omega
      simp only [Pointer.store, outside, if_false]
      exact done i old
    · have inside : start.block = out.block ∧ out.place ≤ start.place + ((i / 8 : Nat) : Int) ∧ start.place + ((i / 8 : Nat) : Int) < out.place + ((8 : Nat) : Int) :=
        ⟨block.symm, by rw [place]; omega, by rw [place]; omega⟩
      simp only [Pointer.store, inside, and_self, if_true]
      have at' : 8 * (start.place + ((i / 8 : Nat) : Int) - out.place).toNat + i % 8 = i - 8 * k := by rw [place]; omega
      rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, at', waits.rolled (by omega)]
      simp only [show i % 8 < 8 by omega, show 8 * k + (i - 8 * k) = i by omega, decide_true, Bool.true_and]
  · show bits.testBit (64 - used % 8 + i) = v (8 * (k + used / 8) + i)
    have := waits.bits (8 * (used / 8) + i) (by omega)
    rw [show 64 - used + (8 * (used / 8) + i) = 64 - used % 8 + i by omega] at this
    rw [this, show 8 * k + (8 * (used / 8) + i) = 8 * (k + used / 8) + i by omega]

/-- The byte at the next place has the bits that wait already. -/
def Ready (memory : Memory) (out : Pointer) (bits used : Nat) : Prop := ∀ i < used, (memory out.block out.place).testBit i = bits.testBit (64 - used + i)

/-- `FLUSH` writes eight bytes, also the one that isn't complete. -/
theorem ready {out : Pointer} {memory : Memory} {bits used : Nat} (word : bits < 2 ^ 64) (room : used ≤ 64) :
    Ready (out.store memory 8 (rolled 64 bits used)) (out.move ((used >>> 3 : Nat) : Int)) bits (used &&& 7) := by
  have low : used &&& 7 = used % 8 := by rw [show (7 : Nat) = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have bytes : used >>> 3 = used / 8 := by rw [Nat.shiftRight_eq_div_pow]
  rw [low, bytes]
  intro i hi
  have upper : Upper bits used (fun i => bits.testBit (64 - used + i)) := ⟨word, fun _ _ => rfl⟩
  have inside : out.block = out.block ∧ out.place ≤ out.place + ((used / 8 : Nat) : Int) ∧ out.place + ((used / 8 : Nat) : Int) < out.place + ((8 : Nat) : Int) := ⟨rfl, by omega, by omega⟩
  show ((out.store memory 8 (rolled 64 bits used)) out.block (out.place + ((used / 8 : Nat) : Int))).testBit i = _
  simp only [Pointer.store]
  rw [if_pos ⟨trivial, inside.2⟩]
  have at' : 8 * (out.place + ((used / 8 : Nat) : Int) - out.place).toNat + i = 8 * (used / 8) + i := by omega
  rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, at', upper.rolled (by omega), show decide (i < 8) = true from decide_eq_true (by omega), Bool.true_and]
  exact congrArg _ (by omega)

/-- Bytes in front of the place that waits stay as they are. -/
theorem store_before (out : Pointer) (memory : Memory) (size x : Nat) {block : Nat} {at' : Int} (h : block ≠ out.block ∨ at' < out.place) :
    (out.store memory size x) block at' = memory block at' := by
  have outside : ¬ (block = out.block ∧ out.place ≤ at' ∧ at' < out.place + ((size : Nat) : Int)) := by
    rintro ⟨a, b, -⟩
    rcases h with h | h
    · exact h a
    · omega
  simp only [Pointer.store, outside, if_false]

/-- Two entries behind each other are the same bits as one entry of both would have. -/
theorem Topped.two {start out : Pointer} {memory : Memory} {bits used n a b ca cb : Nat} {v x y : Nat → Bool} (h : Topped start memory out bits used n v)
    (ha : Entry a ca x) (hb : Entry b cb y) (room : used + ca + cb ≤ 58) :
    Topped start memory out ((bits >>> ca ||| a) >>> cb ||| b) (used + (ca + cb)) (n + (ca + cb)) (after n v (after ca x y)) := by
  have := (h.more ha (by omega)).more hb room
  rw [after_after, ← Nat.add_assoc, ← Nat.add_assoc]
  exact this

/-- The number of bits of four entries is in the lowest byte of their sum. -/
theorem lengths_sum {a b c d ca cb cc cd : Nat} {x y z t : Nat → Bool} (ha : Entry a ca x) (hb : Entry b cb y) (hc : Entry c cc z) (hd : Entry d cd t) :
    ((((a + b) % 2 ^ 64 + c) % 2 ^ 64 + d) % 2 ^ 64) &&& 255 = ca + cb + cc + cd := by
  have := ha.count; have := hb.count; have := hc.count; have := hd.count
  have := ha.few; have := hb.few; have := hc.few; have := hd.few
  rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- What entry() in native/vp8l-any.c makes of the bits of a code and their number -/
theorem entry_of {y c : Nat} (small : y < 2 ^ c) (few : c ≤ 15) : Entry (if c = 0 then 0 else (y <<< (64 - c)) % 2 ^ 64 ||| c) c y.testBit := by
  by_cases none : c = 0
  · subst none
    rw [if_pos rfl]
    exact ⟨by decide, by decide, by decide, fun i hi => absurd hi (by omega), fun i _ _ => by simp⟩
  · rw [if_neg none]
    have high : ∀ i, 6 ≤ i → c.testBit i = false := fun i hi => Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show c < 2 ^ 6 by omega) (Nat.pow_le_pow_right (by decide) hi))
    refine ⟨Nat.or_lt_two_pow (Nat.mod_lt _ (by decide)) (by omega), ?_, by omega, fun i hi => ?_, fun i h1 h2 => ?_⟩
    · have zero : (y <<< (64 - c)) % 2 ^ 64 % 2 ^ 8 = 0 := by
        rw [Nat.mod_mod_of_dvd _ (by decide), Nat.shiftLeft_eq, show 64 - c = (56 - c) + 8 by omega, Nat.pow_add, ← Nat.mul_assoc]
        exact Nat.mul_mod_left _ _
      rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.or_mod_two_pow, zero, Nat.zero_or]
      exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, high _ (by omega), show 64 - c + i - (64 - c) = i by omega]
      simp only [show 64 - c + i < 64 by omega, show 64 - c ≤ 64 - c + i by omega, ge_iff_le, decide_true, Bool.true_and, Bool.or_false]
    · rw [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, high _ h1]
      simp only [show ¬ 64 - c ≤ i by omega, ge_iff_le, decide_false, Bool.false_and, Bool.and_false, Bool.or_false]

/-! ## A list of entries -/

/-- Behind m old bits are the bits of the first k entries, one behind the other. Entry i has c i bits with the values x i. Nothing in front of `start` changed. -/
structure Items (start : Pointer) (before : Memory) (m : Nat) (old : Nat → Bool) (c : Nat → Nat) (x : Nat → Nat → Bool) (k : Nat)
    (memory : Memory) (out : Pointer) (bits used : Nat) (v : Nat → Bool) : Prop where
  topped : Topped start memory out bits used (m + sumTo c k) v
  old : ∀ i < m, v i = old i
  each : ∀ i < k, ∀ j < c i, v (m + sumTo c i + j) = x i j
  kept : ∀ block at', block ≠ start.block ∨ at' < start.place → memory block at' = before block at'

theorem Items.more {start out : Pointer} {before memory : Memory} {m k bits used e : Nat} {old v : Nat → Bool} {c : Nat → Nat} {x : Nat → Nat → Bool}
    (h : Items start before m old c x k memory out bits used v) (entry : Entry e (c k) (x k)) (room : used + c k ≤ 58) :
    Items start before m old c x (k + 1) memory out (bits >>> c k ||| e) (used + c k) (after (m + sumTo c k) v (x k)) := by
  refine ⟨by have := h.topped.more entry room; rw [Nat.add_assoc] at this; exact this, fun i hi => ?_, fun i hi j hj => ?_, h.kept⟩
  · unfold after; rw [if_pos (by omega)]; exact h.old i hi
  · unfold after
    by_cases e : i = k
    · subst e
      rw [if_neg (by omega), show m + sumTo c i + j - (m + sumTo c i) = j by omega]
    · have : sumTo c (i + 1) ≤ sumTo c k := sumTo_small (by omega)
      have next : sumTo c (i + 1) = sumTo c i + c i := rfl
      rw [if_pos (by omega)]; exact h.each i (by omega) j hj

theorem Items.flush {start out : Pointer} {before memory : Memory} {m k bits used : Nat} {old v : Nat → Bool} {c : Nat → Nat} {x : Nat → Nat → Bool}
    (h : Items start before m old c x k memory out bits used v) (room : used ≤ 64) :
    Items start before m old c x k (out.store memory 8 (rolled 64 bits used)) (out.move ((used >>> 3 : Nat) : Int)) bits (used &&& 7) v := by
  refine ⟨h.topped.flush room, h.old, h.each, fun block at' outside => ?_⟩
  obtain ⟨n, same, place, -⟩ := h.topped
  rw [store_before out memory 8 _ (by rcases outside with b | b; exact Or.inl (by rw [same]; exact b); exact Or.inr (by omega))]
  exact h.kept block at' outside

theorem seven (x : Nat) : x &&& 7 ≤ 7 := Nat.and_le_right

/-- Entries without any bits change nothing. -/
theorem Items.less {start out : Pointer} {before memory : Memory} {m n k bits used : Nat} {old v : Nat → Bool} {c : Nat → Nat} {x : Nat → Nat → Bool}
    (h : Items start before m old c x k memory out bits used v) (n_k : n ≤ k) (none : ∀ i, n ≤ i → c i = 0) : Items start before m old c x n memory out bits used v := by
  have same : ∀ d, sumTo c (n + d) = sumTo c n := fun d => by
    induction d with
    | zero => rfl
    | succ d ih => show sumTo c (n + d) + c (n + d) = _; rw [ih, none _ (by omega)]; rfl
  have := same (k - n)
  rw [show n + (k - n) = k by omega] at this
  exact ⟨by rw [← this]; exact h.topped, h.old, fun i hi => h.each i (by omega), h.kept⟩

theorem Entry.empty {e : Nat} {x y : Nat → Bool} (h : Entry e 0 x) : Entry e 0 y :=
  ⟨h.word, h.count, h.few, fun i hi => absurd hi (by omega), h.between⟩

end Kotsubu.Spec.Writer.Followed
