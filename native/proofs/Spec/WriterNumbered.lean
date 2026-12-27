import Spec.WriterListed
import Spec.WriterCodes

/-! # number_codes() gives the codes of the format

`NumberCodes.run` is the C function number_codes() in native/vp8l-writer.c. The codes of one length follow each other in the
order of the symbols, and those of the next length begin behind them, with one more bit. The file has the bits of a code from
the highest one on, so ordered() turns them around. -/

namespace Kotsubu.Spec.Writer.Followed

theorem reverse_lt (x n : Nat) : reverseBits x n < 2 ^ n := by
  induction n generalizing x with
  | zero => simp [reverseBits]
  | succ n ih =>
    have := ih (x / 2)
    have top : x % 2 * 2 ^ n ≤ 1 * 2 ^ n := Nat.mul_le_mul_right _ (by omega)
    simp only [reverseBits, Nat.pow_succ]; omega

theorem reversed (x n i : Nat) : (reverseBits x n).testBit i = (decide (i < n) && x.testBit (n - 1 - i)) := by
  induction n generalizing x with
  | zero => simp [reverseBits]
  | succ n ih =>
    simp only [reverseBits]
    rw [Nat.mul_comm, Nat.testBit_two_pow_mul_add _ (reverse_lt (x / 2) n)]
    by_cases low : i < n
    · rw [if_pos low, ih, ← Nat.testBit_succ, show (n - 1 - i).succ = n + 1 - 1 - i by omega]
      simp only [low, show i < n + 1 by omega]
    · rw [if_neg low]
      by_cases e : i = n
      · subst e
        simp only [Nat.sub_self, show i < i + 1 by omega, decide_true, Bool.true_and, show i + 1 - 1 - i = 0 by omega, Nat.testBit_zero, Nat.mod_mod]
      · have none : (x % 2).testBit (i - n) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (Nat.pow_le_pow_right (n := 2) (i := 1) (by decide) (by omega)))
        simp only [none, show ¬ i < n + 1 by omega, decide_false, Bool.false_and]

theorem cut32 (x j : Nat) : (x % 4294967296).testBit j = (decide (j < 32) && x.testBit j) := Nat.testBit_mod_two_pow x 32 j

-- The bits of the four masks
theorem mask_one : ∀ j < 16, Nat.testBit 21845 j = decide (j % 2 = 0) := by decide
theorem mask_two : ∀ j < 16, Nat.testBit 13107 j = decide (j % 4 < 2) := by decide
theorem mask_four : ∀ j < 16, Nat.testBit 3855 j = decide (j % 8 < 4) := by decide
theorem mask_eight : ∀ j < 16, Nat.testBit 255 j = decide (j < 8) := by decide

/-- The four steps in ordered(), which exchange neighbors, pairs, groups of four, and the two bytes -/
def turned (x : Nat) : Nat :=
  let x := ((((x &&& 21845) <<< 1) % 2 ^ 32) ||| ((x >>> 1) &&& 21845))
  let x := ((((x &&& 13107) <<< 2) % 2 ^ 32) ||| ((x >>> 2) &&& 13107))
  let x := ((((x &&& 3855) <<< 4) % 2 ^ 32) ||| ((x >>> 4) &&& 3855))
  (((x &&& 255) <<< 8) % 2 ^ 32) ||| (x >>> 8)

theorem turned_bit (y : Nat) {i : Nat} (h : i < 16) (small : y < 2 ^ 16) : (turned y).testBit i = y.testBit (15 - i) := by
  have none : ∀ j, 16 ≤ j → y.testBit j = false := fun j hj => Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) hj))
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [turned, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, cut32, mask_one, mask_two, mask_four, mask_eight, none]

/-- **The lower half of an entry has the bits of the code, the first one lowest.** -/
theorem ordered_value {x n : Nat} (h : x < 2 ^ n) (long : n ≤ 15) : ordered x n &&& 65535 = reverseBits x n := by
  have shift : (16 + (2 ^ 32 - n)) % 2 ^ 32 = 16 - n := by omega
  have small : x <<< (16 - n) < 2 ^ 16 := by
    rw [Nat.shiftLeft_eq]
    have := Nat.mul_lt_mul_of_pos_right h (Nat.two_pow_pos (16 - n))
    rw [← Nat.pow_add, show n + (16 - n) = 16 by omega] at this; exact this
  have is : ordered x n = turned (x <<< (16 - n)) ||| ((n <<< 16) % 2 ^ 32) := by
    simp only [ordered, turned, shift, Nat.mod_eq_of_lt (Nat.lt_trans small (by decide : 2 ^ 16 < 2 ^ 32))]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [is, show (65535 : Nat) = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow, Nat.testBit_or, reversed]
  by_cases low : i < 16
  · rw [turned_bit _ low small, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
    simp only [low, show ¬ i ≥ 16 by omega, decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.and_false, Bool.or_false]
    by_cases inside : i < n
    · simp only [inside, show 15 - i ≥ 16 - n by omega, show 15 - i - (16 - n) = n - 1 - i by omega]
    · simp only [inside, show ¬ 15 - i ≥ 16 - n by omega, decide_false, Bool.false_and]
  · simp only [low, show ¬ i < n by omega, decide_false, Bool.false_and]

/-- The first code of each length, if c says how many codes have each one -/
def start (c : Nat → Nat) : Nat → Nat
  | 0 | 1 => 0
  | n + 2 => 2 * (start c (n + 1) + c (n + 1))

theorem masked_by {x k : Nat} {m : Int} (h : x < 2 ^ k) (few : k ≤ 16) (is : m = ((2 ^ k - 1 : Nat) : Int)) :
    Int.bmod ((((((x : Nat) : Int) % 2 ^ 32).toNat &&& (m % 2 ^ 32).toNat) : Nat) : Int) (2 ^ 32) = x := by
  have big : 2 ^ k ≤ 65536 := Nat.pow_le_pow_right (n := 2) (j := 16) (by decide) few
  have a : ((x : Int) % 2 ^ 32).toNat = x := by omega
  have c : (m % 2 ^ 32).toNat = 2 ^ k - 1 := by rw [is]; omega
  rw [a, c, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h, Int.bmod_def]
  split <;> omega

namespace NumberCodes

/-- **Each symbol gets the next code of its length.** `counts` has the number of codes for each length. The table has 2 ^ e entries,
and the limit for a length is 2 ^ d - 1. -/
theorem numbers {a : State} {n d e fuel : Nat} (number : a.n = n) (bits : 1 ≤ d ∧ d ≤ 4) (limit : a.limit = ((2 ^ d - 1 : Nat) : Int)) (few : e ≤ 16)
    (size : a.size = ((2 ^ e : Nat) : Int)) (many : n ≤ 2000) (order : ∀ p q, p < q → q < n → a.symbols p < a.symbols q) (inside : ∀ p < n, a.symbols p < 2 ^ e)
    (long : ∀ p < n, 1 ≤ a.lengths p ∧ a.lengths p < 2 ^ d) (counts : ∀ x, 1 ≤ x → x < 2 ^ d → tally a.lengths x n ≤ a.counts x)
    (room : ∀ x, 1 ≤ x → x < 2 ^ d → start a.counts x + a.counts x ≤ 2 ^ x) (enough : 2000 ≤ fuel) :
    ∀ p < n, (run fuel a).codes (a.symbols p) = ordered (start a.counts (a.lengths p) + tally a.lengths (a.lengths p) p) (a.lengths p) := by
  have most : 2 ^ d ≤ 16 := Nat.pow_le_pow_right (n := 2) (j := 4) (by decide) bits.2
  have least : 2 ≤ 2 ^ d := Nat.pow_le_pow_right (n := 2) (i := 1) (by decide) bits.1
  have low : ∀ x, 1 ≤ x → x < 2 ^ d → start a.counts x + a.counts x ≤ 32768 := fun x h1 h2 =>
    Nat.le_trans (room x h1 h2) (Nat.pow_le_pow_right (n := 2) (j := 15) (by decide) (by omega))
  let Same := fun s : State => s.symbols = a.symbols ∧ s.lengths = a.lengths ∧ s.n = n ∧ s.limit = ((2 ^ d - 1 : Nat) : Int) ∧ s.size = ((2 ^ e : Nat) : Int) ∧ s.counts = a.counts
  have one := loop_keeps (more := more1) (step := step1 fuel)
    (fun s => Same s ∧ ∃ k : Nat, s.i = k ∧ 2 ≤ k ∧ k ≤ 2 ^ d ∧ ∀ x < k, s.next x = start a.counts x) (fun s => (17 - s.i).toNat) (by
    rintro s ⟨⟨h1, h2, h3, h4, h5, h6⟩, k, now, k2, kd, done⟩ m
    simp only [more1, h4, decide_eq_true_eq] at m
    have lt : k < 2 ^ d := by omega
    have up : (step1 fuel s).i = s.i + 1 := rfl
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have there : s.i.toNat = j + 2 := by omega
    have before : (s.i - 1).toNat = j + 1 := by omega
    have new : (step1 fuel s).next = fun x => if x = j + 2 then start a.counts (j + 2) else s.next x := by
      have := low (j + 1) (by omega) (by omega)
      funext x
      simp only [step1, there, before, h6, done (j + 1) (by omega), Nat.shiftLeft_eq, Nat.pow_one]
      by_cases e : x = j + 2
      · simp only [e, if_true, start]; omega
      · simp only [e, if_false]
    refine ⟨⟨⟨h1, h2, h3, h4, h5, h6⟩, j + 3, by rw [up]; omega, by omega, by omega, fun x hx => ?_⟩, by rw [up]; omega⟩
    rw [new]
    by_cases e : x = j + 2
    · simp only [e, if_true]
    · simp only [e, if_false]; exact done x (by omega)) fuel
    { a with next := fun _ => 0, i := 2 } ⟨⟨rfl, rfl, number, limit, size, rfl⟩, 2, rfl, Nat.le_refl _, least, fun x hx => by
      rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rfl⟩ (by (try simp only); omega)
  simp only [run]
  generalize loop fuel more1 (step1 fuel) _ = b at one ⊢
  obtain ⟨⟨same, k, now, -, kd, ready⟩, over⟩ := one
  simp only [more1, same.2.2.2.1, decide_eq_false_iff_not] at over
  have full : k = 2 ^ d := by omega
  subst full
  have two := loop_keeps (more := more2) (step := step2 fuel)
    (fun s => Same s ∧ ∃ k : Nat, s.i = k ∧ k ≤ n ∧ (∀ x, 1 ≤ x → x < 2 ^ d → s.next x = start a.counts x + tally a.lengths x k) ∧
      ∀ p < k, s.codes (a.symbols p) = ordered (start a.counts (a.lengths p) + tally a.lengths (a.lengths p) p) (a.lengths p)) (fun s => (s.n - s.i).toNat) (by
    rintro s ⟨⟨h1, h2, h3, h4, h5, h6⟩, k, now, low', next, done⟩ m
    simp only [more2, decide_eq_true_eq] at m
    have lt : k < n := by omega
    have there : s.i.toNat = k := by omega
    have up : (step2 fuel s).i = s.i + 1 := rfl
    obtain ⟨l1, l2⟩ := long k lt
    have length : (Int.bmod ((((((a.lengths k : Nat) : Int) % 2 ^ 32).toNat &&& (((2 ^ d - 1 : Nat) : Int) % 2 ^ 32).toNat) : Nat) : Int) (2 ^ 32) % 2 ^ 32).toNat = a.lengths k := by
      rw [masked_by l2 (by omega) rfl]; omega
    have symbol : (Int.bmod ((((((a.symbols k : Nat) : Int) % 2 ^ 32).toNat &&& ((((2 ^ e : Nat) : Int) - 1) % 2 ^ 32).toNat) : Nat) : Int) (2 ^ 32)).toNat = a.symbols k := by
      rw [masked_by (inside k lt) few (by have := Nat.two_pow_pos e; omega), Int.toNat_natCast]
    have code : (step2 fuel s).codes = fun v => if v = a.symbols k then ordered (s.next (a.lengths k)) (a.lengths k) else s.codes v := by
      funext v; simp only [step2, h1, h2, h4, h5, there, length, symbol]
    have next' : (step2 fuel s).next = fun x => if x = a.lengths k then (s.next (a.lengths k) + 1) % 2 ^ 32 else s.next x := by
      funext x; simp only [step2, h2, h4, there, length]
    refine ⟨⟨⟨h1, h2, h3, h4, h5, h6⟩, k + 1, by rw [up]; omega, lt, fun x x1 x2 => ?_, fun p hp => ?_⟩, by rw [up]; show (s.n - (s.i + 1)).toNat < _; omega⟩
    · rw [next']
      by_cases e : x = a.lengths k
      · have := next x x1 x2; have := low x x1 x2; have := counts x x1 x2; have := tally_le a.lengths x (show k ≤ n by omega)
        subst e
        simp only [if_true, tally]; omega
      · simp only [e, if_false, tally, show a.lengths k ≠ x from fun h => e h.symm, Nat.add_zero]; exact next x x1 x2
    · rw [code]
      by_cases e : p = k
      · subst e; simp only [if_true]; rw [next _ l1 l2]
      · have ne := order p k (by omega) lt
        simp only [show a.symbols p ≠ a.symbols k by omega, if_false]; exact done p (by omega)) fuel
    { b with i := 0 } ⟨same, 0, rfl, Nat.zero_le _, fun x _ x2 => by (try simp only [tally]); exact ready x x2, fun p hp => absurd hp (Nat.not_lt_zero p)⟩
    (by have := same.2.2.1; (try simp only); omega)
  generalize loop fuel more2 (step2 fuel) _ = f at two ⊢
  obtain ⟨⟨same', k, now', low', -, done⟩, stop⟩ := two
  have := same'.2.2.1
  simp only [more2, decide_eq_false_iff_not] at stop
  obtain rfl : k = n := by omega
  exact done

end NumberCodes

end Kotsubu.Spec.Writer.Followed
