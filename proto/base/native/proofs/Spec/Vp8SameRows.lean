import Spec.Vp8Same
import Spec.Vp8LevelRows

/-! # The same for macroblocks

The C program has the blocks of a macroblock in one number, with two bits for each. `digits` is such a
number. -/

namespace Kotsubu.Spec.Vp8.Same

open Places (Coder Found blockAbove blockLeft kindOf keep small)
open Followed

/-- The number with these digits to the base 4 -/
def digits (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => digits f n + f n * 4 ^ n

theorem digits_less {f : Nat → Nat} (h : ∀ i, f i < 4) (n : Nat) : digits f n < 4 ^ n := by
  induction n with
  | zero => simp [digits]
  | succ n ih =>
    have := Nat.mul_le_mul_right (4 ^ n) (show f n ≤ 3 by have := h n; omega)
    simp only [digits, Nat.pow_succ]
    omega

theorem digits_bit {f : Nat → Nat} (h : ∀ i, f i < 4) (n k : Nat) : (digits f n).testBit k = (decide (k / 2 < n) && (f (k / 2)).testBit (k % 2)) := by
  induction n with
  | zero => simp [digits]
  | succ n ih =>
    have four : (4 : Nat) ^ n = 2 ^ (2 * n) := by rw [Nat.pow_mul]
    have less : digits f n < 2 ^ (2 * n) := by rw [← four]; exact digits_less h n
    have e : digits f (n + 1) = 2 ^ (2 * n) * f n + digits f n := by rw [digits, four, Nat.mul_comm (f n), Nat.add_comm]
    rw [e, Nat.testBit_two_pow_mul_add _ less, ih]
    by_cases low : k < 2 * n
    · simp [low, show k / 2 < n by omega, show k / 2 < n + 1 by omega]
    · simp only [low, ite_false]
      by_cases here : k / 2 = n
      · have : k - 2 * n = k % 2 := by omega
        simp [here, this]
      · have big : 2 ≤ k - 2 * n := by omega
        have : (f n).testBit (k - 2 * n) = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (h n) (by simpa using Nat.pow_le_pow_right (n := 2) (by omega) big))
        simp [this, show ¬k / 2 < n + 1 by omega]

theorem digits_add (f g : Nat → Nat) (n : Nat) : digits f n + digits g n = digits (fun i => f i + g i) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [digits, ← ih, Nat.add_mul]; omega

theorem digits_same {f g : Nat → Nat} {n : Nat} (h : ∀ i, i < n → f i = g i) : digits f n = digits g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [digits, ih (fun i hi => h i (by omega)), h n (by omega)]

/-- One digit -/
theorem digits_at {f : Nat → Nat} (h : ∀ i, f i < 4) {n i : Nat} (hi : i < n) : digits f n >>> (2 * i) &&& 3 = f i := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, Nat.testBit_shiftRight, digits_bit h]
  by_cases low : k < 2
  · have : (3 : Nat).testBit k = true := by rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> rfl
    simp [this, show (2 * i + k) / 2 = i by omega, show (2 * i + k) % 2 = k by omega, hi]
  · have a : (3 : Nat).testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : 3 < 2 ^ 2) (Nat.pow_le_pow_right (by omega) (by omega)))
    have b : (f i).testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (h i) (by simpa using Nat.pow_le_pow_right (n := 2) (by omega) (show 2 ≤ k by omega)))
    simp [a, b]

/-- A set of blocks as a number, with the lower bit of each one -/
def bits (b : Nat → Bool) : Nat := digits (fun i => (b i).toNat) 25

theorem toNat_less (b : Bool) : b.toNat < 4 := by cases b <;> decide

theorem bits_bit (b : Nat → Bool) (k : Nat) : (bits b).testBit k = (decide (k / 2 < 25) && decide (k % 2 = 0) && b (k / 2)) := by
  rw [bits, digits_bit (fun i => toNat_less _)]
  have : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases this with h | h <;> rw [h] <;> cases b (k / 2) <;> simp <;> intro _ <;> rfl

/-- The blocks of this set (as a number) which are s places higher -/
theorem bits_up (b m : Nat → Bool) (s : Nat) : (bits b <<< (2 * s)) % 2 ^ 64 &&& bits m = bits fun i => decide (s ≤ i) && b (i - s) && m i := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, bits_bit, bits_bit, bits_bit]
  by_cases inside : k / 2 < 25
  · by_cases above : 2 * s ≤ k
    · have a : (k - 2 * s) / 2 = k / 2 - s := by omega
      have b2 : (k - 2 * s) % 2 = k % 2 := by omega
      simp [inside, above, a, b2, show s ≤ k / 2 by omega, show k < 64 by omega, show k / 2 - s < 25 by omega]
      cases decide (k % 2 = 0) <;> cases b (k / 2 - s) <;> cases m (k / 2) <;> rfl
    · simp [above, show ¬s ≤ k / 2 by omega]
  · simp [inside]

/-- and those which are s places lower -/
theorem bits_down (b m : Nat → Bool) (s : Nat) : bits b >>> (2 * s) &&& bits m = bits fun i => decide (i + s < 25) && b (i + s) && m i := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, Nat.testBit_shiftRight, bits_bit, bits_bit, bits_bit]
  have a : (2 * s + k) / 2 = k / 2 + s := by omega
  have b2 : (2 * s + k) % 2 = k % 2 := by omega
  rw [a, b2]
  cases decide (k % 2 = 0) <;> cases b (k / 2 + s) <;> cases m (k / 2) <;> cases decide (k / 2 < 25) <;> cases decide (k / 2 + s < 25) <;> rfl

/-- What the C program knows about each block: 0 for no levels, 1 for a single one, and 2 for more -/
theorem full_bits {f : Nat → Nat} (h : ∀ i, f i ≤ 2) : (digits f 25 ||| digits f 25 >>> 1) &&& 375299968947541 = bits fun i => f i != 0 := by
  have ones : (375299968947541 : Nat) = bits fun _ => true := by decide
  rw [ones]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight, bits_bit, bits_bit, digits_bit (fun i => by have := h i; omega), digits_bit (fun i => by have := h i; omega)]
  by_cases even : k % 2 = 0
  · rw [show (1 + k) / 2 = k / 2 by omega, show (1 + k) % 2 = 1 by omega, even]
    have := h (k / 2)
    rcases (show f (k / 2) = 0 ∨ f (k / 2) = 1 ∨ f (k / 2) = 2 by omega) with e | e | e <;> rw [e] <;> cases decide (k / 2 < 25) <;> rfl
  · simp [even]

/-- The blocks of brightness with one above in the same macroblock, 4 blocks before -/
def lower (i : Nat) : Bool := decide (5 ≤ i ∧ i < 17)
/-- Those of colors, where it is 2 blocks before -/
def lowerColors (i : Nat) : Bool := i == 19 || i == 20 || i == 23 || i == 24
/-- Those with the one before on the left -/
def right (i : Nat) : Bool := decide (1 ≤ i ∧ i < 17) && i % 4 != 1 || i == 18 || i == 20 || i == 22 || i == 24

theorem masks : (5726622720 : Nat) = bits lower ∧ (353218110423040 : Nat) = bits lowerColors ∧ (300241053110608 : Nat) = bits right := by decide

/-- That is where Vp8Places.lean looks, too. -/
theorem same_places : ∀ i, i < 25 → (blockAbove i).1 = (lower i || lowerColors i) ∧ (blockLeft i).1 = right i ∧ (lower i = true → lowerColors i = false ∧ 4 ≤ i ∧ (blockAbove i).2 = i - 4) ∧
    (lowerColors i = true → 2 ≤ i ∧ (blockAbove i).2 = i - 2) ∧ (right i = true → 1 ≤ i ∧ (blockLeft i).2 = i - 1) := by decide

/-- How many neighbours of block i in other macroblocks have levels -/
def outside (above left : Nat → Bool) (i : Nat) : Nat :=
  (!(blockAbove i).1 && above (blockAbove i).2).toNat + (!(blockLeft i).1 && left (blockLeft i).2).toNat

theorem toNat_one (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide

theorem outside_less (above left : Nat → Bool) (i : Nat) : outside above left i ≤ 2 := by
  have := toNat_one (!(blockAbove i).1 && above (blockAbove i).2)
  have := toNat_one (!(blockLeft i).1 && left (blockLeft i).2)
  unfold outside
  omega

/-- The context of block i, as both programs calculate it -/
theorem context_same (above left full : Nat → Bool) (i : Nat) (hi : i < 25) :
    ((((digits (outside above left) 25 + ((bits full <<< 8) % 2 ^ 64 &&& 5726622720)) % 2 ^ 64 + ((bits full <<< 4) % 2 ^ 64 &&& 353218110423040)) % 2 ^ 64 +
      ((bits full <<< 2) % 2 ^ 64 &&& 300241053110608)) % 2 ^ 64) >>> (2 * i) &&& 3 =
    ((if (blockAbove i).1 then full else above) (blockAbove i).2).toNat + ((if (blockLeft i).1 then full else left) (blockLeft i).2).toNat := by
  obtain ⟨m1, m2, m3⟩ := masks
  have u1 : (bits full <<< 8) % 2 ^ 64 &&& bits lower = _ := bits_up full lower 4
  have u2 : (bits full <<< 4) % 2 ^ 64 &&& bits lowerColors = _ := bits_up full lowerColors 2
  have u3 : (bits full <<< 2) % 2 ^ 64 &&& bits right = _ := bits_up full right 1
  rw [m1, m2, m3, u1, u2, u3]
  let sum (j : Nat) : Nat := outside above left j + (decide (4 ≤ j) && full (j - 4) && lower j).toNat + (decide (2 ≤ j) && full (j - 2) && lowerColors j).toNat + (decide (1 ≤ j) && full (j - 1) && right j).toNat
  have inside (j : Nat) (hj : j < 25) : sum j = ((if (blockAbove j).1 then full else above) (blockAbove j).2).toNat + ((if (blockLeft j).1 then full else left) (blockLeft j).2).toNat := by
    obtain ⟨p1, p2, p3, p4, p5⟩ := same_places j hj
    simp only [sum, outside, p1, p2]
    cases h1 : lower j <;> cases h2 : lowerColors j <;> cases h3 : right j
    all_goals simp only [h1, h2, h3, Bool.false_eq_true, true_implies, false_implies, Bool.or_true, Bool.or_false, Bool.true_eq_false, false_and] at p3 p4 p5
    all_goals simp_all
    all_goals omega
  have behind (j : Nat) (hj : ¬j < 25) : sum j = outside above left j := by
    have a : lower j = false := by simp [lower]; omega
    have b : lowerColors j = false := by simp [lowerColors]; omega
    have c : right j = false := by simp [right]; omega
    simp [sum, a, b, c]
  have small (j : Nat) : sum j < 4 := by
    by_cases hj : j < 25
    · rw [inside j hj]
      have := toNat_one ((if (blockAbove j).1 then full else above) (blockAbove j).2)
      have := toNat_one ((if (blockLeft j).1 then full else left) (blockLeft j).2)
      omega
    · rw [behind j hj]; have := outside_less above left j; omega
  have total := digits_less small 25
  have e : digits sum 25 = digits (outside above left) 25 + bits (fun i => decide (4 ≤ i) && full (i - 4) && lower i) + bits (fun i => decide (2 ≤ i) && full (i - 2) && lowerColors i) +
      bits (fun i => decide (1 ≤ i) && full (i - 1) && right i) := by
    simp only [bits, digits_add]; rfl
  have big : (4 : Nat) ^ 25 < 2 ^ 64 := by decide
  rw [Nat.mod_eq_of_lt (a := digits (outside above left) 25 + _) (by omega), Nat.mod_eq_of_lt (b := 2 ^ 64) (by omega), Nat.mod_eq_of_lt (b := 2 ^ 64) (by omega), ← e, digits_at small hi]
  exact inside i hi

/- ---- A macroblock ---- -/

/-- What a bool never changes: all that the C program knows about the blocks before -/
def Kept (s t : Followed.State) : Prop := t.saidBlocks = s.saidBlocks ∧ t.saidRows = s.saidRows ∧ t.said.watched = s.said.watched

theorem kept_if {s a b : Followed.State} {p : Prop} [Decidable p] (ha : Kept s a) (hb : Kept s b) : Kept s (if p then a else b) := by split <;> assumption

theorem says_keeps (any : Followed.Any) (s : Followed.State) (b : Int) : Kept s (vp8Says any s b) := by
  have level (n m : Int) : Kept s (vp8SaysLevel any s n m) := by
    unfold vp8SaysLevel Kept
    simp only
    split <;> split <;> exact ⟨rfl, rfl, rfl⟩
  unfold vp8Says vp8SaysSize vp8SaysRange
  simp only
  repeat' first | exact level _ _ | exact (⟨rfl, rfl, rfl⟩ : _ ∧ _ ∧ _) | apply kept_if

theorem gets_keeps {any : Followed.Any} {probs : Chances} {data : File} {x y : Followed.State × Coder} (g : Gets any probs data x y) : Kept x.1 y.1 := by
  induction g with
  | here => exact ⟨rfl, rfl, rfl⟩
  | next _ _ ih =>
    obtain ⟨a, b, c⟩ := ih
    obtain ⟨a2, b2, c2⟩ := says_keeps any _ _
    exact ⟨a2.trans a, b2.trans b, c2.trans c⟩

theorem after_least (probs : Array (Array (Array Nat))) (data : File) (c : Coder) (first context : Nat) (n : Nat) : first ≤ (Places.after probs data (Places.begin c first context) n).place := by
  have one (t : Places.State) : t.place ≤ (Places.step probs data t).place := by
    unfold Places.step
    split
    · exact Nat.le_refl _
    split
    · exact Nat.le_refl _
    simp only
    generalize (if t.afterZero = true then (true, t.coder) else Places.bool data probs[coeffBands[t.place]!]![t.context]![0]! t.coder) = x
    obtain ⟨goesOn, c1⟩ := x
    cases goesOn
    · exact Nat.le_refl _
    simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    generalize Places.bool data probs[coeffBands[t.place]!]![t.context]![1]! c1 = y
    obtain ⟨isLevel, c2⟩ := y
    cases isLevel <;> exact Nat.le_succ _
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.le_trans ih (one _)

/-- Another digit where there was none -/
theorem digits_or {g : Nat → Nat} (h : ∀ j, g j ≤ 2) (i v : Nat) (hi : i < 25) (hv : v ≤ 2) (none : g i = 0) :
    digits g 25 ||| (v <<< (2 * i)) % 2 ^ 64 = digits (fun j => if j = i then v else g j) 25 := by
  apply Nat.eq_of_testBit_eq
  intro k
  have less (j : Nat) : (if j = i then v else g j) < 4 := by have := h j; split <;> omega
  rw [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, digits_bit (fun j => by have := h j; omega), digits_bit less]
  by_cases here : k / 2 = i
  · simp [here, none, hi, show k < 64 by omega, show 2 * i ≤ k by omega, show k - 2 * i = k % 2 by omega]
  · by_cases low : 2 * i ≤ k
    · have : v.testBit (k - 2 * i) = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : v < 2 ^ 2) (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [here, this]
    · simp [here, low]

/-- What the C program does with block i: it begins, wants bools until its end, and keeps what it has found. -/
def OneBlock (any : Followed.Any) (probs : Chances) (data : File) (i : Nat) (x y : Followed.State × Coder) : Prop :=
  ∃ z, Gets any probs data (vp8SaysBlock any x.1 i, x.2) z ∧ z.1.said.status ≠ 0 ∧ y = (vp8SaysBlockEnd any z.1 i, z.2)

/-- Both programs know the same before block i. -/
structure Know (any : Followed.Any) (hasY2 : Bool) (above left : Nat → Bool) (f : Found) (i : Nat) (s : Followed.State) : Prop where
  large : s.saidBlocks.large = hasY2.toNat
  next : s.saidBlocks.next = i
  outside : s.saidBlocks.outside = digits (outside above left) 25
  found : ∃ g : Nat → Nat, (∀ j, g j ≤ 2) ∧ s.saidBlocks.found = digits g 25 ∧ ∀ j, f.full j = (g j != 0)
  unread : ∀ j, i ≤ j → f.full j = false
  wrong : s.saidBlocks.wrong = 0
  level : ∀ b k : Nat, k < 16 → any.block = b → any.place = paired k → s.saidBlocks.level = f.levels b k
  others : ∀ j, i ≤ j → ∀ k, f.levels j k = 0

theorem kind_first (hasY2 : Bool) (i : Nat) : (((kindOf hasY2 i : Nat) : Int) == 0).toNat = if hasY2 = true ∧ 1 ≤ i ∧ i < 17 then 1 else 0 := by
  unfold kindOf
  by_cases a : i = 0
  · simp [a]
  by_cases b : 17 ≤ i
  · simp [a, b, show ¬i < 17 by omega]
  · cases hasY2 <;> simp [a, b, show i < 17 by omega, show 1 ≤ i by omega]

/-- What the C program keeps about a block that begins at place first and ends at place p -/
def keptOf (p first : Nat) : Nat := if p = first then 0 else if p = 1 then 1 else 2

theorem kept_less (p first : Nat) : keptOf p first ≤ 2 := by
  unfold keptOf
  split
  · omega
  · split <;> omega

theorem kept_value (p first : Nat) : ((if ((p : Int) == (first : Int)) = true then (0 : Int) else if ((p : Int) == 1) = true then 1 else 2) % 2 ^ 64).toNat = keptOf p first := by
  unfold keptOf
  simp only [beq_iff_eq, show ((p : Int) = (first : Int)) ↔ p = first by omega, show ((p : Int) = 1) ↔ p = 1 by omega]
  split
  · rfl
  · split <;> rfl

theorem kept_full {p first : Nat} (h : first ≤ p) : decide (first < p) = (keptOf p first != 0) := by
  unfold keptOf
  by_cases a : p = first
  · simp [a]
  · by_cases b : p = 1
    · have : first = 0 := by omega
      simp [b, this]
    · simp [a, b, show first < p by omega]

theorem block_same {any : Followed.Any} {probs : Chances} {data : File} {hasY2 : Bool} {above left : Nat → Bool} {f : Found} {i : Nat} {s : Followed.State}
    (a : Know any hasY2 above left f i s) (hi : i < 25) (there : ¬(i = 0 ∧ (!hasY2) = true)) (before : f.status = .complete)
    (good : (Places.block probs data hasY2 above left f i).status = .complete) :
    let f2 := Places.block probs data hasY2 above left f i
    ∃ y, OneBlock any probs data i (s, f.coder) y ∧ Know any hasY2 above left f2 (i + 1) y.1 ∧ y.2 = f2.coder := by
  obtain ⟨g, g2, found, full⟩ := a.found
  let context := ((if (blockAbove i).1 then f.full else above) (blockAbove i).2).toNat + ((if (blockLeft i).1 then f.full else left) (blockLeft i).2).toNat
  let first := if hasY2 = true ∧ 1 ≤ i ∧ i < 17 then 1 else 0
  have e : Places.block probs data hasY2 above left f i =
      let t := Places.after probs[kindOf hasY2 i]! data (Places.begin f.coder first context) 17
      { status := t.status, coder := t.coder, full := fun k => if k = i then first < t.place else f.full k, levels := fun k => if k = i then t.levels else f.levels k } := by
    unfold Places.block
    rw [ite_eq_right (by simp only [before, ne_eq, not_true, false_or]; exact there)]
  have small : context ≤ 2 := by
    have := toNat_one ((if (blockAbove i).1 then f.full else above) (blockAbove i).2)
    have := toNat_one ((if (blockLeft i).1 then f.full else left) (blockLeft i).2)
    simp only [context]; omega
  have hf : first ≤ 1 := by simp only [first]; split <;> omega
  -- The C program begins in the same way.
  have start : vp8SaysBlock any s i = vp8SaysBegin any { s with said.watched := ((i : Int) == any.block).toNat } (kindOf hasY2 i : Nat) first context := by
    have number : ∀ n : Nat, n ≤ 2 → Int.bmod ((n : Nat) : Int) (2 ^ 32) = n := by
      intro n hn; rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl <;> decide
    have same : bits (fun j => g j != 0) = bits f.full := by simp only [bits, full]
    have c := context_same above left f.full i hi
    unfold vp8SaysBlock
    simp only [a.large, a.outside, found, full_bits g2, same, show (2 * (i : Int)).toNat = 2 * i by omega, c]
    rw [number _ small]
    have kind : (if (i : Int) = 0 then (1 : Int) else if (i : Int) ≥ 17 then 2 else if ((hasY2.toNat : Nat) : Int) ≠ 0 then 0 else 3) = (kindOf hasY2 i : Nat) := by
      unfold kindOf
      cases hasY2 <;> simp <;> repeat' split
      all_goals first | rfl | omega
    have place : (((kindOf hasY2 i : Nat) : Int) == 0).toNat = first := by
      simp only [first, kindOf]
      cases hasY2 <;> repeat' split
      all_goals first | rfl | omega | simp_all
    simp only [beq_iff_eq, bne_iff_ne, decide_eq_true_eq, kind, place]
    rfl
  obtain ⟨u, gets, ended, status, place, kind, level⟩ := follows any probs data { s with said.watched := ((i : Int) == any.block).toNat } f.coder (kindOf hasY2 i) first context hf
  have least := after_least probs[kindOf hasY2 i]! data f.coder first context 17
  rw [e] at good ⊢
  simp only at good ⊢
  generalize Places.after probs[kindOf hasY2 i]! data (Places.begin f.coder first context) 17 = t at gets ended status place kind level least good ⊢
  obtain ⟨keeps, _, _⟩ := gets_keeps gets
  have keeps : u.saidBlocks = s.saidBlocks := keeps
  rw [good] at status
  simp only [ite_true] at status
  let v : Nat := keptOf t.place first
  have hv : v ≤ 2 := kept_less _ _
  have none : g i = 0 := by simpa [a.unread i (Nat.le_refl _)] using (full i).symm
  have at_first : ((u.said.kind == 0).toNat : Int) = first := by
    rw [kind]; exact congrArg (fun n : Nat => (n : Int)) (kind_first hasY2 i)
  have value : ((if (u.said.place == ((u.said.kind == 0).toNat : Int)) = true then (0 : Int) else if (u.said.place == 1) = true then 1 else 2) % 2 ^ 64).toNat = v := by
    rw [at_first, place]; exact kept_value _ _
  have end_ : (vp8SaysBlockEnd any u i).saidBlocks =
      { s.saidBlocks with found := digits (fun j => if j = i then v else g j) 25, next := i + 1, level := if (i : Int) = any.block then u.said.found else s.saidBlocks.level } := by
    unfold vp8SaysBlockEnd
    simp only [keeps, value, found, show (2 * (i : Int)).toNat = 2 * i by omega, digits_or g2 i v hi hv none, status, a.wrong]
    by_cases here : (i : Int) = any.block <;> simp [here, a.wrong] <;> decide
  refine ⟨_, ⟨(u, t.coder), by rw [start]; exact gets, by rw [status]; decide, rfl⟩, ?_, rfl⟩
  constructor
  · rw [end_]; exact a.large
  · rw [end_]; push_cast; rfl
  · rw [end_]; exact a.outside
  · rw [end_]
    refine ⟨_, fun j => ?_, rfl, fun j => ?_⟩
    · have := g2 j
      show (if j = i then v else g j) ≤ 2
      split <;> assumption
    · by_cases here : j = i
      · simp only [here, ite_true]; exact kept_full least
      · simp only [here, ite_false]; exact full j
  · intro j hj
    simp only [show ¬j = i by omega, ite_false]
    exact a.unread j (by omega)
  · rw [end_]; exact a.wrong
  · intro b k hk hb hp
    rw [end_]
    simp only [hb]
    by_cases here : b = i
    · simp only [here, ite_true]; exact level k hk hp
    · simp only [here, show ¬(i : Int) = (b : Int) by omega, ite_false]; exact a.level b k hk hb hp
  · intro j hj k
    simp only [show ¬j = i by omega, ite_false]
    exact a.others j (by omega) k

/-- The C program follows these blocks one after the other. -/
def SomeBlocks (any : Followed.Any) (probs : Chances) (data : File) : List Nat → Followed.State × Coder → Followed.State × Coder → Prop
  | [], x, y => y = x
  | i :: rest, x, y => ∃ z, OneBlock any probs data i x z ∧ SomeBlocks any probs data rest z y

/-- A macroblock with levels. Without a block for the first ones, it begins with block 1. -/
def AllBlocks (any : Followed.Any) (probs : Chances) (data : File) (hasY2 : Bool) (above left : Nat → Bool) (x y : Followed.State × Coder) : Prop :=
  SomeBlocks any probs data ((List.range 25).drop (!hasY2).toNat) (vp8SaysBlocks any x.1 hasY2.toNat (digits (outside above left) 25), x.2) y

/-- What the C program knows about a macroblock which the program in Lean has read -/
structure Read (any : Followed.Any) (hasY2 : Bool) (f : Found) (s : Followed.State) : Prop where
  large : s.saidBlocks.large = hasY2.toNat
  next : s.saidBlocks.next = 25
  wrong : s.saidBlocks.wrong = 0
  full : (s.saidBlocks.found ||| s.saidBlocks.found >>> 1) &&& 375299968947541 = bits f.full
  level : ∀ b k : Nat, k < 16 → any.block = b → any.place = paired k → s.saidBlocks.level = f.levels b k

/-- If the program in Lean reads a macroblock, the C program gets to the same blocks, levels and decoder. -/
def FollowsMacroblock : Prop :=
  ∀ (any : Followed.Any) (probs : Chances) (data : File) (s : Followed.State) (c : Coder) (hasY2 : Bool) (above left : Nat → Bool),
    let f := Places.blocks probs data c hasY2 above left
    f.status = .complete → ∃ u, AllBlocks any probs data hasY2 above left (s, c) (u, f.coder) ∧ Read any hasY2 f u

theorem follows_macroblock : FollowsMacroblock := by
  intro any probs data s c hasY2 above left f good
  -- After a block that isn't complete, nothing is.
  have stays (l : List Nat) (f : Found) (h : f.status ≠ .complete) : (l.foldl (Places.block probs data hasY2 above left) f).status ≠ .complete := by
    induction l generalizing f with
    | nil => exact h
    | cons i l ih =>
      have : Places.block probs data hasY2 above left f i = f := by unfold Places.block; rw [ite_eq_left (.inl h)]
      rw [List.foldl_cons, this]; exact ih f h
  have all (n : Nat) : ∀ (i : Nat) (f : Found) (s : Followed.State), i + n = 25 → (!hasY2).toNat ≤ i → f.status = .complete → Know any hasY2 above left f i s →
      ((List.range' i n).foldl (Places.block probs data hasY2 above left) f).status = .complete →
      ∃ y, SomeBlocks any probs data (List.range' i n) (s, f.coder) y ∧ Know any hasY2 above left ((List.range' i n).foldl (Places.block probs data hasY2 above left) f) 25 y.1 ∧
        y.2 = ((List.range' i n).foldl (Places.block probs data hasY2 above left) f).coder := by
    induction n with
    | zero =>
      intro i f s total _ _ a _
      obtain rfl : i = 25 := by omega
      exact ⟨_, rfl, a, rfl⟩
    | succ n ih =>
      intro i f s total low status a good
      rw [List.range'_succ, List.foldl_cons] at good ⊢
      have one : (Places.block probs data hasY2 above left f i).status = .complete := Classical.byContradiction fun h => stays _ _ h good
      obtain ⟨y, b, k, e⟩ := block_same (probs := probs) (data := data) a (by omega) (by rintro ⟨rfl, h⟩; rw [h] at low; simp at low) status one
      obtain ⟨z, b2, k2, e2⟩ := ih (i + 1) _ y.1 (by omega) (by omega) one k good
      refine ⟨z, ⟨y, b, ?_⟩, k2, e2⟩
      rw [← e] at b2; exact b2
  let start : Found := { status := .complete, coder := c, full := fun _ => false, levels := fun _ _ => 0 }
  have list : (List.range 25).drop (!hasY2).toNat = List.range' (!hasY2).toNat (25 - (!hasY2).toNat) := by cases hasY2 <;> decide
  have same : f = (List.range' (!hasY2).toNat (25 - (!hasY2).toNat)).foldl (Places.block probs data hasY2 above left) start := by
    show (List.range 25).foldl _ _ = _
    cases hasY2
    · rw [show List.range 25 = 0 :: List.range' 1 24 by decide, List.foldl_cons]
      congr 1
    · rw [show List.range 25 = List.range' 0 25 by decide]; rfl
  have know : Know any hasY2 above left start (!hasY2).toNat (vp8SaysBlocks any s hasY2.toNat (digits (outside above left) 25)) := by
    refine ⟨rfl, by cases hasY2 <;> rfl, rfl, ⟨fun _ => 0, by simp, ?_, by simp [start]⟩, fun _ _ => rfl, rfl, fun _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩
    show (0 : Nat) = _
    decide
  rw [same] at good
  obtain ⟨y, b, k, e⟩ := all (25 - (!hasY2).toNat) (!hasY2).toNat start _ (by cases hasY2 <;> rfl) (Nat.le_refl _) rfl know good
  rw [← same] at k e
  refine ⟨y.1, ?_, k.large, k.next, k.wrong, ?_, k.level⟩
  · unfold AllBlocks; rw [list, ← e]; exact b
  · obtain ⟨g, g2, found, full⟩ := k.found
    rw [found, full_bits g2]; simp only [bits, full]

/-- info: 'Kotsubu.Spec.Vp8.Same.follows_macroblock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms follows_macroblock

/- ---- Macroblocks behind each other ---- -/

/-- What the next macroblocks have to know -/
theorem keep_bits (hasY2 : Bool) (before full : Nat → Bool) :
    (if ((hasY2.toNat : Nat) : Int) != 0 then bits full else ((bits before &&& 1) ||| (bits full &&& 18446744073709551614))) = bits (keep hasY2 before full) := by
  cases hasY2
  · simp only [Bool.toNat_false, Int.natCast_zero, bne_self_eq_false, Bool.false_eq_true, ite_false]
    have one : ∀ k, (1 : Nat).testBit k = decide (k = 0) := fun k => by cases k <;> simp [Nat.testBit_succ]
    have mask : ∀ k, k < 50 → (18446744073709551614 : Nat).testBit k = decide (k ≠ 0) := by decide
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_and, bits_bit, bits_bit, bits_bit, one]
    by_cases inside : k / 2 < 25
    · rw [mask k (by omega)]
      by_cases zero : k = 0
      · subst zero; simp [keep]
      · by_cases low : k / 2 = 0
        · have : ¬k % 2 = 0 := by omega
          simp [this]
        · simp [zero, keep, low]
    · simp [inside]
  · have : keep true before full = full := by funext i; simp [keep]
    simp [this]

/-- The blocks with a neighbour in the macroblock above, by where it is there: 0, 12 or 2 blocks behind -/
def top (i : Nat) : Bool := decide (1 ≤ i ∧ i < 5)
def topColors (i : Nat) : Bool := i == 17 || i == 18 || i == 21 || i == 22
/-- and those with one in the macroblock on the left, 3 blocks behind or 1 -/
def side (i : Nat) : Bool := i == 1 || i == 5 || i == 9 || i == 13
def sideColors (i : Nat) : Bool := i == 17 || i == 19 || i == 21 || i == 23

theorem side_masks : (340 : Nat) = bits top ∧ (22076131901440 : Nat) = bits topColors ∧ (67372036 : Nat) = bits side ∧ (75058848464896 : Nat) = bits sideColors := by decide

theorem at_edges : ∀ i, i < 25 → (!(blockAbove i).1) = (i == 0 || top i || topColors i) ∧ (!(blockLeft i).1) = (i == 0 || side i || sideColors i) := by decide
theorem at_first : (blockAbove 0).2 = 0 ∧ (blockLeft 0).2 = 0 ∧ top 0 = false ∧ topColors 0 = false ∧ side 0 = false ∧ sideColors 0 = false := by decide
theorem from_top : ∀ i, i < 25 → top i = true → topColors i = false ∧ (blockAbove i).2 = i + 12 ∧ i + 12 < 25 := by decide
theorem from_top_colors : ∀ i, i < 25 → topColors i = true → (blockAbove i).2 = i + 2 ∧ i + 2 < 25 := by decide
theorem from_side : ∀ i, i < 25 → side i = true → sideColors i = false ∧ (blockLeft i).2 = i + 3 ∧ i + 3 < 25 := by decide
theorem from_side_colors : ∀ i, i < 25 → sideColors i = true → (blockLeft i).2 = i + 1 ∧ i + 1 < 25 := by decide

theorem first_bit (b : Nat → Bool) : bits b &&& 1 = bits fun i => i == 0 && b 0 := by
  have one : ∀ k, (1 : Nat).testBit k = decide (k = 0) := fun k => by cases k <;> simp [Nat.testBit_succ]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, bits_bit, bits_bit, one]
  by_cases zero : k = 0
  · subst zero; simp
  · by_cases low : k / 2 = 0
    · have : ¬k % 2 = 0 := by omega
      simp [this]
    · simp [zero, low]

/-- The contexts of the C program are those of the program in Lean. -/
theorem sides_same (any : Followed.Any) (s : Followed.State) (above left : Nat → Bool) : vp8SaysSides any s (bits above) (bits left) = digits (outside above left) 25 := by
  obtain ⟨m1, m2, m3, m4⟩ := side_masks
  have d1 : bits above >>> 24 &&& bits top = _ := bits_down above top 12
  have d2 : bits above >>> 4 &&& bits topColors = _ := bits_down above topColors 2
  have d3 : bits left >>> 6 &&& bits side = _ := bits_down left side 3
  have d4 : bits left >>> 2 &&& bits sideColors = _ := bits_down left sideColors 1
  unfold vp8SaysSides
  rw [m1, m2, m3, m4, d1, d2, d3, d4, first_bit, first_bit]
  let up (i : Nat) : Nat := (i == 0 && above 0).toNat + (decide (i + 12 < 25) && above (i + 12) && top i).toNat + (decide (i + 2 < 25) && above (i + 2) && topColors i).toNat
  let along (i : Nat) : Nat := (i == 0 && left 0).toNat + (decide (i + 3 < 25) && left (i + 3) && side i).toNat + (decide (i + 1 < 25) && left (i + 1) && sideColors i).toNat
  have small (a b c : Bool) : a.toNat + b.toNat + c.toNat ≤ 3 := by cases a <;> cases b <;> cases c <;> decide
  have lu := digits_less (f := up) (fun i => by have := small (i == 0 && above 0) (decide (i + 12 < 25) && above (i + 12) && top i) (decide (i + 2 < 25) && above (i + 2) && topColors i); simp only [up]; omega) 25
  have ll := digits_less (f := along) (fun i => by have := small (i == 0 && left 0) (decide (i + 3 < 25) && left (i + 3) && side i) (decide (i + 1 < 25) && left (i + 1) && sideColors i); simp only [along]; omega) 25
  have eu : digits up 25 = bits (fun i => i == 0 && above 0) + bits (fun i => decide (i + 12 < 25) && above (i + 12) && top i) + bits (fun i => decide (i + 2 < 25) && above (i + 2) && topColors i) := by
    simp only [bits, digits_add]; rfl
  have el : digits along 25 = bits (fun i => i == 0 && left 0) + bits (fun i => decide (i + 3 < 25) && left (i + 3) && side i) + bits (fun i => decide (i + 1 < 25) && left (i + 1) && sideColors i) := by
    simp only [bits, digits_add]; rfl
  have big : 2 * (4 : Nat) ^ 25 < 2 ^ 64 := by decide
  have all : digits up 25 + digits along 25 = digits (outside above left) 25 := by
    rw [digits_add]
    apply digits_same
    intro i hi
    obtain ⟨p1, p2⟩ := at_edges i hi
    have p4 := from_top i hi
    have p5 := from_top_colors i hi
    have p6 := from_side i hi
    have p7 := from_side_colors i hi
    simp only [outside, up, along, p1, p2]
    by_cases zero : i = 0
    · subst zero
      obtain ⟨a, b, c, d, e, g⟩ := at_first
      simp [a, b, c, d, e, g]
    · have zero : (i == 0) = false := by simp [zero]
      cases h1 : top i <;> cases h2 : topColors i <;> cases h3 : side i <;> cases h4 : sideColors i
      all_goals simp only [h1, h2, h3, h4, Bool.false_eq_true, true_implies, false_implies, Bool.true_eq_false, false_and] at p4 p5 p6 p7
      all_goals simp only [zero, Bool.false_and, Bool.and_false, Bool.or_false, Bool.false_or, Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_eq_true, Bool.true_or, Bool.or_true, ite_true, ite_false, Bool.toNat_false, Nat.zero_add, Nat.add_zero]
      all_goals simp_all
  omega

/-- What the C program knows before macroblock x of a row: which blocks have levels in the last one of any column, and in the
    last one of the row -/
structure KnowRow (any : Followed.Any) (s : Places.Reading) (x : Nat) (u : Followed.State) : Prop where
  x : u.saidRows.x = x
  left : u.saidRows.left = bits s.left
  above : ∀ c, c < s.above.size → any.column = c → u.saidRows.above = bits s.above[c]!

/-- What it does with a macroblock whose contexts from both sides are these. In a skipped one, there is nothing to follow. -/
def OneMacroblock (any : Followed.Any) (probs : Chances) (data : File) (kind : Places.Kind) (x fromAbove fromLeft : Nat) (u v : Followed.State × Coder) : Prop :=
  let start := vp8SaysMacroblock any u.1 x kind.skipped.toNat kind.hasY2.toNat fromAbove fromLeft
  ∃ z, (if kind.skipped then z = (start, u.2)
      else SomeBlocks any probs data ((List.range 25).drop (!kind.hasY2).toNat) (vp8SaysBlocks any start kind.hasY2.toNat start.saidRows.outside, u.2) z) ∧
    v = (vp8SaysMacroblockEnd any z.1 x kind.hasY2.toNat, z.2)

/-- What is left for the next macroblock: the neighbours on the left and above, and its number -/
def kept (large : Int) (before found : Nat) : Nat :=
  let full := (found ||| found >>> 1) &&& 375299968947541
  if large != 0 then full else (before &&& 1) ||| (full &&& 18446744073709551614)

theorem end_left (any : Followed.Any) (z : Followed.State) (x large : Int) : (vp8SaysMacroblockEnd any z x large).saidRows.left = kept large z.saidRows.left z.saidBlocks.found := by
  unfold vp8SaysMacroblockEnd; cases (x == any.column) <;> rfl

theorem end_above (any : Followed.Any) (z : Followed.State) (x large : Int) :
    (vp8SaysMacroblockEnd any z x large).saidRows.above = if x == any.column then kept large z.saidRows.above z.saidBlocks.found else z.saidRows.above := by
  unfold vp8SaysMacroblockEnd; cases (x == any.column) <;> rfl

theorem end_x (any : Followed.Any) (z : Followed.State) (x large : Int) : (vp8SaysMacroblockEnd any z x large).saidRows.x = z.saidRows.x + 1 := by
  unfold vp8SaysMacroblockEnd; cases (x == any.column) <;> rfl

theorem block_end_rows (any : Followed.Any) (z : Followed.State) (i : Int) : (vp8SaysBlockEnd any z i).saidRows = z.saidRows := by
  unfold vp8SaysBlockEnd; cases (i == any.block) <;> rfl

theorem blocks_keep {any : Followed.Any} {probs : Chances} {data : File} (l : List Nat) : ∀ {x y : Followed.State × Coder}, SomeBlocks any probs data l x y → y.1.saidRows = x.1.saidRows := by
  induction l with
  | nil => intro x y h; rw [h]
  | cons i l ih =>
    intro x y h
    obtain ⟨z, ⟨g, gets, _, e⟩, rest⟩ := h
    have a := (gets_keeps gets).2.1
    rw [ih rest, e]
    exact (block_end_rows any g.1 i).trans a

/-- The C program goes from one macroblock to the next like `next` of Vp8LevelRows.lean. The contexts that it takes for one in
    any_column are the right ones, and so are those in all columns. -/
def FollowsNext : Prop :=
  ∀ (any : Followed.Any) (probs : Chances) (data : File) (kinds : Nat → Places.Kind) (s : Places.Reading) (x : Nat) (u : Followed.State),
    s.status = .complete → x < s.above.size → KnowRow any s x u →
    let t := Places.next probs data kinds s x
    (any.column = x → vp8SaysSides any u u.saidRows.above u.saidRows.left = digits (outside s.above[x]! s.left) 25) ∧
    (t.status = .complete → ∀ fromAbove fromLeft, (fromAbove + fromLeft) % 2 ^ 64 = digits (outside s.above[x]! s.left) 25 →
      ∃ v, OneMacroblock any probs data (kinds x) x fromAbove fromLeft (u, s.coder) (v, t.coder) ∧ KnowRow any t (x + 1) v)

theorem follows_next : FollowsNext := by
  intro any probs data kinds s x u on hx know t
  refine ⟨fun h => ?_, fun good fromAbove fromLeft sides => ?_⟩
  · rw [know.left, know.above x hx h]; exact sides_same any u _ _
  have e : t = Places.next probs data kinds s x := rfl
  unfold Places.next at e
  rw [ite_eq_right (by simp [on])] at e
  simp only at e
  generalize hk : kinds x = kind at e ⊢
  generalize hf : Places.macroblock probs data kind s.above[x]! s.left s.coder = f at e
  rw [e] at good ⊢
  simp only at good ⊢
  -- What it does at the end, whatever was between
  have last (z : Followed.State) (rows : z.saidRows.above = u.saidRows.above ∧ z.saidRows.left = u.saidRows.left ∧ z.saidRows.x = u.saidRows.x)
      (full : (z.saidBlocks.found ||| z.saidBlocks.found >>> 1) &&& 375299968947541 = bits f.full) :
      KnowRow any { status := f.status, coder := f.coder, above := s.above.set! x (keep kind.hasY2 s.above[x]! f.full), left := keep kind.hasY2 s.left f.full, found := s.found.push f } (x + 1)
        (vp8SaysMacroblockEnd any z x kind.hasY2.toNat) := by
    obtain ⟨r1, r2, r3⟩ := rows
    refine ⟨?_, ?_, ?_⟩
    · rw [end_x, r3, know.x]; rfl
    · rw [end_left, kept, full, r2, know.left]; exact keep_bits _ _ _
    · intro c hc column
      have inside : c < s.above.size := by simpa using hc
      have old := know.above c inside column
      rw [end_above, kept, full, r1, old]
      by_cases here : c = x
      · subst here
        have here : (s.above.set! c (keep kind.hasY2 s.above[c]! f.full))[c]! = keep kind.hasY2 s.above[c]! f.full := by
          simp [getElem!_def, Array.getElem?_setIfInBounds, inside]
        rw [here, column, beq_self_eq_true, if_pos rfl]; exact keep_bits _ _ _
      · have : ((x : Int) == any.column) = false := by rw [column]; simp; omega
        rw [this, if_neg (by simp)]
        simp [getElem!_def, Array.getElem?_setIfInBounds, Ne.symm here]
  have begins : (vp8SaysMacroblock any u x kind.skipped.toNat kind.hasY2.toNat fromAbove fromLeft).saidRows = { u.saidRows with outside := digits (outside s.above[x]! s.left) 25 } := by
    unfold vp8SaysMacroblock vp8SaysBlocks
    simp only [sides]
    split <;> rfl
  cases skip : kind.skipped
  · unfold Places.macroblock at hf
    rw [skip] at hf
    simp only [Bool.false_eq_true, ite_false] at hf
    rw [← hf] at good
    obtain ⟨z, run, read⟩ := follows_macroblock any probs data (vp8SaysMacroblock any u x kind.skipped.toNat kind.hasY2.toNat fromAbove fromLeft) s.coder kind.hasY2 s.above[x]! s.left good
    rw [hf] at run read
    unfold AllBlocks at run
    have rows : z.saidRows = { u.saidRows with outside := digits (outside s.above[x]! s.left) 25 } := (blocks_keep _ run).trans begins
    refine ⟨_, ⟨(z, f.coder), ?_, rfl⟩, last z (by rw [rows]; exact ⟨rfl, rfl, rfl⟩) read.full⟩
    simp only [skip, Bool.false_eq_true, ite_false]
    rw [skip] at begins run
    rw [begins]; exact run
  · have f2 : f = Places.noLevels s.coder := by rw [← hf]; simp [Places.macroblock, skip]
    refine ⟨_, ⟨(vp8SaysMacroblock any u x kind.skipped.toNat kind.hasY2.toNat fromAbove fromLeft, s.coder), by simp [skip], by rw [f2]; rfl⟩, last _ (by rw [begins]; exact ⟨rfl, rfl, rfl⟩) ?_⟩
    have none : (vp8SaysMacroblock any u x kind.skipped.toNat kind.hasY2.toNat fromAbove fromLeft).saidBlocks.found = 0 := by simp [vp8SaysMacroblock, vp8SaysBlocks, skip]
    rw [none, f2]
    show (0 ||| 0 >>> 1) &&& 375299968947541 = bits fun _ => false
    decide

/-- info: 'Kotsubu.Spec.Vp8.Same.follows_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms follows_next

end Kotsubu.Spec.Vp8.Same
