import Spec.Vp8SmallModes

/-! # A VP8 small mode in the 64-bit word

The first load gives at least 24 bits for four decisions. The fourth can
shift the word as many as four places past its last bit. The next load must
then put back the bits the definition has already read. -/

namespace Kotsubu.Spec.Vp8.Places

open Jpeg.Places (bitsAt)

namespace Fast

/-- Isolate the 1 after the last bit of the data, as in the count of trailing
    zeros in the C reader. -/
theorem marker {w k y : Nat} (shape : w = (2 * y + 1) * 2 ^ k)
    (hk : k < 64) (lt : w < 2 ^ 64) :
    w ≠ 0 ∧ (w % 2 ^ 32 = 0 ↔ 32 ≤ k) ∧ (w &&& (2 ^ 64 - w)).log2 = k := by
  have pos := Nat.two_pow_pos k
  have less : 2 ^ k < (2 : Nat) ^ (k + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have eq : w = 2 ^ (k + 1) * y + 2 ^ k := by rw [shape, Nat.pow_succ]; grind
  have low (i : Nat) : w.testBit i = if i < k + 1 then decide (k = i) else y.testBit (i - (k + 1)) := by
    rw [eq, Nat.testBit_two_pow_mul_add y less, Nat.testBit_two_pow]
  refine ⟨by omega, ⟨?_, ?_⟩, ?_⟩
  · intro hz
    by_cases h : k < 32
    · have z := Nat.testBit_mod_two_pow w 32 k
      simp [hz, low, h] at z
    · omega
  · intro h
    rw [shape]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 h) (Nat.dvd_mul_left _ _))
  · suffices w &&& (2 ^ 64 - w) = 2 ^ k by rw [this, Nat.log2_two_pow]
    have sub : w - 1 = 2 ^ (k + 1) * y + (2 ^ k - 1) := by omega
    have high (i : Nat) :
        (2 ^ 64 - w).testBit i = (decide (i < 64) &&
          !(if i < k + 1 then decide (i < k) else y.testBit (i - (k + 1)))) := by
      have t := Nat.testBit_two_pow_sub_succ (x := w - 1) (n := 64) (by omega) i
      rw [show w - 1 + 1 = w by omega, sub, Nat.testBit_two_pow_mul_add y (by omega : 2 ^ k - 1 < 2 ^ (k + 1)),
        Nat.testBit_two_pow_sub_one] at t
      exact t
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, low, high, Nat.testBit_two_pow]
    split <;> grind

theorem word_lt {c : Coder} (data : File) {n : Nat} (g : c.good) (hn : n ≤ 55) :
    word data c n < 2 ^ 64 := by
  obtain ⟨eq, lim⟩ := word_eq data c n hn
  obtain ⟨_, _, _⟩ := g
  omega

theorem short_lt {c : Coder} {d w : Nat} (g : c.good) (hd : d ≤ 4)
    (shape : w = (2 * (c.value / 2 ^ d) + 1) * 2 ^ (55 + d)) : w < 2 ^ 64 := by
  have vs : c.value / 2 ^ d < 2 ^ (8 - d) := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d)).mpr
    rw [← Nat.pow_add, show 8 - d + d = 8 by omega]
    obtain ⟨_, _, _⟩ := g
    omega
  have top : (2 : Nat) ^ 64 = 2 ^ (8 - d + 1) * 2 ^ (55 + d) := by
    rw [← Nat.pow_add, show 8 - d + 1 + (55 + d) = 64 by omega]
  rw [shape, top, Nat.pow_succ]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)

variable {data : File} {c : Coder} {b : Buffer}

theorem load {k y : Nat} (data : File) (b : Buffer) (shape : b.value = (2 * y + 1) * 2 ^ k)
    (hk : k < 64) (lo : 32 ≤ k) (lt : b.value < 2 ^ 64) :
    moreBits data b = ⟨b.pos + 4, b.range,
      b.value + (2 * bitsAt data (8 * b.pos) 32 + 1) * 2 ^ (k - 32) - 2 ^ k⟩ := by
  obtain ⟨nz, zero, count⟩ := marker shape hk lt
  simp [moreBits, zero.mpr lo, nz, count]

theorem more (g : c.good) (h : Holds data c b) (room : b.pos + 4 ≤ data.size) :
    Holds data c (moreBits data b) ∧ c.bit + 24 ≤ 8 * (moreBits data b).pos ∧
    b.pos ≤ (moreBits data b).pos ∧ (moreBits data b).pos ≤ b.pos + 4 := by
  obtain ⟨_, lo, hi, r, w⟩ := h
  have lim : 8 * b.pos - c.bit ≤ 55 := by omega
  have lt : b.value < 2 ^ 64 := w ▸ word_lt data g lim
  have shape := w
  unfold word at shape
  by_cases many : c.bit + 24 ≤ 8 * b.pos
  · have nz : b.value % 2 ^ 32 ≠ 0 := by
      intro zero
      have := (marker shape (by omega) lt).2.1.mp zero
      omega
    rw [moreBits, ite_eq_left nz]
    exact ⟨⟨by omega, lo, hi, r, w⟩, many, Nat.le_refl _, by omega⟩
  · rw [load data b shape (by omega) (by omega) lt]
    refine ⟨⟨room, by dsimp; omega, by dsimp; omega, r, ?_⟩, by dsimp; omega, by dsimp; omega, Nat.le_refl _⟩
    have eq := filled data c (8 * b.pos - c.bit) 32 (by omega)
    rw [show c.bit + (8 * b.pos - c.bit) = 8 * b.pos by omega,
      show 8 * b.pos - c.bit + 32 = 8 * (b.pos + 4) - c.bit by omega, ← w] at eq
    dsimp
    rw [eq, Nat.add_sub_cancel]

theorem restore {d : Nat} (g : c.good) (r : b.range = c.range) (atBit : c.bit = 8 * b.pos + d)
    (hd : d ≤ 4) (short : Short data c d b.value) (room : b.pos + 4 ≤ data.size) :
    Holds data c (moreBits data b) ∧ c.bit + 24 ≤ 8 * (moreBits data b).pos ∧
    b.pos ≤ (moreBits data b).pos ∧ (moreBits data b).pos ≤ b.pos + 4 := by
  rw [load data b short.2.2 (by omega) (by omega) (short_lt g hd short.2.2)]
  refine ⟨⟨room, by dsimp; omega, by dsimp; omega, r, ?_⟩, by dsimp; omega, by dsimp; omega, Nat.le_refl _⟩
  have eq := filled_short data c d 32 b.value short (by omega) (by decide)
  rw [show c.bit - d = 8 * b.pos by omega, show 32 - d = 8 * (b.pos + 4) - c.bit by omega] at eq
  dsimp
  rw [eq, Nat.add_sub_cancel]


theorem advance (data : File) (p : Nat) (c : Coder) :
    c.bit ≤ (bool data p c).2.bit ∧ (bool data p c).2.bit ≤ c.bit + 7 := by
  simp only [bool, moves]
  omega

theorem decision (p : Nat) (hp : p < 256) (g : c.good) (h : Holds data c b)
    (someBits : c.bit + 1 ≤ 8 * b.pos) :
    ∃ v next last, bool data p c = (v, next) ∧ bufferedBool p b = (v, last) ∧
      next.good ∧ c.bit ≤ next.bit ∧ next.bit ≤ c.bit + 7 ∧ last.pos = b.pos ∧
      last.range = next.range ∧ (next.bit ≤ 8 * b.pos → Holds data next last) ∧
      (8 * b.pos ≤ next.bit → Short data next (next.bit - 8 * b.pos) last.value) := by
  obtain ⟨sz, _, hi, r, w⟩ := h
  have rn : 8 * b.pos - c.bit ≤ 55 := by omega
  have endPos : c.bit + (8 * b.pos - c.bit) = 8 * b.pos := by omega
  have ok := words data c p (8 * b.pos - c.bit) hp g rn
  have past := last_bools data c p (8 * b.pos - c.bit) hp g (by omega) rn
  dsimp only at ok past
  rw [endPos] at ok past
  have limits := advance data p c
  have good := bool_good data p c hp g
  simp only [bufferedBool, r, w]
  generalize bool data p c = plain at ok past limits good ⊢
  generalize wordBool p c.range (word data c (8 * b.pos - c.bit)) = actual at ok past ⊢
  obtain ⟨v, next⟩ := plain
  obtain ⟨u, range, value⟩ := actual
  change u = v ∧ range = next.range ∧ (next.bit ≤ 8 * b.pos → value = _) at ok
  obtain ⟨rfl, rfl, same⟩ := ok
  refine ⟨_, _, _, rfl, rfl, good, limits.1, limits.2, rfl, rfl, ?_, fun h => (past h).1⟩
  intro inside
  have low : c.bit ≤ next.bit := limits.1
  exact ⟨sz, inside, by dsimp; omega, rfl, same inside⟩

theorem little_endian (xs : List Nat) (bound : ∀ x ∈ xs, x < 256) (i : Nat) (hi : i < xs.length) :
    xs.foldr (fun byte w => byte + 256 * w) 0 / 256 ^ i % 256 = xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    have lt := bound x (by simp)
    simp only [List.foldr_cons]
    cases i with
    | zero => simp only [Nat.pow_zero, Nat.div_one, List.getElem_cons_zero]; omega
    | succ i =>
      rw [Nat.pow_succ, Nat.mul_comm (256 ^ i) 256, ← Nat.div_div_eq_div_mul]
      rw [show (x + 256 * xs.foldr (fun byte w => byte + 256 * w) 0) / 256 =
        xs.foldr (fun byte w => byte + 256 * w) 0 by omega]
      exact ih (by intros v hv; exact bound v (by simp [hv])) i (by simpa using hi)

theorem packed {p : Array Nat} (sz : p.size = 9) (hp : ∀ v ∈ p, v < 256) (i : Nat) (hi : i < 9) :
    packedProbs p i = p[i]! := by
  by_cases last : i = 8
  · simp [packedProbs, last]
  have low : i < 8 := by omega
  have bound : ∀ v ∈ (p.extract 0 8).toList, v < 256 := by
    intro v hv
    simp at hv
    exact hp v (Array.mem_toList_iff.mp (List.mem_of_mem_take hv))
  have len : i < (p.extract 0 8).toList.length := by simpa [sz] using low
  simp only [packedProbs, ite_eq_right last]
  rw [← Array.foldr_toList, little_endian _ bound i len,
    getElem!_pos p i (by omega)]
  simp only [Array.getElem_toList, Array.getElem_extract, Nat.zero_add]

end Fast
end Kotsubu.Spec.Vp8.Places
