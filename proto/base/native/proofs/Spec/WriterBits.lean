import Spec.WriterCodes

/-! # The two orders of bits in a codeword -/

namespace Kotsubu.Spec.Writer

abbrev high (n x : Nat) := (Word.mk n x).bits .jpeg
abbrev low (n x : Nat) := (Word.mk n x).bits .deflate

@[simp] theorem bits_length (f : Format) (w : Word) : (w.bits f).length = w.size := by
  simp [Word.bits]

@[simp] theorem high_length (n x : Nat) : (high n x).length = n := bits_length ..
@[simp] theorem low_length (n x : Nat) : (low n x).length = n := bits_length ..

theorem bits_low {f : Format} (h : f ≠ .jpeg) (n x : Nat) :
    (Word.mk n x).bits f = low n x := by simp [low, Word.bits, h]

theorem low_succ (n x : Nat) :
    low (n + 1) x = x.testBit 0 :: low n (x / 2) := by
  simp [low, Word.bits, List.range_succ_eq_map, Function.comp_def, Nat.testBit_div_two]

theorem high_succ (n x : Nat) :
    high (n + 1) x = high n (x / 2) ++ [x.testBit 0] := by
  simp only [high, Word.bits, ite_true, List.range_succ, List.map_append, List.map_cons,
    List.map_nil, Nat.add_sub_cancel, Nat.sub_self]
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [Nat.testBit_div_two, show n - 1 - i + 1 = n - i from by
    have := List.mem_range.mp hi
    omega]

theorem testBit_zero_value (x : Nat) : (x.testBit 0).toNat = x % 2 := by
  simp [Nat.testBit_zero, Bool.toNat]
  split <;> omega

private theorem low_mod (n x : Nat) : low n (x % 2 ^ n) = low n x := by
  simp only [low, Word.bits]
  apply List.map_congr_left
  intro i hi
  simp [Nat.testBit_mod_two_pow, List.mem_range.mp hi]

private theorem low_last {n x : Nat} (hx : x < 2 ^ n) (b : Nat) :
    low (n + 1) (b % 2 * 2 ^ n + x) = low n x ++ [b.testBit 0] := by
  have pos : 0 < 2 ^ n := Nat.two_pow_pos n
  have last : (b % 2 * 2 ^ n + x).testBit n = b.testBit 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.add_comm, Nat.mul_comm,
      Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt hx, Nat.zero_add, Nat.mod_mod, Nat.testBit_zero]
  have rest := (low_mod n (b % 2 * 2 ^ n + x)).symm
  rw [Nat.add_comm _ x, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx] at rest
  rw [Nat.add_comm x, Nat.mul_comm (2 ^ n)] at rest
  simp [low, Word.bits, List.range_succ, last] at rest ⊢
  exact rest

theorem reverse_fits (n x : Nat) : reverseBits x n < 2 ^ n := by
  induction n generalizing x with
  | zero => simp [reverseBits]
  | succ n ih =>
    rw [reverseBits, Nat.pow_succ]
    have bound := ih (x / 2)
    have : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases this with h | h <;> simp [h] <;> omega

theorem low_reverse (n x : Nat) : low n (reverseBits x n) = high n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [reverseBits, low_last (reverse_fits ..), high_succ, ih]

def extend (x : Nat) (b : Bool) : Nat := 2 * x + b.toNat

theorem high_value {n x : Nat} (hx : x < 2 ^ n) : (high n x).foldl extend 0 = x := by
  induction n generalizing x with
  | zero =>
    have : x = 0 := by simpa using hx
    subst x
    rfl
  | succ n ih =>
    rw [Nat.pow_succ] at hx
    rw [high_succ, List.foldl_append, ih (by omega)]
    exact (congrArg (2 * (x / 2) + ·) (testBit_zero_value x)).trans (Nat.div_add_mod x 2)

end Kotsubu.Spec.Writer
