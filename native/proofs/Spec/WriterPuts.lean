import Spec.WriterFollowed
import Spec.Basic

/-! # put() and spill() write one bit after the other

`put` and `spill` are the C functions in native/vp8l-writer.h. put() adds a number to the bits that wait in a word, and spill()
moves complete bytes of this word to the memory. `Wrote` says which bits there are since some place, in memory and in the word
together. put() adds the bits of its number behind them, and spill() changes none. The writer always has room in the word: CBMC
proves that. -/

namespace Kotsubu.Spec.Writer.Followed

/-- Bit number i from this place on. The lowest one of each byte comes first. -/
def bitFrom (start : Pointer) (memory : Memory) (i : Nat) : Bool := (memory start.block (start.place + ((i / 8 : Nat) : Int))).testBit (i % 8)

/-- Since `start`, n bits were written, and these are their values. The last ones still wait. -/
def Wrote (start : Pointer) (memory : Memory) (b : Bits) (n : Nat) (v : Nat → Bool) : Prop :=
  ∃ k : Nat, b.out.block = start.block ∧ b.out.place = start.place + (k : Int) ∧ n = 8 * k + b.used ∧ (∀ i < 8 * k, bitFrom start memory i = v i) ∧
    ∀ i, b.bits.testBit i = (decide (i < b.used) && v (8 * k + i))

/-- Nothing yet -/
theorem Wrote.nothing (memory : Memory) {b : Bits} (used : b.used = 0) (bits : b.bits = 0) (v : Nat → Bool) : Wrote b.out memory b 0 v :=
  ⟨0, rfl, by simp, by omega, fun i h => absurd h (by omega), fun i => by simp [used, bits]⟩

/-- The bits so far, and then those of x -/
def behind (n : Nat) (v : Nat → Bool) (x : Nat) : Nat → Bool := fun i => if i < n then v i else x.testBit (i - n)

/-- **put() adds the bits of x.** -/
theorem Wrote.put {start : Pointer} {memory : Memory} {b : Bits} {n : Nat} {v : Nat → Bool} (is : Wrote start memory b n v) {x c : Nat} (small : x < 2 ^ c)
    (room : b.used + c ≤ 64) : Wrote start memory (Followed.put b x c) (n + c) (behind n v x) := by
  obtain ⟨k, block, place, number, done, waits⟩ := is
  have used : (Followed.put b x c).used = b.used + c := by
    show (b.used + c) % 2 ^ 32 = _
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨k, block, place, by omega, fun i h => ?_, fun i => ?_⟩
  · rw [done i h]; simp only [behind, show i < n by omega, if_true]
  · rw [used]
    show (b.bits ||| ((x <<< b.used) % 2 ^ 64)).testBit i = _
    rw [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, waits i]
    by_cases low : i < b.used
    · simp only [behind, low, show ¬ b.used ≤ i by omega, show 8 * k + i < n by omega, show i < b.used + c by omega, ge_iff_le, decide_true, decide_false, Bool.true_and,
        Bool.false_and, Bool.and_false, Bool.or_false, if_true]
    · by_cases high : i < b.used + c
      · simp only [behind, low, high, show b.used ≤ i by omega, show i < 64 by omega, show ¬ 8 * k + i < n by omega, show 8 * k + i - n = i - b.used by omega, ge_iff_le,
          decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.false_or, if_false]
      · have none : x.testBit (i - b.used) = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) (by omega)))
        simp only [low, high, none, decide_false, Bool.false_and, Bool.and_false, Bool.or_false]

/-- **spill() changes no bit.** -/
theorem Wrote.spill {start : Pointer} {memory : Memory} {b : Bits} {n : Nat} {v : Nat → Bool} (is : Wrote start memory b n v) (room : b.used < 64) :
    Wrote start (Followed.spill memory b).1 (Followed.spill memory b).2 n v := by
  obtain ⟨k, block, place, number, done, waits⟩ := is
  have high : b.used &&& 56 = 8 * (b.used / 8) := (by decide : ∀ u < 64, u &&& 56 = 8 * (u / 8)) b.used room
  have low : b.used &&& 7 = b.used % 8 := (by decide : ∀ u < 64, u &&& 7 = u % 8) b.used room
  refine ⟨k + b.used / 8, block, ?_, ?_, fun i h => ?_, fun i => ?_⟩
  · show b.out.place + ((b.used / 8 : Nat) : Int) = _; rw [place]; omega
  · show n = 8 * (k + b.used / 8) + (b.used &&& 7); rw [low]; omega
  · show ((b.out.store memory 8 b.bits) start.block (start.place + ((i / 8 : Nat) : Int))).testBit (i % 8) = v i
    by_cases old : i < 8 * k
    · have outside : ¬ (start.block = b.out.block ∧ b.out.place ≤ start.place + ((i / 8 : Nat) : Int) ∧ start.place + ((i / 8 : Nat) : Int) < b.out.place + ((8 : Nat) : Int)) := by
        rw [place]; omega
      simp only [Pointer.store, outside, if_false]
      exact done i old
    · have inside : start.block = b.out.block ∧ b.out.place ≤ start.place + ((i / 8 : Nat) : Int) ∧ start.place + ((i / 8 : Nat) : Int) < b.out.place + ((8 : Nat) : Int) :=
        ⟨block.symm, by rw [place]; omega, by rw [place]; omega⟩
      simp only [Pointer.store, inside, and_self, if_true]
      rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, waits]
      have at' : 8 * (start.place + ((i / 8 : Nat) : Int) - b.out.place).toNat + i % 8 = i - 8 * k := by rw [place]; omega
      rw [at']
      simp only [show i % 8 < 8 by omega, show i - 8 * k < b.used by omega, show 8 * k + (i - 8 * k) = i by omega, decide_true, Bool.true_and]
  · show (b.bits >>> (b.used &&& 56)).testBit i = (decide (i < (b.used &&& 7)) && v (8 * (k + b.used / 8) + i))
    rw [Nat.testBit_shiftRight, high, low, waits, show 8 * k + (8 * (b.used / 8) + i) = 8 * (k + b.used / 8) + i by omega]
    congr 1
    exact decide_eq_decide.mpr (by omega)

/-- **A reader gets a number back from its bits.** -/
theorem number_read {f : File} {i c x : Nat} (small : x < 2 ^ c) (bits : ∀ j < c, lowBit f (i + j) = .ok (x.testBit j).toNat) : lowBits f i c = .ok x := by
  induction c generalizing i x with
  | zero =>
    have none : x = 0 := by simp only [Nat.pow_zero] at small; omega
    subst none; rfl
  | succ c ih =>
    have first := bits 0 (by omega)
    have rest := ih (i := i + 1) (x := x / 2) (by rw [Nat.pow_succ] at small; omega) (fun j h => by
      have next := bits (j + 1) (by omega)
      rw [Nat.testBit_succ] at next
      rw [show i + 1 + j = i + (j + 1) by omega]; exact next)
    rw [Nat.add_zero] at first
    simp only [lowBits, first, rest, bind, Except.bind, pure, Except.pure, Nat.testBit_zero]
    congr 1
    by_cases odd : x % 2 = 1
    · simp only [odd, decide_true, Bool.toNat_true]; omega
    · simp only [odd, decide_false, Bool.toNat_false]; omega

end Kotsubu.Spec.Writer.Followed
