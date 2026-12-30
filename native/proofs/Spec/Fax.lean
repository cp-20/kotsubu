import Spec.FaxFollowed

/-! # The codes used by the TIFF fax reader

ITU-T T.4 (07/2003), tables 2, 3a, 3b and 4.
https://www.itu.int/rec/T-REC-T.4-200307-I/en

The top 1 of each numeral marks the start of the bits and is not
part of the code. The first 64 words terminate a run. Each following
word adds a multiple of 64 to its length. -/

namespace Kotsubu.Spec.Fax
open Followed

def white : Array Nat :=
  #[
    0b100110101, 0b1000111, 0b10111, 0b11000, 0b11011, 0b11100, 0b11110,
    0b11111, 0b110011, 0b110100, 0b100111, 0b101000, 0b1001000, 0b1000011,
    0b1110100, 0b1110101, 0b1101010, 0b1101011, 0b10100111, 0b10001100, 0b10001000,
    0b10010111, 0b10000011, 0b10000100, 0b10101000, 0b10101011, 0b10010011, 0b10100100,
    0b10011000, 0b100000010, 0b100000011, 0b100011010, 0b100011011, 0b100010010, 0b100010011,
    0b100010100, 0b100010101, 0b100010110, 0b100010111, 0b100101000, 0b100101001, 0b100101010,
    0b100101011, 0b100101100, 0b100101101, 0b100000100, 0b100000101, 0b100001010, 0b100001011,
    0b101010010, 0b101010011, 0b101010100, 0b101010101, 0b100100100, 0b100100101, 0b101011000,
    0b101011001, 0b101011010, 0b101011011, 0b101001010, 0b101001011, 0b100110010, 0b100110011,
    0b100110100, 0b111011, 0b110010, 0b1010111, 0b10110111, 0b100110110, 0b100110111,
    0b101100100, 0b101100101, 0b101101000, 0b101100111, 0b1011001100, 0b1011001101, 0b1011010010,
    0b1011010011, 0b1011010100, 0b1011010101, 0b1011010110, 0b1011010111, 0b1011011000, 0b1011011001,
    0b1011011010, 0b1011011011, 0b1010011000, 0b1010011001, 0b1010011010, 0b1011000, 0b1010011011]

def black : Array Nat :=
  #[
    0b10000110111, 0b1010, 0b111, 0b110, 0b1011, 0b10011, 0b10010,
    0b100011, 0b1000101, 0b1000100, 0b10000100, 0b10000101, 0b10000111, 0b100000100,
    0b100000111, 0b1000011000, 0b10000010111, 0b10000011000, 0b10000001000, 0b100001100111, 0b100001101000,
    0b100001101100, 0b100000110111, 0b100000101000, 0b100000010111, 0b100000011000, 0b1000011001010, 0b1000011001011,
    0b1000011001100, 0b1000011001101, 0b1000001101000, 0b1000001101001, 0b1000001101010, 0b1000001101011, 0b1000011010010,
    0b1000011010011, 0b1000011010100, 0b1000011010101, 0b1000011010110, 0b1000011010111, 0b1000001101100, 0b1000001101101,
    0b1000011011010, 0b1000011011011, 0b1000001010100, 0b1000001010101, 0b1000001010110, 0b1000001010111, 0b1000001100100,
    0b1000001100101, 0b1000001010010, 0b1000001010011, 0b1000000100100, 0b1000000110111, 0b1000000111000, 0b1000000100111,
    0b1000000101000, 0b1000001011000, 0b1000001011001, 0b1000000101011, 0b1000000101100, 0b1000001011010, 0b1000001100110,
    0b1000001100111, 0b10000001111, 0b1000011001000, 0b1000011001001, 0b1000001011011, 0b1000000110011, 0b1000000110100,
    0b1000000110101, 0b10000001101100, 0b10000001101101, 0b10000001001010, 0b10000001001011, 0b10000001001100, 0b10000001001101,
    0b10000001110010, 0b10000001110011, 0b10000001110100, 0b10000001110101, 0b10000001110110, 0b10000001110111, 0b10000001010010,
    0b10000001010011, 0b10000001010100, 0b10000001010101, 0b10000001011010, 0b10000001011011, 0b10000001100100, 0b10000001100101]

def either : Array Nat :=
  #[
    0b100000001000, 0b100000001100, 0b100000001101, 0b1000000010010, 0b1000000010011, 0b1000000010100, 0b1000000010101,
    0b1000000010110, 0b1000000010111, 0b1000000011100, 0b1000000011101, 0b1000000011110, 0b1000000011111]

theorem lists : codes = #[white, black] ∧ longCodes = either := by decide

def word (color i : Nat) : Nat :=
  if i < 91 then (if color = 0 then white else black)[i]! else either[i - 91]!

def length (i : Nat) : Nat := if i < 64 then i else (i - 63) * 64

variable (any : Any) (s : State) {color i n key : Nat}

theorem code (two : color < 2) (symbol : i < 104) :
    faxWord any s color i = word color i := by
  rw [faxWord, lists.1, lists.2, word]
  by_cases own : i < 91
  · rcases show color = 0 ∨ color = 1 by omega with h | h <;> subst color <;> simp [own]
  · simp only [own, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [show (i + (2 ^ 32 - 91)) % 2 ^ 32 = i - 91 by omega]

theorem pixels (symbol : i < 104) : faxRun any s i = length i ∧ length i ≤ 2560 := by
  unfold faxRun length
  by_cases ends : i < 64 <;> simp [ends] <;> omega

theorem front (bits : n ≤ 13) (look : key < 8192) :
    faxPrefix any s key n = 2 ^ n + key / 2 ^ (13 - n) := by
  have bound := Nat.pow_le_pow_right (n := 2) (by decide) bits
  have part := Nat.div_le_self key (2 ^ (13 - n))
  rw [faxPrefix, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (show 2 ^ n < 2 ^ 32 by omega),
    Nat.shiftRight_eq_div_pow, show (13 + (2 ^ 32 - n)) % 2 ^ 32 = 13 - n by omega,
    Nat.mod_eq_of_lt (by omega)]

/-- All suffixes after the code give its own run length and bit count.
The leading bit in the table is excluded from the consumed length. -/
theorem lookup (two : color < 2) (symbol : i < 104) (bits : n ≤ 13) (look : key < 8192) :
    (faxPrefix any s key n = faxWord any s color i ↔ 2 ^ n + key / 2 ^ (13 - n) = word color i) ∧
    let entry := faxEntry any s (faxRun any s i) n
    entry / 16 = length i ∧ entry % 16 = n ∧ entry < 65536 := by
  rw [code any s two symbol, front any s bits look]
  obtain ⟨run, size⟩ := pixels any s symbol
  rw [run]
  dsimp only [faxEntry]
  exact ⟨Iff.rfl, by omega, by omega, by omega⟩

/-- A vertical step is numbered from the leftmost offset, −3.
Horizontal and pass have numbers 7 and 8. Extension codes are
examined outside this table. -/
def step (v : Nat) : Nat × Nat :=
  if v / 64 = 0b1 then (3, 1)
  else if v / 16 = 0b011 then (4, 3)
  else if v / 16 = 0b010 then (2, 3)
  else if v / 16 = 0b001 then (7, 3)
  else if v / 8 = 0b0001 then (8, 4)
  else if v / 2 = 0b000011 then (5, 6)
  else if v / 2 = 0b000010 then (1, 6)
  else if v = 0b0000011 then (6, 7)
  else if v = 0b0000010 then (0, 7)
  else (0, 0)

theorem action (look : key < 128) :
    let entry := faxAction any s key
    (entry / 16, entry % 16) = step key := by
  have all : ∀ k, k < 128 →
      let e := faxAction {} {} k
      (e / 16, e % 16) = step k := by decide +kernel
  exact all key look

/-- info: 'Kotsubu.Spec.Fax.lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lookup

/-- info: 'Kotsubu.Spec.Fax.action' does not depend on any axioms -/
#guard_msgs in #print axioms action

end Kotsubu.Spec.Fax
