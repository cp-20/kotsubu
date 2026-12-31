import Spec.JpegScans
import Spec.WriterRead
import Spec.WriterAppend

/-! # Runs of JPEG end-of-band symbols

Both put_run and run_token choose the high nibble from the highest
set bit of the run length. A low bit forced for the bit count
does not change that choice. The scan reader consumes the remaining
bits and sets its counter to the full number of blocks, including
the block it is working on. -/

namespace Kotsubu.Spec.Jpeg.Ends
open Writer

def size (blocks : Nat) := (blocks ||| 1).log2

def symbol (blocks : Nat) := size blocks <<< 4

def payload (blocks : Nat) : Word := ⟨size blocks, blocks - (1 <<< size blocks)⟩

theorem log {blocks} (nonzero : 0 < blocks) : size blocks = blocks.log2 := by
  have some : blocks ||| 1 ≠ 0 := by have := Nat.left_le_or (n := blocks) (m := 1); omega
  have low := Nat.log2_self_le (Nat.ne_of_gt nonzero)
  have below := Nat.left_le_or (n := blocks) (m := 1)
  have le := (Nat.le_log2 some).mpr (Nat.le_trans low below)
  have high : blocks ||| 1 < 2 ^ (blocks.log2 + 1) :=
    Nat.or_lt_two_pow Nat.lt_log2_self (by rw [Nat.pow_succ]; have := Nat.two_pow_pos blocks.log2; omega)
  have lt := (Nat.log2_lt some).mpr high
  unfold size
  omega

theorem category {blocks n} (nonzero : 0 < blocks) : size blocks < n ↔ blocks < 2 ^ n := by
  rw [log nonzero, Nat.log2_lt (Nat.ne_of_gt nonzero)]

theorem name {blocks} (nonzero : 0 < blocks) (few : blocks ≤ 32767) :
    symbol blocks / 16 = size blocks ∧ symbol blocks % 16 = 0 ∧ symbol blocks < 240 := by
  have := (category (n := 15) nonzero).mpr (by omega)
  simp only [symbol, Nat.shiftLeft_eq, show (2 : Nat) ^ 4 = 16 by decide]
  omega

theorem short {blocks} (nonzero : 0 < blocks) : (payload blocks).size ≤ 8 ↔ blocks ≤ 511 := by
  have := category (n := 9) nonzero
  change size blocks ≤ 8 ↔ _
  omega

theorem restored {blocks} (nonzero : 0 < blocks) :
    (payload blocks).Clean ∧ 2 ^ (payload blocks).size + (payload blocks).value = blocks := by
  have low := Nat.log2_self_le (Nat.ne_of_gt nonzero)
  have high : blocks < 2 ^ (blocks.log2 + 1) := Nat.lt_log2_self
  rw [Nat.pow_succ] at high
  simp only [Word.Clean, payload, log nonzero, Nat.shiftLeft_eq, Nat.one_mul]
  omega

theorem read {s : Scan} {c : Cursor} {file blocks} (nonzero : 0 < blocks)
    (many : s.progressive = true ∨ blocks = 1)
    (feed : Feeds .jpeg file c.bit ((payload blocks).bits .jpeg)) :
    s.endOfBand file (symbol blocks / 16) c =
      .ok { c with bit := c.bit + (payload blocks).size, ends := blocks } := by
  have allowed : (s.progressive || decide (size blocks = 0)) = true := by
    rcases many with h | rfl
    · simp [h]
    · simp [show size 1 = 0 by decide]
  have width : symbol blocks / 16 = (payload blocks).size := by
    simp [symbol, payload, Nat.shiftLeft_eq]
  have value : highBits file c.bit (payload blocks).size = .ok (payload blocks).value :=
    read_word (restored nonzero).1 feed
  rw [width, Scan.endOfBand]
  change (s.progressive || decide ((payload blocks).size = 0)) = true at allowed
  simp only [rule, allowed, ite_true, read_bind, read_pure, value, (restored nonzero).2]
/-- info: 'Kotsubu.Spec.Jpeg.Ends.log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms log

/-- info: 'Kotsubu.Spec.Jpeg.Ends.category' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms category

/-- info: 'Kotsubu.Spec.Jpeg.Ends.name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms name

/-- info: 'Kotsubu.Spec.Jpeg.Ends.short' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms short

/-- info: 'Kotsubu.Spec.Jpeg.Ends.restored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms restored

/-- info: 'Kotsubu.Spec.Jpeg.Ends.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms read

end Kotsubu.Spec.Jpeg.Ends
