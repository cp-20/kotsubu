import Spec.JpegDcFollowed
import Spec.JpegPlaces

/-! # The bits in a progressive DC scan

A group contains one bit per part in MCU order. There can be other bits
behind the group, including bits in the word beyond the end of the file.
Only its prefix has to agree with the entropy data. The decoder updates a
signed level whose low bits are still zero. -/

namespace Kotsubu.Spec.Jpeg.Refinement

open Places DcFollowed

/-- The end of the group follows exactly the last part of its last MCU. -/
theorem inside {count parts block part : Nat} (mcu : block < count) (slot : part < parts) :
    block * parts + part < count * parts := by
  have h := Nat.mul_le_mul_right parts (show block + 1 ≤ count from mcu)
  rw [Nat.add_mul, Nat.one_mul] at h
  omega

variable {data : File} {start used word pos value : Nat}

/-- The position in the prefix is counted from the most significant bit. -/
theorem selected (room : used ≤ 64) (there : pos < used)
    (front : word / 2 ^ (64 - used) = bitsAt data start used)
    (read : highBit data (start + pos) = .ok value) :
    word / 2 ^ (63 - pos) % 2 = value := by
  have leading := bitsAt_prefix data start (pos + 1) (used - (pos + 1))
  rw [show pos + 1 + (used - (pos + 1)) = used by omega, ← front,
      Nat.div_div_eq_div_mul, ← Nat.pow_add,
      show 64 - used + (used - (pos + 1)) = 63 - pos by omega, bitsAt] at leading
  have small := bit_small data (start + pos)
  rw [read] at leading small
  simp only [Except.toOption, Option.getD] at leading small
  omega

def change (word block parts part low : Nat) : Nat :=
  jpegDcChange {} {} word block parts part low

variable {count block parts part low : Nat}

/-- The calculation from jpeg-progress.h, including its unsigned reductions. -/
theorem gain (room : count * parts ≤ 64) (mcu : block < count) (slot : part < parts)
    (scale : low ≤ 13)
    (front : word / 2 ^ (64 - count * parts) = bitsAt data start (count * parts))
    (read : highBit data (start + (block * parts + part)) = .ok value) :
    change word block parts part low = value * 2 ^ low := by
  have there := inside mcu slot
  have bit := selected room there front read
  have small : value < 2 := by omega
  have power : 2 ^ low ≤ 2 ^ 13 := Nat.pow_le_pow_right (by decide) scale
  have fits : value * 2 ^ low < 2 ^ 32 := by
    rcases show value = 0 ∨ value = 1 by omega with h | h <;> rw [h] <;> simp <;> omega
  unfold change jpegDcChange
  rw [Nat.mod_eq_of_lt (show block * parts < 2 ^ 32 by omega),
      Nat.mod_eq_of_lt (show block * parts + part < 2 ^ 32 by omega),
      ite_eq_right (by simp; omega),
      show (63 + (2 ^ 32 - (block * parts + part))) % 2 ^ 32 = 63 - (block * parts + part) by omega,
      Nat.shiftRight_eq_div_pow]
  have mask (x : Nat) : x &&& 1 = x % 2 := by
    rw [show (1 : Nat) = 2 ^ 1 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  rw [mask, bit, Nat.mod_eq_of_lt (show value < 2 ^ 32 by omega), Nat.shiftLeft_eq, Nat.mod_eq_of_lt fits]

/-- Signed levels also have zero low bits after the first scan. -/
def Aligned (level : Int) (n : Nat) : Prop := ∃ q : Int, level = q * 2 ^ n

theorem initial {base : Int} (aligned : Aligned base low) (difference : Int) :
    Aligned (base + difference * 2 ^ low) low := by
  obtain ⟨q, rfl⟩ := aligned
  exact ⟨q + difference, (Int.add_mul ..).symm⟩

theorem clear {level : Int} (aligned : Aligned level (low + 1)) :
    level.tmod (2 ^ (low + 1)) = 0 := by
  obtain ⟨q, rfl⟩ := aligned
  exact Int.tmod_eq_zero_of_dvd ⟨q, Int.mul_comm ..⟩

theorem next {level : Int} (aligned : Aligned level (low + 1)) (bit : Nat) :
    Aligned (level + (bit : Int) * 2 ^ low) low := by
  obtain ⟨q, rfl⟩ := aligned
  refine initial ⟨q * 2, ?_⟩ _
  rw [Int.pow_succ', Int.mul_assoc]

/-- For any successful later DC scan, the change from the group adds
    exactly the new bit, consumes one bit and preserves the alignment
    needed by the next scan. No sign restriction on the previous level. -/
theorem later {s : Scan} {c out : Cursor}
    (room : count * parts ≤ 64) (mcu : block < count) (slot : part < parts)
    (scale : s.low ≤ 13)
    (front : word / 2 ^ (64 - count * parts) = bitsAt data start (count * parts))
    (position : c.bit = start + (block * parts + part))
    (aligned : Aligned c.levels[0]! (s.low + 1))
    (done : s.laterDc data c = .ok out) :
    let level := c.levels[0]! + (change word block parts part s.low : Int)
    Int.tmod c.levels[0]! (2 ^ (s.low + 1)) = 0 ∧
      out = { c with bit := c.bit + 1 }.put level ∧ Aligned level s.low := by
  unfold Scan.laterDc at done
  cases h : highBit data c.bit with
  | error e => simp [h, bind, Except.bind] at done
  | ok bit =>
    have gained := gain room mcu slot scale front (position ▸ h : highBit data (start + (block * parts + part)) = .ok bit)
    simp only [gained, Int.natCast_mul, Int.natCast_pow, Int.cast_ofNat_Int]
    refine ⟨clear aligned, ?_, next aligned bit⟩
    simp only [h, bind, Except.bind, rule] at done
    by_cases ok : s.fits (c.levels[0]! + (bit : Int) * 2 ^ s.low)
    · simp only [ok, ite_true, pure, Except.pure, Except.ok.injEq] at done
      exact done.symm
    · simp [ok] at done

/-- info: 'Kotsubu.Spec.Jpeg.Refinement.later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms later

end Kotsubu.Spec.Jpeg.Refinement
