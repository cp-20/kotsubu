import Spec.JpegPhysicalWords

/-! # Looking up a token at its physical byte offset

The caller may choose any byte suffix after the token buffer.
A token occupies two bytes, or four in the refinement scan.
Dividing a loaded word at the scan's packing shift recovers its
kind, and the remainder recovers the entire plain field. -/

namespace Kotsubu.Spec.Jpeg.PhysicalSlot
open HeaderNames TokenBuffer

def wordAt (m : Nat) (xs : List Input) (tail : List UInt8) (i : Nat) :=
  load m ((buffer m xs ++ tail).drop (i * size m))

def high (m x : Nat) := x / 2 ^ Passes.shift m
def low (m x : Nat) := x % 2 ^ Passes.shift m

variable {s : HeaderNames.Scan} {xs : List Input} {t : Input} {i : Nat}

theorem length (m : Nat) (xs : List Input) : (buffer m xs).length = xs.length * size m := by
  induction xs with
  | nil => simp [buffer]
  | cons t ts ih =>
    rw [show buffer m (t :: ts) = put m (value m t) ++ buffer m ts from rfl,
      List.length_append, ih, List.length_cons, Nat.succ_mul]
    by_cases last : m = 2 <;> simp [put, size, last, Nat.add_comm]

theorem step (m : Nat) (t : Input) (ts : List Input) (tail : List UInt8) (i : Nat) :
    wordAt m (t :: ts) tail (i + 1) = wordAt m ts tail i := by
  rw [wordAt, wordAt, show buffer m (t :: ts) = put m (value m t) ++ buffer m ts from rfl,
    List.append_assoc, Nat.succ_mul, Nat.add_comm (i * size m), ← List.drop_drop, TokenBuffer.next]

theorem loaded (m : Nat) (tail : List UInt8) (here : xs[i]? = some t)
    (bound : value m t < 2 ^ (8 * size m)) :
    wordAt m xs tail i = value m t := by
  induction xs generalizing i with
  | nil => simp at here
  | cons a as ih =>
    cases i with
    | zero =>
      have first : a = t := Option.some.inj here
      subst t
      rw [wordAt, Nat.zero_mul, List.drop_zero,
        show buffer m (a :: as) = put m (value m a) ++ buffer m as from rfl,
        List.append_assoc, TokenBuffer.little bound]
    | succ i => rw [step]; exact ih here

theorem parts (record : Decoded.Account s xs) (ht : t ∈ xs) :
    high s.mode (value s.mode t) = t.kind ∧ low s.mode (value s.mode t) = t.payload := by
  obtain ⟨clean, _, shape⟩ := record.input t ht
  have fits := Nat.lt_of_lt_of_le clean (Nat.pow_le_pow_right
    (by decide : 0 < 2) (Fields.room shape).2.2.2.1)
  simp only [high, low, value, Nat.mul_comm t.kind, Nat.mul_add_div (Nat.two_pow_pos _),
    Nat.div_eq_of_lt fits, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt fits, and_self]

theorem read (header : SquareBytes.Tables s xs) (fit : Events.fits s.mode xs)
    (tail : List UInt8) (here : xs[i]? = some t) :
    let w := wordAt s.mode xs tail i
    w = value s.mode t ∧ high s.mode w = t.kind ∧ low s.mode w = t.payload := by
  obtain ⟨record, real⟩ := SquareBytes.accounted header fit
  have ht := List.mem_of_getElem? here
  have found := loaded s.mode tail here (TokenBuffer.bound record real ht)
  exact ⟨found, by rw [found]; exact parts record ht⟩
/-- info: 'Kotsubu.Spec.Jpeg.PhysicalSlot.length' depends on axioms: [propext] -/
#guard_msgs in #print axioms length

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalSlot.step' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms step

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalSlot.loaded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms loaded

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalSlot.parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms parts

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalSlot.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms read

end Kotsubu.Spec.Jpeg.PhysicalSlot
