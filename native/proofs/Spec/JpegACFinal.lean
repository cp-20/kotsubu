import Spec.JpegRunToken

/-! # The first scan's last run, including a possible raw suffix

The observation in end_run uses only the actual 16-bit words.
Recover both array entries from it. The upper eight plain bits
come first and up to six further bits occupy a raw token. -/

namespace Kotsubu.Spec.Jpeg.ACFinal
open Writer

def width (a : Nat) := a / 4096

def extra (a : Nat) := width a - 8

def tail (a b : Nat) := 2 ^ extra a * (a % 256) + b % 256

def says (a b n : Nat) :=
  width a < 15 ∧ a / 256 % 16 = 0 ∧
  (if extra a = 0 then b = 0 else b / 256 = 16 * extra a - 1 ∧ b % 256 < 2 ^ extra a) ∧
  tail a b < 2 ^ width a ∧ 2 ^ width a + tail a b = n

def stored (a b : Nat) := if extra a = 0 then [a] else [a, b]

theorem bounds {a b n} (h : says a b n) : 0 < n ∧ n ≤ 32767 ∧ extra a ≤ 6 := by
  obtain ⟨w, _, _, low, val⟩ := h
  have upper : 2 ^ width a ≤ 16384 := Nat.pow_le_pow_right (by decide) (show width a ≤ 14 by omega)
  have pos := Nat.two_pow_pos (width a)
  unfold extra
  omega

theorem fields {a b n} (h : says a b n) :
    width a = Ends.size n ∧ tail a b = (Ends.payload n).value := by
  have pos := (bounds h).1
  obtain ⟨_, _, _, low, val⟩ := h
  have lower : width a ≤ n.log2 := (Nat.le_log2 (Nat.ne_of_gt pos)).mpr (by omega)
  have upper : n < 2 ^ (width a + 1) := by rw [Nat.pow_succ]; omega
  have next := (Nat.log2_lt (Nat.ne_of_gt pos)).mpr upper
  have same : width a = Ends.size n := by rw [Ends.log pos]; omega
  have back := (Ends.restored pos).2
  change 2 ^ Ends.size n + (Ends.payload n).value = n at back
  rw [same] at val
  exact ⟨same, by omega⟩

theorem fragments {a b n} (h : says a b n) :
    (Fragments.first 8 (Ends.payload n)).value = a % 256 ∧
    (Fragments.last 8 (Ends.payload n)).value = b % 256 := by
  obtain ⟨w, low⟩ := fields h
  have left := h.2.2.1
  have room : b % 256 < 2 ^ extra a := by
    split at left
    next => rw [left]; exact Nat.two_pow_pos _
    next => exact left.2
  have rest : (Ends.payload n).size - 8 = extra a := by rw [extra, w]; rfl
  simp only [Fragments.first, Fragments.last, rest, ← low, tail, Nat.shiftRight_eq_div_pow,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt room,
    Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt room, Nat.add_zero, and_self]

theorem first {a b n} (h : says a b n) :
    TokenBuffer.value 1 (Fragments.head 8 (Ends.symbol n) 2 (Ends.symbol n) (Ends.payload n)) = a := by
  change Ends.symbol n * 256 + (Fragments.first 8 (Ends.payload n)).value = a
  rw [(fragments h).1, Ends.symbol, ← (fields h).1, Nat.shiftLeft_eq]
  have zero := h.2.1
  unfold width
  omega

theorem second {a b n} (h : says a b n) (more : extra a ≠ 0) :
    TokenBuffer.value 1 (Fragments.raw (Fragments.last 8 (Ends.payload n))) = b := by
  let w := Fragments.last 8 (Ends.payload n)
  have size : w.size = extra a := by rw [extra, (fields h).1]; rfl
  have left := h.2.2.1
  rw [ite_eq_right more] at left
  change Kinds.token 0 (w.size - 1) 15 * 256 + w.value = b
  have value : w.value = b % 256 := (fragments h).2
  rw [size, value, Kinds.token]
  omega

theorem both {a b n} (h : says a b n) :
    (Events.run 1 n).map (TokenBuffer.value 1) = stored a b := by
  have rest : (Ends.payload n).size - 8 = extra a := by rw [extra, (fields h).1]; rfl
  unfold Events.run Fragments.put
  simp only [ite_true, List.map_cons, first h]
  by_cases done : extra a = 0
  · rw [ite_eq_right (show ¬8 < (Ends.payload n).size by omega), stored, ite_eq_left done]
    rfl
  · rw [ite_eq_left (show 8 < (Ends.payload n).size by omega), List.map_singleton, second h done,
      stored, ite_eq_right done]

theorem count {a b n} (h : says a b n) :
    (stored a b).length = if n ≤ 511 then 1 else 2 := by
  have short := Ends.short (bounds h).1
  have rest : (Ends.payload n).size - 8 = extra a := by rw [extra, (fields h).1]; rfl
  by_cases small : n ≤ 511
  · have done : extra a = 0 := by omega
    rw [stored, ite_eq_left done, ite_eq_left small]
    rfl
  · have more : extra a ≠ 0 := by omega
    rw [stored, ite_eq_right more, ite_eq_right small]
    rfl

/-- info: 'Kotsubu.Spec.Jpeg.ACFinal.bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bounds

/-- info: 'Kotsubu.Spec.Jpeg.ACFinal.fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fields

/-- info: 'Kotsubu.Spec.Jpeg.ACFinal.fragments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fragments

/-- info: 'Kotsubu.Spec.Jpeg.ACFinal.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms first

/-- info: 'Kotsubu.Spec.Jpeg.ACFinal.second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms second

/-- info: 'Kotsubu.Spec.Jpeg.ACFinal.both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms both

/-- info: 'Kotsubu.Spec.Jpeg.ACFinal.count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms count

end Kotsubu.Spec.Jpeg.ACFinal
