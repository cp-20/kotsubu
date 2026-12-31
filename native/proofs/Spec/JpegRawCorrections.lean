import Spec.JpegRefine
import Spec.JpegLast

/-! # The raw words of put_last_bits

A physical word has its kind above the 23-bit payload. Its
correction bits occupy at most the low sixteen positions. Read
a whole string in order, including a final short word, using the
bit positions of the C contract. -/

namespace Kotsubu.Spec.Jpeg.RawCorrections
open Writer Coefficient

def payload (t : Nat → Nat) (i : Nat) := t i % 2 ^ 23

def width (n i : Nat) := min 16 (n - 16 * i)

def part (t : Nat → Nat) (n i : Nat) : Word := ⟨width n i, payload t i⟩

def words (t : Nat → Nat) (n k : Nat) :=
  (List.range k).map fun i => Fragments.raw (part t n i)

def written (t : Nat → Nat) (n k : Nat) :=
  ∀ i, i < k → 0 < width n i ∧ t i / 2 ^ 23 = 15 + 16 * (width n i - 1) ∧
    payload t i < 2 ^ width n i

theorem stored {t n k} (h : written t n k) :
    (words t n k).map (TokenBuffer.value 2) = (List.range k).map t := by
  rw [words, List.map_map]
  apply List.map_congr_left
  intro i hi
  obtain ⟨_, kind, _⟩ := h i (List.mem_range.mp hi)
  have same : (Fragments.raw (part t n i)).kind = t i / 2 ^ 23 := by
    rw [kind]
    simp [Fragments.raw, part, Kinds.token, Nat.add_comm]
  change (Fragments.raw (part t n i)).kind * 2 ^ 23 + payload t i = t i
  rw [same, Nat.mul_comm]
  exact Nat.div_add_mod _ _

theorem encoded {t n k} (h : written t n k) : Events.fits 2 (words t n k) := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  obtain ⟨pos, _, small⟩ := h i (List.mem_range.mp hi)
  refine ⟨small, ⟨0, Fields.Shape.raw (.inr (.inl rfl)) pos ?_⟩, by omega⟩
  exact Nat.min_le_left _ _

theorem streamed {s : HeaderNames.Scan} {t n k} (ok : ready s (words t n k)) :
    s.stream (words t n k) = Last.bits (payload t) n k := by
  induction k with
  | zero => simp [words, HeaderNames.Scan.stream, Last.bits]
  | succ k ih =>
    have more : words t n (k + 1) = words t n k ++ [Fragments.raw (part t n k)] := by
      simp [words, List.range_succ]
    rw [more] at ok ⊢
    have rest : ready s (words t n k) := fun x hx => ok x (List.mem_append.mpr (.inl hx))
    have one := PrefixField.uncoded (ok (Fragments.raw (part t n k)) (by simp))
    rw [BandProgram.emitted, ih rest, Last.bits]
    simp [HeaderNames.Scan.stream, one]
    rfl

theorem low {t : Nat → Nat} {start stop i} (lo : start ≤ i) (hi : i < stop) :
    Last.checked (payload t) start stop i = Last.checked t start stop i := by
  rw [Last.index _ lo hi, Last.index _ lo hi, payload, Nat.testBit_mod_two_pow]
  have inside : min 16 (stop - start - 16 * ((i - start) / 16)) - 1 - (i - start) % 16 < 23 := by
    omega
  simp [inside]

def source (string : Nat → Nat) (start stop : Nat) :=
  (List.range (stop - start)).map fun j =>
    (string ((start + j) / 16)).testBit (15 - (start + j) % 16)

theorem ordered {s : HeaderNames.Scan} {t string : Nat → Nat} {start stop : Nat}
    (known : ready s (words t (stop - start) ((stop - start + 15) / 16)))
    (matchesBits : ∀ i, start ≤ i → i < stop →
      Last.checked t start stop i = (string (i / 16)).testBit (15 - i % 16)) :
    s.stream (words t (stop - start) ((stop - start + 15) / 16)) = source string start stop := by
  rw [streamed known]
  exact Last.sequence _ string start stop fun i lo hi => (low lo hi).trans (matchesBits i lo hi)

/-- info: 'Kotsubu.Spec.Jpeg.RawCorrections.stored' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms stored

/-- info: 'Kotsubu.Spec.Jpeg.RawCorrections.encoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms encoded

/-- info: 'Kotsubu.Spec.Jpeg.RawCorrections.streamed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms streamed

/-- info: 'Kotsubu.Spec.Jpeg.RawCorrections.low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms low

/-- info: 'Kotsubu.Spec.Jpeg.RawCorrections.ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ordered

end Kotsubu.Spec.Jpeg.RawCorrections
