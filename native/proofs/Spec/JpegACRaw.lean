import Spec.JpegCorrectionString
import Spec.JpegRawCorrections

/-! # The physical and logical raw JPEG correction words

The C loop promises a bit at every source position. Recover the
actual sequence of kinds and payloads from these observations,
even when a run begins in the middle of a packed source word.
The code table is not a premise of this reconstruction. -/

namespace Kotsubu.Spec.Jpeg.ACRaw
open Writer CorrectionString RawCorrections

theorem restore {w : Word} (ok : w.Clean) : word (w.bits .jpeg) = w := by
  obtain ⟨short, same⟩ := value (w.bits .jpeg)
  have len : (word (w.bits .jpeg)).size = w.size := by rw [size, bits_length]
  have original := packed_feeds .jpeg (w.bits .jpeg)
  have copied : Feeds .jpeg (asFile (packedBytes .jpeg (w.bits .jpeg))) 0 ((word (w.bits .jpeg)).bits .jpeg) := by
    rw [same]
    exact original
  have a : highBits (asFile (packedBytes .jpeg (w.bits .jpeg))) 0 w.size = .ok w.value := read_word ok original
  have b : highBits (asFile (packedBytes .jpeg (w.bits .jpeg))) 0 (word (w.bits .jpeg)).size =
      .ok (word (w.bits .jpeg)).value := read_word short copied
  rw [len, a] at b
  have equal := (Except.ok.inj b).symm
  exact (show ∀ x y : Word, x.size = y.size → x.value = y.value → x = y by
    rintro ⟨x, u⟩ ⟨y, v⟩ rfl rfl
    rfl) _ _ len equal

theorem group (k : Nat) (front back : List Bool) (whole : front.length = 16) :
    put (k + 1) (front ++ back) = Fragments.raw (word front) :: put k back := by
  cases front with
  | nil => simp at whole
  | cons b bs =>
    have len : bs.length = 15 := by simpa using whole
    rw [List.cons_append, put, ← len, List.take_left, List.drop_left]

theorem separate (k j : Nat) (left right : List Bool) (whole : left.length = 16 * k) :
    put (k + j) (left ++ right) = put k left ++ put j right := by
  induction k generalizing left with
  | zero =>
    have empty : left = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [empty, put]
  | succ k ih =>
    have front : (left.take 16).length = 16 := by rw [List.length_take]; omega
    have rest : (left.drop 16).length = 16 * k := by rw [List.length_drop]; omega
    conv => lhs; rw [← List.take_append_drop 16 left, List.append_assoc]
    conv => rhs; rw [← List.take_append_drop 16 left]
    rw [Nat.succ_add, group _ _ _ front, group k _ _ front, ih _ rest, List.cons_append]

theorem one {w : Word} (ok : w.Clean) (pos : 0 < w.size) (fits : w.size ≤ 16) :
    put 1 (w.bits .jpeg) = [Fragments.raw w] := by
  have len := bits_length .jpeg w
  have chosen : ∀ bs : List Bool, 0 < bs.length → bs.length ≤ 16 →
      put 1 bs = [Fragments.raw (word bs)] := by
    intro bs h small
    cases bs with
    | nil => simp at h
    | cons b bs =>
      rw [List.length_cons] at small
      rw [put, List.take_of_length_le (by omega), put]
  rw [chosen _ (by omega) (by omega), restore ok]

theorem physical {t n k} (h : written t n k) :
    put k (Last.bits (payload t) n k) = words t n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have before : written t n k := fun i hi => h i (by omega)
    obtain ⟨pos, _, small⟩ := h k (by omega)
    have complete : (Last.bits (payload t) n k).length = 16 * k := by
      rw [Last.length]
      unfold width at pos
      omega
    have stop : (RawCorrections.part t n k).size ≤ 16 := Nat.min_le_left _ _
    have last : put 1 (high (width n k) (payload t k)) = [Fragments.raw (RawCorrections.part t n k)] :=
      one (w := RawCorrections.part t n k) small pos stop
    have append : words t n (k + 1) = words t n k ++ [Fragments.raw (RawCorrections.part t n k)] := by
      simp [words, List.range_succ]
    rw [Last.bits, separate k 1 _ _ complete, ih before, append]
    exact congrArg (words t n k ++ ·) last

theorem equal {t string : Nat → Nat} {start stop : Nat}
    (h : written t (stop - start) ((stop - start + 15) / 16))
    (matchBit : ∀ i, start ≤ i → i < stop →
      Last.checked t start stop i = (string (i / 16)).testBit (15 - i % 16)) :
    tokens (source string start stop) = words t (stop - start) ((stop - start + 15) / 16) := by
  have len : (source string start stop).length = stop - start := by simp [source]
  have seq : Last.bits (payload t) (stop - start) ((stop - start + 15) / 16) =
      source string start stop :=
    Last.sequence _ string start stop fun i lo hi => (low lo hi).trans (matchBit i lo hi)
  rw [CorrectionString.tokens, len, ← seq, physical h]

theorem values {t string : Nat → Nat} {start stop : Nat}
    (h : written t (stop - start) ((stop - start + 15) / 16))
    (matchBit : ∀ i, start ≤ i → i < stop →
      Last.checked t start stop i = (string (i / 16)).testBit (15 - i % 16)) :
    (tokens (source string start stop)).map (TokenBuffer.value 2) =
      (List.range ((stop - start + 15) / 16)).map t := by
  rw [equal h matchBit, stored h]

/-- info: 'Kotsubu.Spec.Jpeg.ACRaw.restore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms restore

/-- info: 'Kotsubu.Spec.Jpeg.ACRaw.group' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms group

/-- info: 'Kotsubu.Spec.Jpeg.ACRaw.separate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms separate

/-- info: 'Kotsubu.Spec.Jpeg.ACRaw.one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms one

/-- info: 'Kotsubu.Spec.Jpeg.ACRaw.physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms physical

/-- info: 'Kotsubu.Spec.Jpeg.ACRaw.equal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms equal

/-- info: 'Kotsubu.Spec.Jpeg.ACRaw.values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms values

end Kotsubu.Spec.Jpeg.ACRaw
