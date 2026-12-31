import Spec.JpegACWindow

/-! # The packed words for an ordinary refinement sign or end

Match the numeric token made by last_kinds to the word that
selects a table entry. Zeros in a path are absent from the
sequence of corrections. They occur only in the symbol number. -/

namespace Kotsubu.Spec.Jpeg.ACSlot
open ACWindow ACRank Refine CorrectionString

def kind (zeros n : Nat) : Option Bool → Nat
  | some _ => 16 * zeros + (n + 1)
  | none => 256 + n

def packed (xs : Nat → ACChange.Cell) (stop n zeros : Nat) (sign : Option Bool) :=
  (kind zeros n sign <<< 23) + (word (plain xs stop n sign)).value

theorem countBits (xs : Nat → ACChange.Cell) (start n : Nat) :
    (ACWindow.raw xs start n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ACWindow.raw, ih]

theorem width {xs start n}
    (same : rank (flags xs) start = rank (flags xs) (start + n)) :
    (word (bits (path xs start n))).size = n := by
  rw [size, ← exactBits same, countBits]

theorem digit (p : Bool) (bs : List Bool) :
    (word (p :: bs)).value = (p.toNat <<< (word bs).size) + (word bs).value := by
  exact (Nat.shiftLeft_add_eq_or_of_lt (value bs).1 p.toNat).symm

theorem endWord {xs start n words}
    (same : rank (flags xs) start = rank (flags xs) (start + n))
    (fits : start + n < 16 * words) (short : ¬ ACWrap.odd (flags xs) words start (start + n)) :
    packed xs (start + n) n 0 none =
      TokenBuffer.value 2 (RefineWords.last (word (bits (path xs start n)))) := by
  rw [packed, kind, ending same fits short, RefineWords.ended, width same, Nat.add_comm n 256]

theorem signWord {xs prev n words} (earlier : flags xs prev = true)
    (same : rank (flags xs) (prev + 1) = rank (flags xs) (prev + 1 + n))
    (fits : prev + 1 + n < 16 * words)
    (short : ¬ ACWrap.odd (flags xs) words (prev + 1) (prev + 1 + n)) (positive : Bool) (zeros : Nat) :
    packed xs (prev + 1 + n) n zeros (some positive) =
      TokenBuffer.value 2 (RefineWords.sign zeros positive (word (bits (path xs (prev + 1) n)))) := by
  rw [packed, kind, ACWindow.sign earlier same fits short, digit,
    RefineWords.signed _ _ (value _).1, width same, Nat.add_assoc]

theorem emitted {xs prev n words} (earlier : flags xs prev = true)
    (same : rank (flags xs) (prev + 1) = rank (flags xs) (prev + 1 + n))
    (fits : prev + 1 + n < 16 * words)
    (short : ¬ ACWrap.odd (flags xs) words (prev + 1) (prev + 1 + n)) (positive : Bool) (p : Path)
    (corrections : bits p = bits (path xs (prev + 1) n)) (few : zeros p < 16) :
    let inputs := RefineOp.words ⟨p, .fresh positive true⟩
    Events.fits 2 inputs ∧ inputs.map (TokenBuffer.value 2) =
      [packed xs (prev + 1 + n) n (zeros p) (some positive)] := by
  have bound := (ACWrap.small (by omega) same fits short).1
  have room : (word (bits (path xs (prev + 1) n))).size ≤ 13 := by rw [width same]; omega
  have out := RefineWords.signFits few (value _).1 room positive
  have one : RefineOp.words ⟨p, .fresh positive true⟩ =
      [RefineWords.sign (zeros p) positive (word (bits (path xs (prev + 1) n)))] := by
    simp [RefineOp.words, RefineOp.extra, RefineOp.fieldWord, corrections]
    rfl
  dsimp only
  rw [one, signWord earlier same fits short positive (zeros p)]
  exact ⟨out, rfl⟩

/-- info: 'Kotsubu.Spec.Jpeg.ACSlot.countBits' depends on axioms: [propext] -/
#guard_msgs in #print axioms countBits

/-- info: 'Kotsubu.Spec.Jpeg.ACSlot.width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms width

/-- info: 'Kotsubu.Spec.Jpeg.ACSlot.digit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms digit

/-- info: 'Kotsubu.Spec.Jpeg.ACSlot.endWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms endWord

/-- info: 'Kotsubu.Spec.Jpeg.ACSlot.signWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms signWord

/-- info: 'Kotsubu.Spec.Jpeg.ACSlot.emitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms emitted

end Kotsubu.Spec.Jpeg.ACSlot
