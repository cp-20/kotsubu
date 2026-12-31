import Spec.JpegACTail
import Spec.JpegACReadEnd

/-! # Flush the JPEG run when there are corrections at the tail

Without a trailing correction the count passes to the next chunk.
Otherwise exactly one run token comes before the raw correction
words. Those bits can belong to more than one block. -/

namespace Kotsubu.Spec.Jpeg.ACTailWords
open ACRank ACWindow ACTail ACReadEnd

def corrections (xs : Nat → ACChange.Cell) (n : Nat) :=
  let start := first (flags xs) n
  ACWindow.raw xs start (n - start)

def send (own : Mask) (n run : Nat) (t : Nat → Nat) : List Nat × Nat :=
  if 0 < n ∧ own (n - 1) = false then
    (ACRunUpdate.code 2 run :: ACRebuild.physical t (first own n) n, 0)
  else ([], run)

theorem empty {xs : Nat → ACChange.Cell} {n} (small : n ≤ 2048) :
    (corrections xs n).length = n - first (flags xs) n ∧
      (corrections xs n = [] ↔ ¬ remains (flags xs) n) := by
  have len : (corrections xs n).length = n - first (flags xs) n := ACSlot.countBits _ _ _
  refine ⟨len, ?_⟩
  rw [← List.length_eq_zero_iff, len, test small]
  omega

theorem kept {xs : Nat → ACChange.Cell} {n run t} (small : n ≤ 2048)
    (no : corrections xs n = []) : send (flags xs) n run t = ([], run) := by
  have h := (empty small).2.mp no
  exact ite_eq_right h

def saved (xs : Nat → ACChange.Cell) (string t : Nat → Nat) (n : Nat) :=
  let fromEntry := first (flags xs) n
  masks xs string fromEntry (n - fromEntry) ∧
  separate t string fromEntry (n - fromEntry)

theorem payload {xs string t n} (small : n ≤ 2048) (known : saved xs string t n) :
    ACRebuild.physical t (first (flags xs) n) n = ACCorrections.raw (corrections xs n) := by
  let i := first (flags xs) n
  have stop : i + (n - i) = n := Nat.add_sub_of_le (ACTail.last (own := flags xs) small).1
  have same : rank (flags xs) i = rank (flags xs) (i + (n - i)) := by
    rw [stop]
    exact (ACTail.last (own := flags xs) small).2.1
  have bits := matchBits same known.1 known.2
  rw [← exactBits same, stop] at bits
  exact (ACRebuild.part bits).1

def wanted (mode run : Nat) (bs : List Bool) :=
  RefineEnd.words mode (.run run) bs

attribute [local irreducible] RefineEnd.words

theorem sent {xs string t n run} (small : n ≤ 2048) (known : saved xs string t n)
    (some : corrections xs n ≠ []) (pos : 0 < run) (bound : run ≤ 32767) :
    send (flags xs) n run t =
      ((wanted 2 run (corrections xs n)).map (TokenBuffer.value 2), 0) := by
  have live : remains (flags xs) n := by
    rw [test small]
    have len := (empty (xs := xs) small).1
    have has : (corrections xs n).length ≠ 0 := fun h => some (List.length_eq_zero_iff.mp h)
    omega
  have raw := ACCorrections.fromJoin bound (corrections xs n)
  rw [ACCorrections.join, ite_eq_right (Nat.ne_of_gt pos), ite_eq_right (Nat.ne_of_gt pos)] at raw
  unfold remains at live
  rw [send, ite_eq_left live, payload small known, raw, wanted]

theorem length (xs : Nat → ACChange.Cell) (n run : Nat) (t : Nat → Nat) (small : n ≤ 2048) :
    (send (flags xs) n run t).1.length =
      (if corrections xs n = [] then 0 else 1 + ((corrections xs n).length + 15) / 16) := by
  by_cases none : corrections xs n = []
  · rw [kept small none, ite_eq_left none]
    rfl
  have live : remains (flags xs) n := by
    rw [test small]
    have len := (empty (xs := xs) small).1
    have has : (corrections xs n).length ≠ 0 := fun h => none (List.length_eq_zero_iff.mp h)
    omega
  unfold remains at live
  rw [send, ite_eq_left live, ite_eq_right none, (empty (xs := xs) small).1]
  simp [ACRebuild.physical, Nat.add_comm]
/-- info: 'Kotsubu.Spec.Jpeg.ACTailWords.empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms empty

/-- info: 'Kotsubu.Spec.Jpeg.ACTailWords.kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms kept

/-- info: 'Kotsubu.Spec.Jpeg.ACTailWords.payload' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms payload

/-- info: 'Kotsubu.Spec.Jpeg.ACTailWords.sent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sent

/-- info: 'Kotsubu.Spec.Jpeg.ACTailWords.length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms length

end Kotsubu.Spec.Jpeg.ACTailWords
