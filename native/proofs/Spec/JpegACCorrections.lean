import Spec.JpegACRunUpdate
import Spec.JpegACSlot
import Spec.JpegACRaw
import Spec.JpegRefineEnd

/-! # When to copy an end with corrections and when to redo it

An unlisted single end keeps its correction bits in the same
word unless it was already marked. A nonempty recorded run can
be changed in place only without corrections. A prior mark takes
precedence, including at a wrapped gap whose provisional word
can no longer be interpreted. -/

namespace Kotsubu.Spec.Jpeg.ACCorrections
open ACNotes ACRecord ACRunUpdate CorrectionString

def consistent (v : Cell) (bs : List Bool) :=
  v.odd = false → bs.length ≤ 13 ∧
    v.token = TokenBuffer.value 2 (RefineWords.last (word bs))

def choice (s : ACNotes.State) (marked : Bool) : RefineEnd.Kind :=
  if marked || needed s then
    if s.pending = 0 then .covered else .run s.pending
  else .packed

def join (n : Nat) (raw : List Nat) :=
  if n = 0 then raw else code 2 n :: raw

def emitted (v : Cell) (n : Nat) (raw : List Nat) :=
  if v.odd then join n raw else [v.token]

def raw (bs : List Bool) := (tokens bs).map (TokenBuffer.value 2)

theorem short {xs start n words} (v : Cell)
    (same : ACRank.rank (ACWindow.flags xs) start = ACRank.rank (ACWindow.flags xs) (start + n))
    (fits : start + n < 16 * words)
    (mark : v.odd = false → ¬ ACWrap.odd (ACWindow.flags xs) words start (start + n))
    (packed : v.odd = false → v.token = ACSlot.packed xs (start + n) n 0 none) :
    consistent v (Refine.bits (ACWindow.path xs start n)) := by
  intro clean
  have small := (ACWrap.small (by omega) same fits (mark clean)).1
  have len := ACSlot.width same
  rw [CorrectionString.size] at len
  exact ⟨by omega, (packed clean).trans (ACSlot.endWord same fits (mark clean))⟩

theorem plain {v : Cell} {bs : List Bool} (ok : consistent v bs) (ordinary : v.odd = false) :
    v.token / 2 ^ 23 = 256 + bs.length := by
  obtain ⟨short, val⟩ := ok ordinary
  have low := (value bs).1
  unfold Writer.Word.Clean at low
  rw [CorrectionString.size] at low
  have fits : (word bs).value < 2 ^ 23 :=
    Nat.lt_of_lt_of_le low (Nat.pow_le_pow_right (by decide) (by omega))
  rw [val, TokenBuffer.value]
  change ((256 + (word bs).size) * 2 ^ 23 + (word bs).value) / 2 ^ 23 = _
  rw [CorrectionString.size]
  omega

theorem fromJoin {n : Nat} (small : n ≤ 32767) (bs : List Bool) :
    join n (raw bs) =
      (RefineEnd.words 2 (if n = 0 then .covered else .run n) bs).map (TokenBuffer.value 2) := by
  unfold join
  split
  next => rfl
  next h =>
    rw [RefineEnd.words, List.map_append, EndCodes.refinement (by omega) small]
    rfl

theorem afterChange {v : Cell} {bs : List Bool} {n : Nat} (ok : consistent v bs) :
    emitted (change 2 n v) n (raw bs) = join n (raw bs) := by
  by_cases marked : (change 2 n v).odd = true
  · rw [emitted, ite_eq_left marked]
  have old : v.odd = false := by
    rw [mark] at marked
    cases h : v.odd <;> simp [h] at marked ⊢
  have directEnd : direct 2 n v.token = true := by
    rw [mark, old] at marked
    simpa using marked
  have positive := ((refinement _ _).mp directEnd).1
  have zero : bs.length = 0 := by
    have kind := plain ok old
    have width := ((refinement _ _).mp directEnd).2
    omega
  have empty := List.eq_nil_of_length_eq_zero zero
  rw [emitted, ite_eq_right marked, change, ite_eq_left directEnd, join,
    ite_eq_right (Nat.ne_of_gt positive), empty]
  rfl

theorem selected {s : ACNotes.State} {v : Cell} {bs : List Bool}
    (ok : consistent v bs) (bound : s.pending ≤ 32767) :
    emitted (if needed s then change 2 s.pending v else v) s.pending (raw bs) =
      (RefineEnd.words 2 (choice s v.odd) bs).map (TokenBuffer.value 2) := by
  cases needs : needed s
  · cases marked : v.odd
    · have token := (ok marked).2
      simp [choice, needs, marked, emitted, token, RefineEnd.words]
    · simpa [choice, needs, emitted, marked] using fromJoin bound bs
  · simpa [choice, needs, afterChange ok] using fromJoin bound bs

/-- info: 'Kotsubu.Spec.Jpeg.ACCorrections.short' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms short

/-- info: 'Kotsubu.Spec.Jpeg.ACCorrections.plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms plain

/-- info: 'Kotsubu.Spec.Jpeg.ACCorrections.fromJoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fromJoin

/-- info: 'Kotsubu.Spec.Jpeg.ACCorrections.afterChange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms afterChange

/-- info: 'Kotsubu.Spec.Jpeg.ACCorrections.selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms selected

end Kotsubu.Spec.Jpeg.ACCorrections
