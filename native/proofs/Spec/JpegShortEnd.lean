import Spec.JpegShortLookup

/-! # The optional initial end before places one through eight

Select the emitted words from the recorded count or from an
implicit end. No record or slot is needed for a run of length
zero. The level positions have their own compact numbering. -/

namespace Kotsubu.Spec.Jpeg.ShortEnd
open ACNotes ShortNotes ShortLookup ACRunUpdate ACOneEnd ACEndSlot InitialList

theorem emit {k n : Nat} {ws : List Nat} (marked : Bool)
    (positive : 0 < n) (small : n ≤ 32767)
    (h : observation k ⟨provisional 1, marked⟩ ws =
      (n, if 1 < n then change 1 n ⟨provisional 1, marked⟩ else ⟨provisional 1, marked⟩)) :
    ACEndSlot.write 1 marked k ws = (portion 1 n).map (TokenBuffer.value 1) := by
  have count := congrArg Prod.fst h
  have cell := congrArg Prod.snd h
  dsimp only [observation] at count cell
  dsimp only [ACEndSlot.write]
  rw [count, cell]
  by_cases many : 1 < n
  · rw [ite_eq_left many]
    have kept := recorded (m := 1) (.inl rfl) marked ⟨0, n, false⟩ small
      (by simp [ACRecord.needed, Nat.ne_of_gt many])
    simpa [wanted] using kept
  · have one : n = 1 := by omega
    rw [ite_eq_right many, one]
    cases marked <;> rfl

theorem selected (marked : Bool) (run : Nat) (left : List Block) (b : Block) (right : List Block)
    (few : (left ++ b :: right).length ≤ 32) (ok : ShortNotes.short (left ++ b :: right))
    (fits : run ≤ 32735) (has : front (finish (beginAt run) left) b) :
    let s := finish (beginAt run) left
    let ws := records (beginAt run) (left ++ b :: right)
    ACEndSlot.write 1 marked s.index ws = (portion 1 s.pending).map (TokenBuffer.value 1) :=
  emit marked has.2 (ShortNotes.room few ok fits).2.1 (located run left b right _ few ok fits has)

def slots (scan : Scan) (s : State) (x : Square) :=
  let levels := InitialSlots.slots x.marked scan.first x.levels
  if front s (describe scan x) then ACJoined.Slot.initial x.markedEnd :: levels else levels

theorem advanceBy (scan : Scan) (s : State) (x : Square) :
    s.index + (slots scan s x).length = (advance s (describe scan x)).index := by
  by_cases has : front s (describe scan x) <;>
    simp only [slots, advance, has, ↓reduceIte, List.length_cons, InitialSlots.count] <;>
    simp only [describe] <;> omega

theorem portionAt (scan : Scan) (run : Nat) (left : List Block) (x : Square) (right : List Block)
    (few : (left ++ describe scan x :: right).length ≤ 32)
    (ok : ShortNotes.short (left ++ describe scan x :: right)) (fits : run ≤ 32735) :
    let s := finish (beginAt run) left
    let ws := records (beginAt run) (left ++ describe scan x :: right)
    (ACJoined.expand ws s.index (slots scan s x)).flatten = words scan s x := by
  let s := finish (beginAt run) left
  by_cases empty : x.levels.length = 0
  · have none : x.levels = [] := List.length_eq_zero_iff.mp empty
    simp [slots, front, describe, none, InitialSlots.slots, ACJoined.expand, words, tokens]
  · have pos : 0 < (describe scan x).signs := Nat.pos_of_ne_zero empty
    dsimp only [slots, words, tokens]
    rw [ite_eq_right empty]
    by_cases pending : 0 < s.pending
    · have marked : front s (describe scan x) := ⟨pos, pending⟩
      rw [ite_eq_left marked, ACJoined.expand, List.flatten_cons, ACJoined.write,
        selected _ _ _ _ _ few ok fits marked, InitialSlots.together, List.map_append]
      rfl
    · have absent : ¬ front s (describe scan x) := fun h => pending h.2
      rw [ite_eq_right absent, InitialSlots.together]
      have zero : (finish (beginAt run) left).pending = 0 := Nat.eq_zero_of_not_pos pending
      simp only [portion, zero, ↓reduceIte, List.nil_append, body]
/-- info: 'Kotsubu.Spec.Jpeg.ShortEnd.emit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms emit

/-- info: 'Kotsubu.Spec.Jpeg.ShortEnd.selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms selected

/-- info: 'Kotsubu.Spec.Jpeg.ShortEnd.advanceBy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms advanceBy

/-- info: 'Kotsubu.Spec.Jpeg.ShortEnd.portionAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms portionAt

end Kotsubu.Spec.Jpeg.ShortEnd
