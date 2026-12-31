import Spec.JpegInitialSlots

/-! # One JPEG initial list with its end records

A nonempty block starts with a slot for the unfinished preceding
run. A block without levels contributes to the run and has no
slots. The records and levels are read with different indices. -/

namespace Kotsubu.Spec.Jpeg.InitialList
open ACJoined ACNotes

structure Square where
  levels : Sparse.Levels
  markedEnd : Bool
  marked : Nat → Bool

def describe (scan : Scan) (x : Square) : Block :=
  ⟨x.levels.length, decide (scan.last < Sparse.endAt scan.first x.levels)⟩

def one (scan : Scan) (x : Square) : List Slot :=
  if x.levels.length = 0 then []
  else .initial x.markedEnd :: InitialSlots.slots x.marked scan.first x.levels

def body (scan : Scan) (x : Square) :=
  BandProgram.inputs 1 0 (Sparse.code scan.first x.levels)

def tokens (scan : Scan) (s : State) (x : Square) :=
  if x.levels.length = 0 then []
  else ACEndSlot.portion 1 s.pending ++ body scan x

def words (scan : Scan) (s : State) (x : Square) :=
  (tokens scan s x).map (TokenBuffer.value 1)

theorem length (scan : Scan) (x : Square) :
    (one scan x).length = issued (describe scan x) := by
  by_cases empty : x.levels.length = 0
  · simp [one, issued, describe, empty]
  · simp [one, issued, describe, empty, InitialSlots.count, Nat.add_comm]

theorem next (scan : Scan) (s : State) (x : Square) :
    s.index + (one scan x).length = (step s (describe scan x)).index := by
  rw [length, index]

theorem levelCount {scan : Scan} {x : Square} (ac : 0 < scan.first) (bound : scan.last < 64)
    (ok : Sparse.allows scan scan.first x.levels) : (describe scan x).signs ≤ 63 := by
  have n := (InitialSlots.size ok).1
  change x.levels.length ≤ 63
  omega

theorem cost {scan : Scan} (s : State) {x : Square} (ac : 0 < scan.first) (bound : scan.last < 64)
    (ok : Sparse.allows scan scan.first x.levels) : (words scan s x).length ≤ 128 := by
  have n : (body scan x).length ≤ 126 := by
    have n := (InitialSlots.size ok).2
    unfold body
    omega
  have head : (ACEndSlot.portion 1 s.pending).length ≤ 2 := by
    unfold ACEndSlot.portion
    split
    · simp
    · exact FirstRoom.fragments _ _ _ _ _
  rw [words, List.length_map, tokens]
  split
  · simp
  · rw [List.length_append]
    omega

attribute [local irreducible] TokenBuffer.value

theorem written (scan : Scan) (run : Nat) (left : List Block) (x : Square) (right : List Block)
    (few : (left ++ describe scan x :: right).length ≤ 32)
    (fit : ∀ b ∈ left ++ describe scan x :: right, b.signs ≤ 63) (start : run ≤ 32735) :
    let s := walk (beginAt run) left
    let notes := ACRecord.notes (beginAt run) (left ++ describe scan x :: right)
    (expand notes s.index (one scan x)).flatten = words scan s x := by
  dsimp only [words, tokens, one]
  by_cases empty : x.levels.length = 0
  · simp [empty, expand]
  · have pos : 0 < (describe scan x).signs := Nat.pos_of_ne_zero empty
    have select := ACEndSlot.select (m := 1) (.inl rfl) x.markedEnd run left
      (describe scan x) right pos few fit start
    simp [ACEndSlot.wanted] at select
    rw [ite_eq_right empty, ite_eq_right empty, expand, List.flatten_cons, ACJoined.write, select, InitialSlots.together, List.map_append]
    simp only [body]
/-- info: 'Kotsubu.Spec.Jpeg.InitialList.length' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms length

/-- info: 'Kotsubu.Spec.Jpeg.InitialList.next' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms next

/-- info: 'Kotsubu.Spec.Jpeg.InitialList.levelCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms levelCount

/-- info: 'Kotsubu.Spec.Jpeg.InitialList.cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cost

/-- info: 'Kotsubu.Spec.Jpeg.InitialList.written' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms written

end Kotsubu.Spec.Jpeg.InitialList
