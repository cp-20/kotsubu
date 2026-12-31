import Spec.JpegRefine

/-! # Entering a correction path after a codeword

Neither the sign nor the length of the code changes which old
coefficients need a bit. Enter the path at the actual bit found
by decoding. The 64 steps in the format cover the entire path. -/

namespace Kotsubu.Spec.Jpeg.WalkBits
open Writer Refine

def atBit (c : Cursor) (i : Nat) := { c with bit := i }

theorem shift (scan : Scan) (c : Cursor) (xs : Path) (i : Nat) :
    walk scan (atBit c i) xs = atBit (walk scan c xs) (i + (bits xs).length) := by
  induction xs generalizing c i with
  | nil => simp [walk, bits]
  | cons x xs ih =>
    cases x with
    | none =>
      change walk scan (atBit (step scan c none) i) xs = _
      rw [ih]
      simp [walk, bits]
    | some b =>
      change walk scan (atBit (step scan c (some b)) (i + 1)) xs = _
      rw [ih]
      simp [walk, bits, Nat.add_comm, Nat.add_left_comm]

theorem same {scan : Scan} {c : Cursor} {xs : Path} (ok : Valid scan c xs) (i : Nat) :
    Valid scan (atBit c i) xs := by
  induction ok generalizing i with
  | nil => exact .nil
  | empty room zero _ ih => exact .empty room zero (ih i)
  | known room nz _ ih => exact .known room nz (ih (i + 1))

theorem room {scan : Scan} {c : Cursor} {xs : Path} (ok : Valid scan c xs)
    (first : c.k ≤ scan.last + 1) : c.k + xs.length ≤ scan.last + 1 := by
  induction ok with
  | nil => simpa using first
  | empty inside _ _ ih =>
    simp only [step] at ih
    simp only [List.length_cons]
    omega
  | known inside _ _ ih =>
    simp only [step, Cursor.put] at ih
    simp only [List.length_cons]
    omega

theorem read {scan : Scan} {c : Cursor} {xs : Path} {file i z}
    (ok : Valid scan c xs) (endHere : stop scan (walk scan c xs) z)
    (first : c.k ≤ scan.last + 1) (small : scan.last < 64)
    (feed : Feeds .jpeg file i (bits xs)) :
    scan.correct file 64 (zeros xs + z) (atBit c i) =
      .ok (atBit (walk scan c xs) (i + (bits xs).length)) := by
  have length := room ok first
  have done : stop scan (walk scan (atBit c i) xs) z := by
    rw [shift]
    exact endHere
  have got := Refine.read (same ok i) done feed 64 (by omega)
  rw [shift] at got
  simp only [got]

theorem next {scan : Scan} {c : Cursor} {xs : Path} {file i}
    (ok : Valid scan c xs) (empty : (walk scan c xs).levels[(walk scan c xs).k]! = 0)
    (inside : (walk scan c xs).k ≤ scan.last) (small : scan.last < 64)
    (feed : Feeds .jpeg file i (bits xs)) :
    scan.correct file 64 (zeros xs) (atBit c i) =
      .ok (atBit (walk scan c xs) (i + (bits xs).length)) := by
  have pos := (position scan c xs).1
  have done := read (z := 0) ok (.inr ⟨rfl, empty⟩) (by omega) small feed
  simp only [Nat.add_zero] at done
  simp only [done]

theorem rest {scan : Scan} {c : Cursor} {xs : Path} {file i}
    (ok : Valid scan c xs) (last : (walk scan c xs).k = scan.last + 1)
    (small : scan.last < 64) (feed : Feeds .jpeg file i (bits xs)) :
    scan.correct file 64 64 (atBit c i) =
      .ok (atBit (walk scan c xs) (i + (bits xs).length)) := by
  have pos := (position scan c xs).1
  have eq := count xs
  have done := read (z := 64 - zeros xs) ok (.inl (by omega)) (by omega) small feed
  rw [show zeros xs + (64 - zeros xs) = 64 by omega] at done
  simp only [done]

/-- info: 'Kotsubu.Spec.Jpeg.WalkBits.shift' depends on axioms: [propext] -/
#guard_msgs in #print axioms shift

/-- info: 'Kotsubu.Spec.Jpeg.WalkBits.same' does not depend on any axioms -/
#guard_msgs in #print axioms same

/-- info: 'Kotsubu.Spec.Jpeg.WalkBits.room' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms room

/-- info: 'Kotsubu.Spec.Jpeg.WalkBits.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms read

/-- info: 'Kotsubu.Spec.Jpeg.WalkBits.next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms next

/-- info: 'Kotsubu.Spec.Jpeg.WalkBits.rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rest

end Kotsubu.Spec.Jpeg.WalkBits
