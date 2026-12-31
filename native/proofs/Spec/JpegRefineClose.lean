import Spec.JpegRefineEnd
import Spec.JpegRefineProgram

/-! # All corrections left at the end of a refinement band

Stopping the Huffman decoder leaves the corrections for old
nonzero values still to read. The current square is subtracted
from the end count only after that correction sequence. -/

namespace Kotsubu.Spec.Jpeg.RefineClose
open Writer Coefficient Refine

def marked (c : Cursor) (e : RefineEnd.Kind) := { c with ends := RefineEnd.ends c e }

def valid (scan : Scan) (c : Cursor) (e : RefineEnd.Kind) (xs : Path) :=
  RefineEnd.allowed scan c e (bits xs) ∧ Valid scan (marked c e) xs ∧
    (walk scan (marked c e) xs).k = scan.last + 1

def read (scan : Scan) (p : Part) (file : File) (fuel : Nat) (c : Cursor) : Read Cursor := do
  let next ← scan.codes (scan.laterAc p.ac file) fuel c
  let done ← scan.correct file 64 64 next
  return { done with ends := done.ends - 1 }

def result (scan : Scan) (c : Cursor) (e : RefineEnd.Kind) (xs : Path) (b : Nat) : Cursor :=
  ⟨b, RefineEnd.ends c e - 1, scan.last + 1, (walk scan (marked c e) xs).levels⟩

theorem finish {s : HeaderNames.Scan} {scan : Scan} {c e xs file}
    (prog : scan.progressive = true) (small : scan.last < 64)
    (ok : valid scan c e xs) (fuel : Nat) (room : scan.last < c.k + fuel)
    (known : ready s (RefineEnd.words s.mode e (bits xs)))
    (feed : Feeds .jpeg file c.bit (s.stream (RefineEnd.words s.mode e (bits xs)))) :
    read scan (SequentialBlock.component s 0 1 1) file fuel c =
      .ok (result scan c e xs (c.bit + (s.stream (RefineEnd.words s.mode e (bits xs))).length)) := by
  obtain ⟨kind, path, endHere⟩ := ok
  obtain ⟨j, got, rest, stop⟩ := RefineEnd.read prog kind fuel room known feed
  have finalBits := WalkBits.rest path endHere small rest
  rw [stop] at finalBits
  have endCount := (position scan (marked c e) xs).2.2
  change (walk scan (marked c e) xs).ends = RefineEnd.ends c e at endCount
  unfold read
  rw [show (SequentialBlock.component s 0 1 1).ac = book s 2 from rfl, got, read_bind]
  unfold WalkBits.atBit at finalBits
  unfold marked at finalBits endHere endCount
  rw [finalBits, read_bind, read_pure]
  simp only [result, marked, endHere, endCount]

theorem covered {scan : Scan} {c xs file} (p : Part)
    (small : scan.last < 64) (live : 0 < Cursor.ends c)
    (ok : Valid scan c xs) (endHere : (walk scan c xs).k = scan.last + 1)
    (feed : Feeds .jpeg file c.bit (bits xs)) :
    read scan p file 64 c =
      .ok ⟨c.bit + (bits xs).length, c.ends - 1, scan.last + 1, (walk scan c xs).levels⟩ := by
  have out := WalkBits.rest ok endHere small feed
  have same := (position scan c xs).2.2
  have got := RefineEnd.done (scan := scan) (c := c) (scan.laterAc p.ac file) 64 (.inr live)
  have id : WalkBits.atBit c c.bit = c := rfl
  rw [id] at out
  rw [read, got, read_bind, out, read_bind, read_pure]
  simp only [WalkBits.atBit, same, endHere]

/-- info: 'Kotsubu.Spec.Jpeg.RefineClose.finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms finish

/-- info: 'Kotsubu.Spec.Jpeg.RefineClose.covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms covered

end Kotsubu.Spec.Jpeg.RefineClose
