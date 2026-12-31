import Spec.JpegACRebuild
import Spec.JpegACFinish
import Spec.JpegRefineClose

/-! # The correction string in the bytes of a progressive JPEG

End selection must not change the levels to be corrected. Let the
reader finish the band, then subtract this block and locate the
first bit of the following one. Never request a raw suffix when
the token was copied as it was. -/

namespace Kotsubu.Spec.Jpeg.ACClose
open Writer Refine ACCorrections ACRebuild

def pending (s : ACNotes.State) (c : Cursor) :=
  if s.pending = 0 then c.ends else s.pending

theorem active {s : ACNotes.State} {v : ACRunUpdate.Cell} {bs : List Bool}
    (valid : ACNotes.ok s) (right : consistent v bs) (bound : s.pending ≤ 32767)
    (c : Cursor) : RefineEnd.ends c (choice s v.odd) = pending s c := by
  obtain ⟨packed, covered, run⟩ := decided valid right bound
  cases h : choice s v.odd with
  | covered => simp [RefineEnd.ends, pending, covered.mp h]
  | packed => simp [RefineEnd.ends, pending, (packed h).1]
  | run n =>
    have count := run n h
    rw [pending, ite_eq_right (by omega), RefineEnd.ends, count.1]

theorem validCount {scan : Scan} {c : Cursor} {path : Path} (ok : Valid scan c path) (n : Nat) :
    Valid scan { c with ends := n } path := by
  induction ok with
  | nil => exact .nil
  | empty room zero _ ih => exact .empty room zero ih
  | known room nz _ ih => exact .known room nz ih

theorem levels (scan : Scan) (c : Cursor) (path : Path) (n : Nat) :
    walk scan { c with ends := n } path = { walk scan c path with ends := n } := by
  induction path generalizing c with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | none => exact ih (step scan c none)
    | some b => exact ih (step scan c (some b))

def close (s : HeaderNames.Scan) (scan : Scan) (c : Cursor) (bytes : File) :=
  unpack .jpeg bytes >>= fun file => RefineClose.read scan (SequentialBlock.component s 0 1 1) file 64 c

def next (scan : Scan) (c : Cursor) (t : ACNotes.State) (path : Path) (endBit : Nat) : Cursor :=
  ⟨endBit, pending t c - 1, scan.last + 1, (walk scan c path).levels⟩

theorem read {s : HeaderNames.Scan} {scan : Scan} {c : Cursor} {t : ACNotes.State}
    {path : Path} {v : ACRunUpdate.Cell} {a z} {rawWords : List Nat}
    (mode : s.mode = 2) (prog : scan.progressive) (small : scan.last < 64)
    (valid : ACNotes.ok t) (right : consistent v (bits path)) (bound : t.pending ≤ 32767)
    (pos : validAt scan c t) (old : Valid scan c path) (endAt : c.k + path.length = scan.last + 1)
    (out : rawWords = (RefineEnd.words 2 (choice t v.odd) (bits path)).map (TokenBuffer.value 2))
    (header : SquareBytes.Tables s (a ++ RefineEnd.words s.mode (choice t v.odd) (bits path) ++ z))
    (before : Events.fits s.mode a) (after : Events.fits s.mode z)
    (w : Writer.Buffer) (clean : w.held.Clean ∧ w.held.size < 8) (tail : List UInt8) (back : List Bool)
    (start : c.bit = (w.bits .jpeg).length + (s.stream a).length) :
    let data := ACFinish.file s a z rawWords w tail back
    let count := (s.stream (RefineEnd.words s.mode (choice t v.odd) (bits path))).length
    close s scan c data = .ok (next scan c t path (c.bit + count)) := by
  have ok := allowed valid right bound pos
  have encoded : Events.fits s.mode (RefineEnd.words s.mode (choice t v.odd) (bits path)) := by
    rw [mode]
    exact RefineEnd.encoded ok
  obtain ⟨known, data, got, feed⟩ := SquareBytes.bits header
    (Events.append (Events.append before encoded) after) w clean tail back
  have correct : (RefineEnd.words s.mode (choice t v.odd) (bits path)).map (TokenBuffer.value s.mode) =
      rawWords := by rw [mode, ← out]
  have finish : RefineClose.valid scan c (choice t v.odd) path :=
    ⟨ok, validCount old _, (position _ _ _).1.trans endAt⟩
  rw [← start] at feed
  have done := RefineClose.finish prog small finish 64 (by omega) known feed
  dsimp only [close]
  rw [ACFinish.same (s := s) correct, got, read_bind, done, RefineClose.result, RefineClose.marked,
    levels, active valid right bound]
  rfl

/-- info: 'Kotsubu.Spec.Jpeg.ACClose.active' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms active

/-- info: 'Kotsubu.Spec.Jpeg.ACClose.validCount' does not depend on any axioms -/
#guard_msgs in #print axioms validCount

/-- info: 'Kotsubu.Spec.Jpeg.ACClose.levels' does not depend on any axioms -/
#guard_msgs in #print axioms levels

/-- info: 'Kotsubu.Spec.Jpeg.ACClose.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms read

end Kotsubu.Spec.Jpeg.ACClose
