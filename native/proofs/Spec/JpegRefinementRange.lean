import Spec.JpegRefinementCases
import Spec.JpegACManyBytes
import Spec.JpegPhysicalWords
import Spec.JpegACBytes

/-! # Reading the end interval between signed JPEG blocks

All corrections can cross word or block boundaries. The decoder
starts at the first position of the outstanding interval. It
consumes each of its squares in order, and no run remains when
the next signed square starts. -/

namespace Kotsubu.Spec.Jpeg.RefinementRange
open RefinementNotice RefinementCases ACMany

variable {s : HeaderNames.Scan} {scan : Scan}
  {d : Batch} {v : ACRunUpdate.Cell} {b : RefinementInterval.Bits}
  {x : ACMany.Block} {xs : List ACMany.Block} {left right : List HeaderNames.Input}

def sent (d : Batch) (v : ACRunUpdate.Cell) (b : RefinementInterval.Bits) (xs : List ACMany.Block) :=
  RefinementNotice.valid d ∧ ¬ direct d v ∧ xs.length = span d ∧
    checked d v b (corrections xs)

theorem placed (mode : s.mode = 2) (seen : sent d v b (x :: xs)) :
    (ACManyEnd.words s.mode (x :: xs)).map (TokenBuffer.value s.mode) = output d v b := by
  rw [mode, RefinementCases.run (xs := x :: xs) seen.1 seen.2.1 (Nat.succ_pos _) seen.2.2.1 seen.2.2.2]

theorem fit (mode : s.mode = 2) (seen : sent d v b (x :: xs)) :
    (x :: xs).length ≤ 32767 ∧ Events.fits s.mode (ACManyEnd.words s.mode (x :: xs)) := by
  have bound := size seen.1
  rw [← seen.2.2.1] at bound
  rw [mode]
  exact ⟨by omega, ACManyEnd.fits (Nat.succ_pos _) (by omega)⟩

attribute [local irreducible] ACFinish.file ACMany.read ACManyEnd.words ACMany.corrections output

theorem read (mode : s.mode = 2) (ac : ACBytes.later scan) (seen : sent d v b (x :: xs))
    (start : x.first ≤ scan.last) (ok : ∀ e ∈ x :: xs, ACMany.valid scan e)
    (header : SquareBytes.Tables s (left ++ ACManyEnd.words s.mode (x :: xs) ++ right))
    (before : Events.fits s.mode left) (after : Events.fits s.mode right)
    (w : Writer.Buffer) (clean : w.held.Clean ∧ w.held.size < 8)
    (tail : List UInt8) (back : List Bool) :
    let raw := output d v b
    let data := ACFinish.file s left right raw w tail back
    let i := (w.bits .jpeg).length + (s.stream left).length
    let words := ACManyEnd.words s.mode (x :: xs)
    (∀ j y, raw[j]? = some y → PhysicalWords.atWord s (left ++ words ++ right) (left.length + j) y) ∧
    ACManyBytes.received s scan data (x :: xs) i =
      .ok ((x :: xs).map (updated scan), i + (s.stream words).length, 0) := by
  obtain ⟨order, first, high, prog⟩ := ac
  obtain ⟨bound, fits⟩ := fit mode seen
  have all := Events.append (Events.append before fits) after
  have raw := placed mode seen
  refine ⟨fun j y h => ((PhysicalWords.all header all raw).2 j y h).2, ?_⟩
  obtain ⟨known, _, got, feed⟩ := SquareBytes.bits header all w clean tail back
  have done := ACManyEnd.squares first (by omega) order.2.1 prog start ok bound known feed
  dsimp only [ACManyBytes.received]
  rw [ACFinish.same raw left right w tail back, got, Writer.read_bind]
  exact done
/-- info: 'Kotsubu.Spec.Jpeg.RefinementRange.placed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms placed

/-- info: 'Kotsubu.Spec.Jpeg.RefinementRange.fit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fit

/-- info: 'Kotsubu.Spec.Jpeg.RefinementRange.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms read

end Kotsubu.Spec.Jpeg.RefinementRange
