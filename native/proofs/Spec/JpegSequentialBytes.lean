import Spec.JpegSequentialMask
import Spec.JpegSequentialDC
import Spec.JpegPhysicalWords

/-! # Reading a sequential square from its observed token words

A DC difference, one observation per occupied AC place and the
boundary at the end of the mask supply the complete physical interval.
The surrounding words and actual tables can then be kept unchanged. -/

namespace Kotsubu.Spec.Jpeg.SequentialBytes
open Dense SequentialBlock SequentialMask

structure Observed (side : Nat) (previous : Int) (q : Nat → Int) (raw : List Nat) : Prop where
  parts : ∃ a b t e r,
    SequentialDC.Says side a b (q 0 - previous) ∧ observed q t e side ∧
    adjacent q r 64 ∧ SequentialWords.Final t e side (r + 1) ∧
    raw = SequentialDC.words a b ++ t

variable {s : HeaderNames.Scan} {side : Nat} {previous : Int} {q : Nat → Int} {raw : List Nat}

theorem tokens (mode : s.mode = 3) (seen : Observed side previous q raw) :
    (SquareBytes.words s.mode side previous q).map (TokenBuffer.value s.mode) = raw := by
  obtain ⟨a, b, t, e, r, dc, ac, finalPos, last, same⟩ := seen.parts
  rw [mode, SquareBytes.words, SequentialBlock.tokens, List.map_append,
    SequentialDC.exactWords dc, ← SequentialMask.block ac finalPos last, same]

theorem fits (mode : s.mode = 3) (small : side < 2) (old : range previous) (ok : valid q) :
    Events.fits s.mode (SquareBytes.words s.mode side previous q) :=
  encoded mode small old ok.1 (allowed (component s side 1 1) ok 1 63 (by decide) (by decide))

theorem square {left right} (across down : Nat) (mode : s.mode = 3) (small : side < 2)
    (old : range previous) (ok : valid q) (seen : Observed side previous q raw)
    (header : SquareBytes.Tables s (left ++ SquareBytes.words s.mode side previous q ++ right))
    (before : Events.fits s.mode left) (after : Events.fits s.mode right)
    (w : Writer.Buffer) (clean : w.held.Clean ∧ w.held.size < 8)
    (tail : List UInt8) (back : List Bool) :
    let xs := SquareBytes.words s.mode side previous q
    let file := ACFinish.file s left right raw w tail back
    let start := (w.bits .jpeg).length + (s.stream left).length
    (∀ i x, raw[i]? = some x →
      PhysicalWords.atWord s (left ++ xs ++ right) (left.length + i) x) ∧
    SquareBytes.square (component s side across down) file start previous =
      .ok ⟨start + (s.stream xs).length, 0, Sparse.endAt 1 (collect q 1 63), array q⟩ := by
  have fit := Events.append (Events.append before (fits mode small old ok)) after
  obtain ⟨named, same⟩ := PhysicalWords.sent header fit (tokens mode seen) w tail back
  refine ⟨named, ?_⟩
  rw [same]
  rw [SquareBytes.read across down mode small old ok header before after w clean tail back]
/-- info: 'Kotsubu.Spec.Jpeg.SequentialBytes.tokens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tokens

/-- info: 'Kotsubu.Spec.Jpeg.SequentialBytes.fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fits

/-- info: 'Kotsubu.Spec.Jpeg.SequentialBytes.square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms square

end Kotsubu.Spec.Jpeg.SequentialBytes
