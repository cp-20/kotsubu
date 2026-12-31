import Spec.JpegMeanBytes
import Spec.JpegSequentialFile

/-! # Reaching a DC token by the block coordinates of the reader

The color scan takes the brightness blocks of one MCU row by
row, then the two colors. A gray scan visits one block at a
time. A coordinate split uses the predictors and bit count of
exactly the preceding part of the same scan. -/

namespace Kotsubu.Spec.Jpeg.MeanScan
open WalkFollowed SequentialPredict SequentialOrder SequentialStrip MeanList MeanBytes

variable {s : HeaderNames.Scan} {p : SequentialPredict.State} {bs : List Block} {r : Source} {per w h : Nat}

def reads (s : HeaderNames.Scan) (p : SequentialPredict.State) (bs : List Block) (r : Source) (per w : Nat)
    (order : List Place) (out : Writer.Buffer) (tail : List UInt8) (back : List Bool) :=
  let file := ACFinish.file s [] [] (bs.flatMap Block.raw) out tail back
  ∀ left q right, order = left ++ q :: right → ∀ a : Array Int,
    let early := left.map (scanBlock r per w)
    let b := scanBlock r per w q
    let width := if q.part = 0 then per else 1
    let prev := last p early
    let bit := (out.bits .jpeg).length + (s.stream (stream p early)).length
    MeanBytes.decode s b.side width width file bit (prev q.part) a =
      .ok ⟨bit + (s.stream (one prev b)).length, 0, 1, a.setIfInBounds 0 (b.q 0)⟩

attribute [local irreducible] ACFinish.file MeanBytes.decode

theorem walk {order : List Place} (same : order.map (scanBlock r per w) = bs)
    (sent : MeanBytes.Sent s p bs) (out : Writer.Buffer) (ok : out.held.Clean ∧ out.held.size < 8)
    (tail : List UInt8) (back : List Bool) : reads s p bs r per w order out tail back := by
  intro left q right atSquare a
  rw [atSquare, List.map_append, List.map_cons] at same
  subst bs
  let width := if q.part = 0 then per else 1
  exact MeanBytes.square width width sent a out ok tail back

theorem color (size : per = 1 ∨ per = 2)
    (sent : MeanBytes.Sent s p ((places w h).flatMap (emit r per w)))
    (out : Writer.Buffer) (ok : out.held.Clean ∧ out.held.size < 8)
    (tail : List UInt8) (back : List Bool) :
    reads s p ((places w h).flatMap (emit r per w)) r per w
      (interleaved (parts s per) w h).flatten out tail back :=
  walk (frame s r size w h) sent out ok tail back

theorem gray (sent : MeanBytes.Sent s p (SequentialFile.plain r w h))
    (out : Writer.Buffer) (ok : out.held.Clean ∧ out.held.size < 8)
    (tail : List UInt8) (back : List Bool) :
    reads s p (SequentialFile.plain r w h) r 1 w (Jpeg.alone w h).flatten out tail back :=
  walk (SequentialStrip.gray r w h) sent out ok tail back
/-- info: 'Kotsubu.Spec.Jpeg.MeanScan.walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms walk

/-- info: 'Kotsubu.Spec.Jpeg.MeanScan.color' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms color

/-- info: 'Kotsubu.Spec.Jpeg.MeanScan.gray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gray

end Kotsubu.Spec.Jpeg.MeanScan
