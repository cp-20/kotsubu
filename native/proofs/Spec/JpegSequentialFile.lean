import Spec.JpegSequentialRun
import Spec.JpegSequentialStrip
import Spec.JpegPhysicalInverse

/-! # A sequential file indexed by reader coordinates

The writer collects physical tokens from a strip. The reader
picks a square by splitting its own walk into three pieces.
Start at zero for all components. The whole list of bytes, the
tables and the previously emitted bits are shared across splits. -/

namespace Kotsubu.Spec.Jpeg.SequentialFile
open SequentialPredict SequentialOrder SequentialStrip

def reset : State := fun _ => 0

structure Sent (s : HeaderNames.Scan) (bs : List Block) : Prop where
  mode : s.mode = 3
  blocks : follows reset bs
  tables : SquareBytes.Tables s (inputs s.mode reset bs)

def packed (bs : List Block) := (bs.flatMap Block.raw).flatMap (TokenBuffer.put 3)

variable {s : HeaderNames.Scan} {bs : List Block} {r : Source} {per w h : Nat}

theorem restored (sent : Sent s bs) (tail : List UInt8) :
    PhysicalInverse.recover s (packed bs) tail = (inputs s.mode reset bs).map some := by
  have agree := raw sent.mode sent.blocks
  unfold packed
  rw [← sent.mode, ← agree, ACFinish.bytes]
  exact PhysicalInverse.all sent.tables (fits sent.mode zero sent.blocks) tail

def reads (s : HeaderNames.Scan) (bs : List Block) (r : Source) (per w : Nat)
    (order : List Place) (out : Writer.Buffer) (tail : List UInt8) (back : List Bool) :=
  let file := ACFinish.file s [] [] (bs.flatMap Block.raw) out tail back
  ∀ left q right, order = left ++ q :: right →
    let early := left.map (scanBlock r per w)
    let b := scanBlock r per w q
    let width := if q.part = 0 then per else 1
    let prev := last reset early
    let off := (out.bits .jpeg).length + (s.stream (inputs s.mode reset early)).length
    SquareBytes.square (SequentialBlock.component s b.side width width) file off (prev q.part) =
      .ok ⟨off + (s.stream (b.words s.mode prev)).length, 0,
        Sparse.endAt 1 (Dense.collect b.q 1 63), Dense.array b.q⟩

attribute [local irreducible] ACFinish.file SquareBytes.square

theorem walk {order : List Place} (same : order.map (scanBlock r per w) = bs)
    (sent : Sent s bs) (out : Writer.Buffer) (clean : out.held.Clean ∧ out.held.size < 8)
    (tail : List UInt8) (back : List Bool) : reads s bs r per w order out tail back := by
  intro left q right atSquare
  rw [atSquare, List.map_append, List.map_cons] at same
  subst bs
  let a := if q.part = 0 then per else 1
  exact SequentialRun.square a a sent.mode zero sent.blocks sent.tables out clean tail back

theorem color (size : per = 1 ∨ per = 2)
    (sent : Sent s ((places w h).flatMap (emit r per w)))
    (out : Writer.Buffer) (clean : out.held.Clean ∧ out.held.size < 8)
    (tail : List UInt8) (back : List Bool) :
    reads s ((places w h).flatMap (emit r per w)) r per w
      (interleaved (parts s per) w h).flatten out tail back :=
  walk (frame s r size w h) sent out clean tail back

def plain (r : Source) (w h : Nat) : List Block :=
  (places w h).map fun p => ⟨0, r.levels p.2 p.1, r.raw p.2 p.1⟩

theorem gray (sent : Sent s (plain r w h))
    (out : Writer.Buffer) (clean : out.held.Clean ∧ out.held.size < 8)
    (tail : List UInt8) (back : List Bool) :
    reads s (plain r w h) r 1 w (Jpeg.alone w h).flatten out tail back :=
  walk (SequentialStrip.gray r w h) sent out clean tail back
/-- info: 'Kotsubu.Spec.Jpeg.SequentialFile.restored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms restored

/-- info: 'Kotsubu.Spec.Jpeg.SequentialFile.walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms walk

/-- info: 'Kotsubu.Spec.Jpeg.SequentialFile.color' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms color

/-- info: 'Kotsubu.Spec.Jpeg.SequentialFile.gray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gray

end Kotsubu.Spec.Jpeg.SequentialFile
