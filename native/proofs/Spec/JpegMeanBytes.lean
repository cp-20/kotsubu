import Spec.JpegMeanList
import Spec.JpegPhysicalInverse

/-! # A progressive DC scan in one token buffer

Count one word per square, recover all inputs with the same
directory and read any position of the finished scan. The value
at frequency zero replaces the old one. All other entries of
the supplied array stay as they were. -/

namespace Kotsubu.Spec.Jpeg.MeanBytes
open SequentialPredict MeanList

variable {s : HeaderNames.Scan} {p : State} {b : Block} {xs ys : List Block}

def packed (xs : List Block) := (xs.flatMap Block.raw).flatMap (TokenBuffer.put 0)

structure Sent (s : HeaderNames.Scan) (p : State) (xs : List Block) : Prop where
  mode : s.mode = 0
  old : within p
  seen : checked p xs
  header : SquareBytes.Tables s (stream p xs)

theorem directory (given : Sent s p xs) (tail : List UInt8) :
    PhysicalInverse.recover s (packed xs) tail = (stream p xs).map some ∧
      (stream p xs).length = xs.length ∧
      ∀ i x, (xs.flatMap Block.raw)[i]? = some x → PhysicalWords.atWord s (stream p xs) i x := by
  obtain ⟨mode, old, seen, header⟩ := given
  obtain ⟨same, count⟩ := emitted mode old seen
  have fit := clean mode old seen
  have hit := PhysicalInverse.all header fit tail
  have copy : TokenBuffer.buffer s.mode (stream p xs) = packed xs := by
    rw [packed, ← same, mode, ACFinish.bytes]
  rw [copy] at hit
  rw [← List.nil_append (stream p xs), ← List.append_nil ([] ++ stream p xs)] at header fit
  obtain ⟨num, entries⟩ := PhysicalWords.all header fit same
  exact ⟨hit, num.symm.trans count, fun i x h => (entries i x h).1⟩

def decode (s : HeaderNames.Scan) (side across down : Nat)
    (file : File) (bit : Nat) (previous : Int) (a : Array Int) :=
  let part := SequentialBlock.component s side across down
  Writer.unpack .jpeg file >>= fun raw =>
    (Means.scan [part]).square part raw previous ⟨bit, 0, 0, a⟩

attribute [local irreducible] decode ACFinish.file SquareBytes.file

theorem square (across down : Nat) (given : Sent s p (xs ++ b :: ys))
    (a : Array Int) (w : Writer.Buffer) (cleanBits : w.held.Clean ∧ w.held.size < 8)
    (tail : List UInt8) (back : List Bool) :
    let file := ACFinish.file s [] [] ((xs ++ b :: ys).flatMap Block.raw) w tail back
    let start := (w.bits .jpeg).length + (s.stream (stream p xs)).length
    let here := one (last p xs) b
    decode s b.side across down file start (last p xs b.channel) a =
      .ok ⟨start + (s.stream here).length, 0, 1, a.setIfInBounds 0 (b.q 0)⟩ := by
  obtain ⟨mode, old, seen, header⟩ := given
  obtain ⟨prior, now⟩ := MeanList.both.mp seen
  have valid := MeanList.final old prior
  have data := (emitted mode old seen).1
  rw [ACFinish.same data [] [] w tail back, List.nil_append, List.append_nil]
  rw [MeanList.append, stream, ← List.append_assoc] at header ⊢
  have got := Means.bytes across down a mode (component b).1 (valid b.channel) now.1.1 header
    (clean mode old prior) (clean mode (updated valid now.1) now.2) w cleanBits tail back
  unfold decode
  exact got
/-- info: 'Kotsubu.Spec.Jpeg.MeanBytes.directory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms directory

/-- info: 'Kotsubu.Spec.Jpeg.MeanBytes.square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms square

end Kotsubu.Spec.Jpeg.MeanBytes
