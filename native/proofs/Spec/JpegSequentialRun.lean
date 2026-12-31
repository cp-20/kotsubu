import Spec.JpegSequentialPredict

/-! # Sequential squares in one physical stream

Split the sequence at an arbitrary square, even between the four
brightness squares of an MCU. Decoding uses the number of actual
bits sent for the earlier squares, and the last mean seen for
this component. The table and the file are shared by every split. -/

namespace Kotsubu.Spec.Jpeg.SequentialRun
open SequentialPredict

variable {s : HeaderNames.Scan} {p : State} {b : Block} {xs ys : List Block}

attribute [local irreducible] ACFinish.file SquareBytes.file SquareBytes.square

theorem joined (m : Nat) (p : State) (xs : List Block) (b : Block) (ys : List Block) :
    inputs m p (xs ++ b :: ys) = inputs m p xs ++ b.words m (last p xs) ++
      inputs m (advance (last p xs) b) ys := by
  rw [SequentialPredict.split, inputs, List.append_assoc]

theorem named (mode : s.mode = 3) (old : within p) (seen : follows p xs)
    (header : SquareBytes.Tables s (inputs s.mode p xs)) :
    let r := xs.flatMap Block.raw
    r.length = (inputs s.mode p xs).length ∧
    ∀ i x, r[i]? = some x → PhysicalWords.atWord s (inputs s.mode p xs) i x := by
  have h := header
  have fit := fits mode old seen
  rw [← List.nil_append (inputs s.mode p xs), ← List.append_nil ([] ++ inputs s.mode p xs)] at h fit
  obtain ⟨size, all⟩ := PhysicalWords.all h fit (raw mode seen)
  exact ⟨size, fun i x here => (all i x here).1⟩

theorem sent (mode : s.mode = 3) (seen : follows p xs)
    (w : Writer.Buffer) (tail : List UInt8) (back : List Bool) :
    ACFinish.file s [] [] (xs.flatMap Block.raw) w tail back =
      SquareBytes.file s (inputs s.mode p xs) w tail back := by
  rw [ACFinish.same (raw mode seen) [] [] w tail back, List.nil_append, List.append_nil]

theorem square (across down : Nat) (mode : s.mode = 3) (old : within p)
    (seen : follows p (xs ++ b :: ys))
    (header : SquareBytes.Tables s (inputs s.mode p (xs ++ b :: ys)))
    (w : Writer.Buffer) (clean : w.held.Clean ∧ w.held.size < 8)
    (tail : List UInt8) (back : List Bool) :
    let file := ACFinish.file s [] [] ((xs ++ b :: ys).flatMap Block.raw) w tail back
    let start := (w.bits .jpeg).length + (s.stream (inputs s.mode p xs)).length
    let here := b.words s.mode (last p xs)
    SquareBytes.square (SequentialBlock.component s b.side across down)
      file start (last p xs b.channel) =
      .ok ⟨start + (s.stream here).length, 0, Sparse.endAt 1 (Dense.collect b.q 1 63), Dense.array b.q⟩ := by
  obtain ⟨earlier, now⟩ := both.mp seen
  have good := endState old earlier
  rw [sent mode seen]
  rw [SequentialPredict.split, inputs, ← List.append_assoc] at header ⊢
  dsimp only [Block.words] at header ⊢
  rw [SquareBytes.read across down mode (component b).1 (good b.channel) now.1 header
    (fits mode old earlier) (fits mode (step good now.1) now.2.2) w clean tail back]
/-- info: 'Kotsubu.Spec.Jpeg.SequentialRun.joined' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms joined

/-- info: 'Kotsubu.Spec.Jpeg.SequentialRun.named' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms named

/-- info: 'Kotsubu.Spec.Jpeg.SequentialRun.sent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sent

/-- info: 'Kotsubu.Spec.Jpeg.SequentialRun.square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms square

end Kotsubu.Spec.Jpeg.SequentialRun
