import Spec.JpegFirstBand
import Spec.JpegInitialRead
import Spec.JpegPhysicalWords

/-! # A JPEG initial AC square in the actual token buffer

An occupied final position needs no end token. Otherwise the
observed end supplies the run length and its optional low word.
Read the square from the bytes between its neighbors. -/

namespace Kotsubu.Spec.Jpeg.InitialBytes
open Writer Sparse InitialWords FirstBand

theorem positions (low k : Nat) (xs : Levels) :
    endAt k (levels low xs) = endAt k xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons item xs ih =>
    obtain ⟨i, v⟩ := item
    exact ih (i + 1)

def ends (scan : Scan) (xs : Levels) (blocks : Nat) (suffix : List Nat) :=
  if endAt scan.first xs ≤ scan.last then
    ∃ a b, ACFinal.says a b blocks ∧ suffix = ACFinal.stored a b
  else blocks = 1 ∧ suffix = []

variable {scan : Scan} {xs : Levels} {blocks : Nat} {suffix : List Nat}
  {ws : List (List Nat)}

theorem run (done : ends scan xs blocks suffix) : 0 < blocks ∧ blocks ≤ 32767 := by
  unfold ends at done
  split at done
  · obtain ⟨a, b, record, _⟩ := done
    exact ⟨(ACFinal.bounds record).1, (ACFinal.bounds record).2.1⟩
  · rw [done.1]; decide

theorem stored (seen : Sequence scan.low scan.first xs ws) (done : ends scan xs blocks suffix) :
    (words 1 blocks scan (levels scan.low xs)).map (TokenBuffer.value 1) = ws.flatten ++ suffix := by
  rw [words, Trailing.tokens, Trailing.program, positions, interval seen]
  unfold ends at done
  by_cases more : endAt scan.first xs ≤ scan.last
  · rw [ite_eq_left more] at done ⊢
    obtain ⟨a, b, record, same⟩ := done
    unfold BandProgram.inputs
    rw [List.flatMap_append, List.map_append, same, ← ACFinal.both record]
    simp [Trailing.marker, BandStep.stream]
  · rw [ite_eq_right more] at done ⊢
    rw [done.2, List.append_nil, List.append_nil]

theorem square {s : HeaderNames.Scan} {left right}
    (image : Array Int) (previous : Int) (mode : s.mode = 1) (initial : Initial scan)
    (depth : 8 ≤ scan.bits) (ok : InitialRead.eligible scan scan.first xs)
    (seen : Sequence scan.low scan.first xs ws) (done : ends scan xs blocks suffix)
    (header : SquareBytes.Tables s (left ++ words s.mode blocks scan (levels scan.low xs) ++ right))
    (before : Events.fits s.mode left) (after : Events.fits s.mode right)
    (w : Writer.Buffer) (clean : w.held.Clean ∧ w.held.size < 8)
    (tail : List UInt8) (back : List Bool) :
    let part := words s.mode blocks scan (levels scan.low xs)
    let raw := ws.flatten ++ suffix
    let file := ACFinish.file s left right raw w tail back
    let start := (w.bits .jpeg).length + (s.stream left).length
    (∀ i x, raw[i]? = some x →
      PhysicalWords.atWord s (left ++ part ++ right) (left.length + i) x) ∧
    (unpack .jpeg file >>= fun data =>
      scan.square (SequentialBlock.component s 0 1 1) data previous ⟨start, 0, scan.first, image⟩) =
      .ok ⟨start + (s.stream part).length, remaining scan xs blocks, endAt scan.first xs,
        InitialRead.restore scan.low image xs⟩ := by
  obtain ⟨pos, bound⟩ := run done
  have band := InitialRead.allowed depth ok
  have fit := Events.append (Events.append before (encoded mode initial band pos bound)) after
  have physical : (words s.mode blocks scan (levels scan.low xs)).map (TokenBuffer.value s.mode) =
      ws.flatten ++ suffix := by rw [mode]; exact stored seen done
  obtain ⟨named, same⟩ := PhysicalWords.sent header fit physical w tail back
  refine ⟨named, ?_⟩
  rw [same, FirstBand.bytes image previous mode initial band pos bound header before after w clean tail back,
    InitialRead.positions, remaining, remaining, positions]
/-- info: 'Kotsubu.Spec.Jpeg.InitialBytes.positions' does not depend on any axioms -/
#guard_msgs in #print axioms positions

/-- info: 'Kotsubu.Spec.Jpeg.InitialBytes.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms run

/-- info: 'Kotsubu.Spec.Jpeg.InitialBytes.stored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stored

/-- info: 'Kotsubu.Spec.Jpeg.InitialBytes.square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms square

end Kotsubu.Spec.Jpeg.InitialBytes
