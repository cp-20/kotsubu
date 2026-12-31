import Spec.JpegMeanBytes

/-! # The exact input named by a single progressive DC word

Read the observed mean at its own block index. Its code table is
the one for its component side, its symbol is the magnitude size
of the difference, and its low bits hold the signed amplitude.
The two color components share a table but keep separate histories. -/

namespace Kotsubu.Spec.Jpeg.MeanPoint
open SequentialBlock SequentialPredict MeanList

def differenceAt (p : State) (xs : List Block) (i : Nat) (b : Block) :=
  b.q 0 - last p (xs.take i) b.channel

def input (side : Nat) (d : Int) : HeaderNames.Input :=
  let n := Signed.width d
  ⟨16 * side + n, ⟨side, n, n⟩, Signed.masked d⟩

variable {s : HeaderNames.Scan} {p : State} {b : Block} {xs : List Block} {i : Nat}

theorem single (old : within p) (seen : recorded p b) :
    one p b = [input b.side (b.q 0 - p b.channel)] := by
  have room : (Events.amplitude (b.q 0 - p b.channel)).size ≤ 11 :=
    (Signed.category _ 11).mpr (difference (old b.channel) seen.1)
  simp only [one, Means.words, Events.dc, ite_true, Fragments.put, Fragments.head,
    Fragments.whole room, ite_eq_right (Nat.not_lt_of_ge room)]
  rfl

theorem named (old : within p) (seen : checked p xs) (here : xs[i]? = some b) :
    (stream p xs)[i]? = some (input b.side (differenceAt p xs i b)) ∧
      (differenceAt p xs i b).natAbs < 2048 ∧
      b.raw = [Means.word b.side (differenceAt p xs i b)] := by
  induction xs generalizing p i with
  | nil => simp at here
  | cons a xs ih =>
    rw [stream, single old seen.1, List.cons_append, List.nil_append]
    cases i with
    | zero =>
      obtain rfl : a = b := Option.some.inj here
      obtain ⟨t, raw, got⟩ := seen.1.2
      exact ⟨rfl, difference (old _) seen.1.1, raw.trans (congrArg (fun x => [x]) (MeanField.word got).symm)⟩
    | succ i => exact ih (updated old seen.1) seen.2 here

theorem slot (sent : MeanBytes.Sent s p xs) (tail : List UInt8) (here : xs[i]? = some b) :
    let ts := stream p xs
    let d := differenceAt p xs i b
    let t := input b.side d
    let word := PhysicalSlot.wordAt s.mode ts tail i
    b.raw = [word] ∧ word = Means.word b.side d ∧
      ∃ j, PhysicalIndex.targets s ts tail i j ∧ PhysicalIndex.unpack s ts tail i j = t ∧
        Entries.issued s (s.item t) ∧ (∀ k, PhysicalIndex.targets s ts tail i k → k = j) := by
  have fit := clean sent.mode sent.old sent.seen
  obtain ⟨point, _, raw⟩ := named sent.old sent.seen here
  obtain ⟨j, target, same, only⟩ := PhysicalIndex.unique sent.header fit tail point
  have got := (PhysicalIndex.exactInput sent.header fit point target).2.1
  have word := (PhysicalSlot.read sent.header fit tail point).1
  have correct : TokenBuffer.value s.mode (input b.side (differenceAt p xs i b)) =
      Means.word b.side (differenceAt p xs i b) := by
    rw [sent.mode]
    simp [TokenBuffer.value, input, Means.word, Passes.shift, Nat.shiftLeft_eq]
    <;> omega
  have value := word.trans correct
  exact ⟨raw.trans (congrArg (fun x => [x]) value.symm), value, j, target, same, got, only⟩
/-- info: 'Kotsubu.Spec.Jpeg.MeanPoint.single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms single

/-- info: 'Kotsubu.Spec.Jpeg.MeanPoint.named' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms named

/-- info: 'Kotsubu.Spec.Jpeg.MeanPoint.slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms slot

end Kotsubu.Spec.Jpeg.MeanPoint
