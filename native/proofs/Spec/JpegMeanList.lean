import Spec.JpegMeanField
import Spec.JpegSequentialPredict

/-! # The DC-only words in MCU order

The component selects the predictor even though the two color
components share one table. Each block uses exactly one word.
A chunk boundary carries all three predictors to the next chunk. -/

namespace Kotsubu.Spec.Jpeg.MeanList
open SequentialBlock SequentialPredict

def one (p : State) (b : Block) := Means.words b.side (p b.channel) (b.q 0)

def stream (p : State) : List Block → List HeaderNames.Input
  | [] => []
  | b :: xs => one p b ++ stream (advance p b) xs

def recorded (p : State) (b : Block) :=
  range (b.q 0) ∧ ∃ a, b.raw = [a] ∧ MeanField.Says b.side a (b.q 0 - p b.channel)

def checked (p : State) : List Block → Prop
  | [] => True
  | b :: xs => recorded p b ∧ checked (advance p b) xs

variable {s : HeaderNames.Scan} {p : State} {b : Block} {xs ys : List Block}

theorem updated (old : within p) (seen : recorded p b) : within (advance p b) := by
  intro i
  unfold advance
  split
  · exact seen.1
  · exact old i

theorem final (old : within p) (seen : checked p xs) : within (last p xs) := by
  induction xs generalizing p with
  | nil => exact old
  | cons b xs ih => exact ih (updated old seen.1) seen.2

theorem append (p : State) (xs ys : List Block) :
    stream p (xs ++ ys) = stream p xs ++ stream (last p xs) ys := by
  induction xs generalizing p with
  | nil => rfl
  | cons b xs ih =>
    rw [List.cons_append, stream, stream, ih, List.append_assoc]
    rfl

theorem both : checked p (xs ++ ys) ↔ checked p xs ∧ checked (last p xs) ys := by
  induction xs generalizing p with
  | nil => exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | cons b xs ih =>
    rw [List.cons_append, checked, checked, ih, and_assoc]
    rfl

theorem clean (mode : s.mode = 0) (old : within p) (seen : checked p xs) :
    Events.fits s.mode (stream p xs) := by
  induction xs generalizing p with
  | nil => intro x h; cases h
  | cons b xs ih =>
    exact Events.append (Means.encoded mode (component b).1 (old b.channel) seen.1.1)
      (ih (updated old seen.1) seen.2)

theorem emitted (mode : s.mode = 0) (old : within p) (seen : checked p xs) :
    (stream p xs).map (TokenBuffer.value s.mode) = xs.flatMap Block.raw ∧
      (xs.flatMap Block.raw).length = xs.length := by
  induction xs generalizing p with
  | nil => exact ⟨rfl, rfl⟩
  | cons b xs ih =>
    obtain ⟨a, word, exactField⟩ := seen.1.2
    obtain ⟨sent, count⟩ := ih (updated old seen.1) seen.2
    rw [stream, List.map_append, sent, mode, one, MeanField.one (old b.channel) seen.1.1 exactField,
      List.flatMap_cons, word, List.length_append, count, List.length_singleton, List.length_cons]
    exact ⟨rfl, Nat.add_comm _ _⟩
/-- info: 'Kotsubu.Spec.Jpeg.MeanList.updated' does not depend on any axioms -/
#guard_msgs in #print axioms updated

/-- info: 'Kotsubu.Spec.Jpeg.MeanList.final' does not depend on any axioms -/
#guard_msgs in #print axioms final

/-- info: 'Kotsubu.Spec.Jpeg.MeanList.append' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms append

/-- info: 'Kotsubu.Spec.Jpeg.MeanList.both' depends on axioms: [propext] -/
#guard_msgs in #print axioms both

/-- info: 'Kotsubu.Spec.Jpeg.MeanList.clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms clean

/-- info: 'Kotsubu.Spec.Jpeg.MeanList.emitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms emitted

end Kotsubu.Spec.Jpeg.MeanList
