import Spec.JpegRefinementRemainder

/-! # From the stored final levels to the bytes of the run

The last mask entry determines whether the writer emits a run. Given its saved mask bits, the
number of pending blocks and the correction string identify
all physical words and the exact position of the next bit. -/

namespace Kotsubu.Spec.Jpeg.RefinementDrain
open RefinementMatch (Source)
open RefinementFlush RefinementPlaced

structure Output where
  cells : Nat → ACChange.Cell
  count : Nat
  string : Nat → Nat
  words : Nat → Nat

def flushes (o : Output) := 0 < o.count ∧ ACWindow.flags o.cells (o.count - 1) = false

def observed (scan : Scan) (src : List Source) (before : Nat) (o : Output) :=
  stored scan src o.cells o.count ∧ before ≤ 32735 ∧ flushes o ∧
    ACTailWords.saved o.cells o.string o.words o.count

def sent (scan : Scan) (src : List Source) (before : Nat) (o : Output) :=
  ACTailWords.send (ACWindow.flags o.cells) o.count (run scan src before) o.words

def identifies (scan : Scan) (src : List Source) (before : Nat) (pending : List ACMany.Block) :=
  run scan src before = pending.length ∧ bits scan src = ACMany.corrections pending

variable {s : HeaderNames.Scan} {scan : Scan} {src : List Source} {before : Nat} {o : Output}
  {pending : List ACMany.Block} {left right : List HeaderNames.Input}

theorem nonempty (ac : ACBytes.later scan) (seen : observed scan src before o) :
    bits scan src ≠ [] := (decision ac seen.1).mp seen.2.2.1

theorem size (ac : ACBytes.later scan) (seen : observed scan src before o)
    (matchRun : identifies scan src before pending) :
    0 < pending.length ∧ pending.length ≤ 32767 := by
  rw [← matchRun.1]
  exact limit ac seen.1 seen.2.1 (nonempty ac seen)

attribute [local irreducible] ACTailWords.send ACMany.corrections ACManyEnd.words

theorem emitted (mode : s.mode = 2) (ac : ACBytes.later scan)
    (seen : observed scan src before o) (matchRun : identifies scan src before pending) :
    sent scan src before o =
      ((ACManyEnd.words s.mode pending).map (TokenBuffer.value s.mode), 0) := by
  obtain ⟨positive, small⟩ := size ac seen matchRun
  rw [sent, matchRun.1]
  exact ACManyBytes.written (bound ac seen.1) seen.2.2.2
    (by rw [same ac seen.1]; exact nonempty ac seen) ((same ac seen.1).trans matchRun.2)
    positive small mode

attribute [local irreducible] ACManyBytes.received ACFinish.file sent

theorem read (mode : s.mode = 2) (ac : ACBytes.later scan)
    (seen : observed scan src before o) (matchRun : identifies scan src before pending)
    (start : ∀ b bs, pending = b :: bs → b.first ≤ scan.last)
    (ok : ∀ b ∈ pending, ACMany.valid scan b)
    (header : SquareBytes.Tables s (left ++ ACManyEnd.words s.mode pending ++ right))
    (early : Events.fits s.mode left) (late : Events.fits s.mode right)
    (w : Writer.Buffer) (clean : w.held.Clean ∧ w.held.size < 8)
    (tail : List UInt8) (back : List Bool) :
    let raw := (sent scan src before o).1
    let words := ACManyEnd.words s.mode pending
    let data := ACFinish.file s left right raw w tail back
    let i := (w.bits .jpeg).length + (s.stream left).length
    (sent scan src before o).2 = 0 ∧
    (∀ j y, raw[j]? = some y → PhysicalWords.atWord s (left ++ words ++ right) (left.length + j) y) ∧
    ACManyBytes.received s scan data pending i =
      .ok (pending.map (ACMany.updated scan), i + (s.stream words).length, 0) := by
  obtain ⟨positive, small⟩ := size ac seen matchRun
  have fits : Events.fits s.mode (ACManyEnd.words s.mode pending) := by
    rw [mode]
    exact ACManyEnd.fits positive small
  have raw := emitted mode ac seen matchRun
  have names := PhysicalWords.all header (Events.append (Events.append early fits) late)
    (congrArg Prod.fst raw).symm
  refine ⟨congrArg Prod.snd raw, fun j y h => (names.2 j y h).2, ?_⟩
  obtain ⟨order, first, high, prog⟩ := ac
  have current : ACBytes.later scan := ⟨order, first, high, prog⟩
  have ready := same current seen.1
  have some : ACTailWords.corrections o.cells o.count ≠ [] := by
    rw [ready]
    exact nonempty current seen
  unfold sent
  rw [matchRun.1]
  cases pending with
  | nil => contradiction
  | cons b bs =>
    exact ACManyBytes.restored (bound current seen.1) seen.2.2.2 some (ready.trans matchRun.2)
      small mode first (by omega) order.2.1 prog (start b bs rfl) ok header early late w clean tail back
/-- info: 'Kotsubu.Spec.Jpeg.RefinementDrain.nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nonempty

/-- info: 'Kotsubu.Spec.Jpeg.RefinementDrain.size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms size

/-- info: 'Kotsubu.Spec.Jpeg.RefinementDrain.emitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms emitted

/-- info: 'Kotsubu.Spec.Jpeg.RefinementDrain.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms read

end Kotsubu.Spec.Jpeg.RefinementDrain
