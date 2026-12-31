import Spec.JpegRefinementLead
import Spec.JpegACManyBytes
import Spec.JpegACBytes
import Spec.JpegPhysicalWords

/-! # The first pending JPEG refinement run in the actual bytes

A short unmarked end supplies its correction bits directly. All
other nonempty runs get a separate symbol. In either case the
reader consumes the outstanding squares and leaves no run for
the first square with a new sign. -/

namespace Kotsubu.Spec.Jpeg.RefinementLeadRead
open Writer Coefficient ACMany RefinementLead

variable {s : HeaderNames.Scan} {scan : Scan} {d : Start} {v : ACRunUpdate.Cell}
  {b : RefinementInterval.Bits} {x : Block} {xs : List Block}
  {left right : List HeaderNames.Input} {i : Nat} {file : File}

def inputs (m : Nat) (d : Start) (v : ACRunUpdate.Cell) (bs : List Block) :=
  RefineEnd.words m (selectedEnd (span d) v.odd) (corrections bs)

def observed (d : Start) (v : ACRunUpdate.Cell) (b : RefinementInterval.Bits) (bs : List Block) :=
  RefinementLead.valid d ∧ bs.length = span d ∧ checked d v b (corrections bs)

theorem silent (seen : observed d v b []) : output d v b = [] := by
  obtain ⟨ok, same, done⟩ := seen
  rw [words ok done, selectedEnd, ← same]
  rfl

theorem kind (seen : observed d v b (x :: xs)) (start : x.first ≤ scan.last) (i : Nat) :
    let c := beginAt x i 0
    let e := selectedEnd (span d) v.odd
    RefineEnd.allowed scan c e (corrections (x :: xs)) ∧ RefineEnd.ends c e = (x :: xs).length := by
  obtain ⟨ok, same, done⟩ := seen
  have pos : 0 < (x :: xs).length := Nat.succ_pos _
  have bound := RefinementLead.room ok
  dsimp only
  rw [selectedEnd, ite_eq_right (by omega)]
  split
  · rename_i one
    exact ⟨⟨start, rfl, (done.1 one.2).1⟩, one.1.symm.trans same.symm⟩
  · exact ⟨⟨start, rfl, by omega, by omega⟩, same.symm⟩

attribute [local irreducible] RefineEnd.words ACMany.read ACMany.corrections ACFinish.file output

theorem squares (ac : ACBytes.later scan) (seen : observed d v b (x :: xs))
    (start : x.first ≤ scan.last) (ok : ∀ a ∈ x :: xs, ACMany.valid scan a)
    (known : Coefficient.ready s (inputs s.mode d v (x :: xs)))
    (feed : Feeds .jpeg file i (s.stream (inputs s.mode d v (x :: xs)))) :
    ACMany.read scan (SequentialBlock.component s 0 1 1) file (x :: xs) i 0 =
      .ok ((x :: xs).map (updated scan), i + (s.stream (inputs s.mode d v (x :: xs))).length, 0) := by
  obtain ⟨order, first, high, prog⟩ := ac
  have small := order.2.1
  have later : scan.high ≠ 0 := by omega
  have pos : 0 < (x :: xs).length := Nat.succ_pos _
  obtain ⟨allowed, count⟩ := kind seen start i
  obtain ⟨j, got, rest, endAt⟩ := RefineEnd.read prog allowed 64 (by omega) known feed
  rw [count] at got
  change scan.codes (scan.laterAc (book s 2) file) 64 (beginAt x i 0) =
    .ok (beginAt x j (x :: xs).length) at got
  rw [ACManyEnd.advance first later pos got, many first later small _ ok (Nat.le_refl _) rest,
    Nat.sub_self, endAt]
  rfl

theorem read (mode : s.mode = 2) (ac : ACBytes.later scan) (seen : observed d v b (x :: xs))
    (start : x.first ≤ scan.last) (ok : ∀ a ∈ x :: xs, ACMany.valid scan a)
    (header : SquareBytes.Tables s (left ++ inputs s.mode d v (x :: xs) ++ right))
    (before : Events.fits s.mode left) (after : Events.fits s.mode right)
    (w : Writer.Buffer) (clean : w.held.Clean ∧ w.held.size < 8)
    (tail : List UInt8) (back : List Bool) :
    let raw := output d v b
    let ws := inputs s.mode d v (x :: xs)
    let data := ACFinish.file s left right raw w tail back
    let bit := (w.bits .jpeg).length + (s.stream left).length
    (∀ j z, raw[j]? = some z → PhysicalWords.atWord s (left ++ ws ++ right) (left.length + j) z) ∧
    ACManyBytes.received s scan data (x :: xs) bit =
      .ok ((x :: xs).map (updated scan), bit + (s.stream ws).length, 0) := by
  have fits : Events.fits s.mode (inputs s.mode d v (x :: xs)) := by
    rw [mode]
    exact RefineEnd.encoded (kind seen start 0).1
  have raw : (inputs s.mode d v (x :: xs)).map (TokenBuffer.value s.mode) = output d v b := by
    rw [mode]
    exact (words seen.1 seen.2.2).symm
  have all := Events.append (Events.append before fits) after
  refine ⟨fun j z h => ((PhysicalWords.all header all raw).2 j z h).2, ?_⟩
  obtain ⟨known, _, got, feed⟩ := SquareBytes.bits header all w clean tail back
  dsimp only [ACManyBytes.received]
  rw [ACFinish.same raw left right w tail back, got, Writer.read_bind]
  exact squares ac seen start ok known feed
/-- info: 'Kotsubu.Spec.Jpeg.RefinementLeadRead.silent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms silent

/-- info: 'Kotsubu.Spec.Jpeg.RefinementLeadRead.kind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms kind

/-- info: 'Kotsubu.Spec.Jpeg.RefinementLeadRead.squares' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms squares

/-- info: 'Kotsubu.Spec.Jpeg.RefinementLeadRead.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms read

end Kotsubu.Spec.Jpeg.RefinementLeadRead
