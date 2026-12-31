import Spec.JpegRefinementDirectory

/-! # Reading the entire refinement vector after entropy coding

Use the byte buffer of the actual words and their number as
the input to the entropy writer. Unrelated bytes after the
buffer and unrelated bits on either side of the scan do not
change the recovered requests or the final bit position. -/

namespace Kotsubu.Spec.Jpeg.RefinementFile
open RefinementVector RefinementPayload RefinementDirectory

def send (s : HeaderNames.Scan) (scan : Scan) (ps : List Packet)
    (w : Writer.Buffer) (tail : List UInt8) :=
  Entropy.send s (packed scan ps ++ tail) (written scan 0 ps).length w

def file (s : HeaderNames.Scan) (scan : Scan) (ps : List Packet)
    (w : Writer.Buffer) (tail : List UInt8) (back : List Bool) :=
  Entropy.finish (send s scan ps w tail) back

variable {s : HeaderNames.Scan} {scan : Scan} {ps : List Packet} {w : Writer.Buffer}

attribute [local irreducible] Entropy.send Entropy.receive Entropy.finish
  HeaderNames.Scan.stream packed fields written

theorem same (given : Sent s scan ps) (w : Writer.Buffer) (tail : List UInt8) (back : List Bool) :
    file s scan ps w tail back = SquareBytes.file s (fields s scan [] ps) w tail back := by
  rw [file, send, bytes given, size given.mode given.ac given.checked, SquareBytes.file]

theorem bits (given : Sent s scan ps) (clean : w.held.Clean ∧ w.held.size < 8) (tail : List UInt8) :
    let after := send s scan ps w tail
    after.held.Clean ∧ after.held.size < 8 ∧
      after.bits .jpeg = w.bits .jpeg ++ s.stream (fields s scan [] ps) := by
  obtain ⟨record, actual⟩ := SquareBytes.accounted given.header (fit given)
  rw [send, bytes given, size given.mode given.ac given.checked]
  exact Entropy.sent record actual tail w clean

theorem schedule (given : Sent s scan ps) :
    ∃ plan, Schedule.Plan s (fields s scan [] ps) plan :=
  Schedule.available (SquareBytes.accounted given.header (fit given)).1

theorem receive (given : Sent s scan ps) (clean : w.held.Clean ∧ w.held.size < 8)
    (tail : List UInt8) (back : List Bool) {plan}
    (use : Schedule.Plan s (fields s scan [] ps) plan) :
    Entropy.receive s (file s scan ps w tail back) (w.bits .jpeg).length plan =
      .ok ((fields s scan [] ps).map (fun t => Issued.request (s.item t)),
        (w.bits .jpeg).length + (s.stream (fields s scan [] ps)).length) := by
  obtain ⟨record, actual⟩ := SquareBytes.accounted given.header (fit given)
  have exactBits := (bits given clean tail).2.2
  rw [file, ← List.length_append, ← exactBits, send, bytes given, size given.mode given.ac given.checked]
  exact Entropy.scan record actual use w clean tail back
/-- info: 'Kotsubu.Spec.Jpeg.RefinementFile.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms same

/-- info: 'Kotsubu.Spec.Jpeg.RefinementFile.bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bits

/-- info: 'Kotsubu.Spec.Jpeg.RefinementFile.schedule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms schedule

/-- info: 'Kotsubu.Spec.Jpeg.RefinementFile.receive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms receive

end Kotsubu.Spec.Jpeg.RefinementFile
