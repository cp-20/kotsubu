import Spec.JpegPhysicalBytes

/-! # The finished bit interval from the counted JPEG bytes

This uses the actual length and bytes of each of the four
scan modes, with any prior partial byte and trailing data.
A matching read schedule exists. Any such schedule recovers
every request, and stops at the bit after the final field. -/

namespace Kotsubu.Spec.Jpeg.PhysicalFile
open PhysicalScans PhysicalCodes PhysicalBytes

def send (s : HeaderNames.Scan) (ws : List Nat) (w : Writer.Buffer) (tail : List UInt8) :=
  Entropy.send s (packed s ws ++ tail) ws.length w

def file (s : HeaderNames.Scan) (ws : List Nat) (w : Writer.Buffer)
    (tail : List UInt8) (back : List Bool) :=
  Entropy.finish (send s ws w tail) back

variable {s : HeaderNames.Scan} {ws : List Nat} {xs : List HeaderNames.Input} {w : Writer.Buffer}

attribute [local irreducible] Entropy.send Entropy.finish Entropy.receive HeaderNames.Scan.stream
  TokenBuffer.buffer packed

theorem same (h : Given s ws xs) (w : Writer.Buffer) (tail : List UInt8) (back : List Bool) :
    file s ws w tail back = SquareBytes.file s xs w tail back := by
  rw [file, send, bytes h, count h, SquareBytes.file]

theorem bits (h : Given s ws xs) (clean : w.held.Clean ∧ w.held.size < 8) (tail : List UInt8) :
    let after := send s ws w tail
    after.held.Clean ∧ after.held.size < 8 ∧ after.bits .jpeg = w.bits .jpeg ++ s.stream xs := by
  rw [send, bytes h, count h]
  exact Entropy.sent (accounted h).1 (accounted h).2 tail w clean

theorem schedule (h : Given s ws xs) : ∃ plan, Schedule.Plan s xs plan :=
  Schedule.available (accounted h).1

theorem receive (h : Given s ws xs) (clean : w.held.Clean ∧ w.held.size < 8)
    (tail : List UInt8) (back : List Bool) {plan} (use : Schedule.Plan s xs plan) :
    Entropy.receive s (file s ws w tail back) (w.bits .jpeg).length plan =
      .ok (xs.map (fun t => Issued.request (s.item t)), (w.bits .jpeg).length + (s.stream xs).length) := by
  have actual := (bits h clean tail).2.2
  rw [file, ← List.length_append, ← actual, send, bytes h, count h]
  exact Entropy.scan (accounted h).1 (accounted h).2 use w clean tail back

theorem following (h : Given s ws xs) (w : Writer.Buffer) (a b : List UInt8) (back : List Bool)
    (clean : w.held.Clean ∧ w.held.size < 8) :
    file s ws w a back = file s ws w b back := by
  unfold file Entropy.finish
  rw [(bits h clean a).2.2, (bits h clean b).2.2]
/-- info: 'Kotsubu.Spec.Jpeg.PhysicalFile.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms same

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalFile.bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bits

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalFile.schedule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms schedule

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalFile.receive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms receive

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalFile.following' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms following

end Kotsubu.Spec.Jpeg.PhysicalFile
