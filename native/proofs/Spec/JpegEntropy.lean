import Spec.JpegTokenBuffer

/-! # A scan between arbitrary preceding and following bits

Start with the bytes of little-endian tokens. The packed stream can
share a byte with either neighbor. Finish with JPEG one bits and
byte stuffing, remove the stuffing through the format reader, then
recover every requested symbol and payload and the exact stop. -/

namespace Kotsubu.Spec.Jpeg.Entropy
open Writer HeaderNames Decoded TokenBuffer

def send (s : Scan) (data : List UInt8) (n : Nat) (b : Writer.Buffer) :=
  b.run .jpeg (consume s.mode s.bits n data)

def finish (b : Writer.Buffer) (back : List Bool) :=
  pack .jpeg (b.bits .jpeg ++ back)

def receive (s : Scan) (file : File) (start : Nat) (plan : List Schedule.Action) :=
  unpack .jpeg file >>= fun data => Schedule.decode s.mode s.tables data start plan

theorem interval {s xs plan} (record : Account s xs) (h : Schedule.Plan s xs plan)
    (front back : List Bool) :
    receive s (pack .jpeg ((front ++ s.stream xs) ++ back)) front.length plan =
      .ok (xs.map (fun t => Issued.request (s.item t)), front.length + (s.stream xs).length) := by
  have feed := (packed_feeds .jpeg ((front ++ s.stream xs) ++ back)).append.1.append.2
  rw [Nat.zero_add] at feed
  simp only [receive, unpack_pack, read_bind, Schedule.scan record h _ _ feed]

theorem sent {s xs} (record : Account s xs) (actual : physical s.mode xs) (tail : List UInt8)
    (b : Writer.Buffer) (clean : b.held.Clean ∧ b.held.size < 8) :
    let after := send s (buffer s.mode xs ++ tail) xs.length b
    after.held.Clean ∧ after.held.size < 8 ∧
      after.bits .jpeg = b.bits .jpeg ++ s.stream xs := by
  have room := Writer.Buffer.run_clean .jpeg b
    (consume s.mode s.bits xs.length (buffer s.mode xs ++ tail)) clean
  exact ⟨room.1, room.2, (TokenBuffer.packed record actual tail b clean.1).2⟩

theorem scan {s xs plan} (record : Account s xs) (actual : physical s.mode xs)
    (schedule : Schedule.Plan s xs plan) (b : Writer.Buffer) (clean : b.held.Clean ∧ b.held.size < 8)
    (tail : List UInt8) (back : List Bool) :
    let after := send s (buffer s.mode xs ++ tail) xs.length b
    receive s (finish after back) (b.bits .jpeg).length plan =
      .ok (xs.map (fun t => Issued.request (s.item t)), (after.bits .jpeg).length) := by
  dsimp only [finish]
  rw [(sent record actual tail b clean).2.2, List.length_append]
  simp only [interval record schedule (b.bits .jpeg) back]

/-- A split between batches, even inside a partially written
    byte, gives the same buffer and therefore the same final file. -/
theorem batches {s left right} (record : Account s (left ++ right))
    (actual : physical s.mode (left ++ right)) (b : Writer.Buffer) (tail : List UInt8) :
    send s (buffer s.mode right ++ tail) right.length
      (send s ((buffer s.mode left ++ buffer s.mode right) ++ tail) left.length b) =
    send s (buffer s.mode (left ++ right) ++ tail) (left ++ right).length b := by
  have all := fun t ht => bound record actual (t := t) ht
  have before : ∀ t ∈ left, value s.mode t < 2 ^ (8 * size s.mode) :=
    fun _ ht => all _ (List.mem_append.mpr (.inl ht))
  have after : ∀ t ∈ right, value s.mode t < 2 ^ (8 * size s.mode) :=
    fun _ ht => all _ (List.mem_append.mpr (.inr ht))
  unfold send
  rw [List.append_assoc, inputs before, inputs after, inputs all,
    List.map_append, Writer.Buffer.run, Writer.Buffer.run, Writer.Buffer.run, List.foldl_append]
/-- info: 'Kotsubu.Spec.Jpeg.Entropy.interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms interval

/-- info: 'Kotsubu.Spec.Jpeg.Entropy.sent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sent

/-- info: 'Kotsubu.Spec.Jpeg.Entropy.scan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms scan

/-- info: 'Kotsubu.Spec.Jpeg.Entropy.batches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms batches

end Kotsubu.Spec.Jpeg.Entropy
