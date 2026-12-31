import Spec.JpegPhysicalFile

/-! # Any sequence of writes from a counted JPEG token buffer

Splitting the input advances in units of 16 or 32 bits, according
to the mode. The output advances by the actual code and payload
widths and may share a byte across calls. Empty calls are allowed. -/

namespace Kotsubu.Spec.Jpeg.PhysicalChunks
open PhysicalBytes PhysicalCodes TokenBuffer

def skip (mode n : Nat) (data : List UInt8) := data.drop (n * size mode)

theorem split (mode : Nat) (book : Passes.Words) (n m : Nat) (data : List UInt8) :
    consume mode book (n + m) data =
      consume mode book n data ++ consume mode book m (skip mode n data) := by
  induction n generalizing data with
  | zero => simp [skip, consume]
  | succ n ih =>
    rw [Nat.succ_add, consume, consume, ih, List.cons_append]
    simp only [skip, List.drop_drop, Nat.succ_mul, Nat.add_comm (size mode)]

def send (s : HeaderNames.Scan) : List Nat → List UInt8 → Writer.Buffer → Writer.Buffer
  | [], _, w => w
  | n :: ns, data, w =>
    send s ns (skip s.mode n data) (Entropy.send s data n w)

theorem join (s : HeaderNames.Scan) (ns : List Nat) (data : List UInt8) (w : Writer.Buffer) :
    send s ns data w = Entropy.send s data ns.sum w := by
  induction ns generalizing data w with
  | nil => rfl
  | cons n ns ih =>
    rw [send, ih, List.sum_cons]
    unfold Entropy.send
    rw [split, Writer.Buffer.run, Writer.Buffer.run, Writer.Buffer.run, List.foldl_append]

def file (s : HeaderNames.Scan) (ws ns : List Nat) (w : Writer.Buffer)
    (tail : List UInt8) (back : List Bool) :=
  Entropy.finish (send s ns (packed s ws ++ tail) w) back

variable {s : HeaderNames.Scan} {ws ns : List Nat} {xs : List HeaderNames.Input} {w : Writer.Buffer}

theorem same (total : ns.sum = ws.length) (s : HeaderNames.Scan) (w : Writer.Buffer)
    (tail : List UInt8) (back : List Bool) :
    file s ws ns w tail back = PhysicalFile.file s ws w tail back := by
  rw [file, join, total, PhysicalFile.file, PhysicalFile.send]

attribute [local irreducible] Entropy.receive HeaderNames.Scan.stream PhysicalFile.file

theorem receive (h : Given s ws xs) (total : ns.sum = ws.length)
    (clean : w.held.Clean ∧ w.held.size < 8) (tail : List UInt8) (back : List Bool)
    {plan} (use : Schedule.Plan s xs plan) :
    Entropy.receive s (file s ws ns w tail back) (w.bits .jpeg).length plan =
      .ok (xs.map (fun t => Issued.request (s.item t)), (w.bits .jpeg).length + (s.stream xs).length) := by
  rw [same total]
  exact PhysicalFile.receive h clean tail back use
/-- info: 'Kotsubu.Spec.Jpeg.PhysicalChunks.split' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms split

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalChunks.join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms join

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalChunks.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms same

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalChunks.receive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms receive

end Kotsubu.Spec.Jpeg.PhysicalChunks
