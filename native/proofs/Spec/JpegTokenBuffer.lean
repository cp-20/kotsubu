import Spec.JpegSchedule

/-! # The little-endian token buffer

The first progressive AC scan is for a single component. Its
16-bit tokens devote eight bits to the kind and cannot contain
a second table bit. The other scans use five or nine kind bits.
Read the byte layouts of SENT_TWO and SENT_FOUR and recover each
code lookup and the arguments of the bit appender. -/

namespace Kotsubu.Spec.Jpeg.TokenBuffer
open Writer HeaderNames Decoded

def value (mode : Nat) (t : Input) :=
  t.kind * 2 ^ Passes.shift mode + t.payload

def size (mode : Nat) := if mode = 2 then 4 else 2

def physical (mode : Nat) (xs : List Input) :=
  mode = 1 → ∀ t ∈ xs, t.kind < 256

theorem bound {s xs t} (record : Account s xs) (actual : physical s.mode xs) (ht : t ∈ xs) :
    value s.mode t < 2 ^ (8 * size s.mode) := by
  obtain ⟨clean, n, shape⟩ := record.input t ht
  have small := (Fields.room shape).1
  have low := Nat.lt_of_lt_of_le clean
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Fields.room shape).2.2.2.1)
  have zero : s.mode = 0 → t.kind < 32 := by
    intro mean
    have dc {k m extra} (kind : Fields.Shape 0 k m extra) : k < 32 := by
      cases kind <;> omega
    rw [mean] at shape
    exact dc shape
  have one : s.mode = 1 → t.kind < 256 := fun h => actual h _ ht
  unfold value size
  unfold Passes.shift at low ⊢
  by_cases a : s.mode = 0
  · simp [a] at low ⊢
    omega
  by_cases b : s.mode = 1
  · simp [b] at low ⊢
    omega
  by_cases c : s.mode = 2 <;> simp [a, b, c] at low ⊢ <;> omega

def put (mode x : Nat) : List UInt8 :=
  x.toUInt8 :: (x / 256).toUInt8 ::
    if mode = 2 then [(x / 65536).toUInt8, (x / 16777216).toUInt8] else []

def two (b : List UInt8) := (b[0]?.getD 0).toNat + 256 * (b[1]?.getD 0).toNat

def load (mode : Nat) (b : List UInt8) :=
  if mode = 2 then two b + 65536 * two (b.drop 2) else two b

theorem little {mode x} (small : x < 2 ^ (8 * size mode)) (tail : List UInt8) :
    load mode (put mode x ++ tail) = x := by
  by_cases last : mode = 2 <;>
    simp [size, last, load, two, put, Nat.toUInt8, UInt8.toNat_ofNat'] at small ⊢ <;> omega

theorem next (mode x : Nat) (tail : List UInt8) :
    (put mode x ++ tail).drop (size mode) = tail := by
  by_cases last : mode = 2 <;> simp [put, size, last]

def buffer (mode : Nat) (xs : List Input) := xs.flatMap (fun t => put mode (value mode t))

def consume (mode : Nat) (entries : Passes.Words) : Nat → List UInt8 → List Word
  | 0, _ => []
  | n + 1, b =>
    Passes.load entries mode (load mode b) :: consume mode entries n (b.drop (size mode))

theorem inputs {s : Scan} {xs : List Input}
    (small : ∀ t ∈ xs, value s.mode t < 2 ^ (8 * size s.mode)) (tail : List UInt8) :
    consume s.mode s.bits xs.length (buffer s.mode xs ++ tail) = xs.map s.packed := by
  induction xs with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨one, more⟩ := List.forall_mem_cons.mp small
    rw [List.length_cons, show buffer s.mode (t :: ts) =
      put s.mode (value s.mode t) ++ buffer s.mode ts from rfl, List.append_assoc,
      consume, little one, next, ih more]
    rfl

theorem packed {s xs} (record : Account s xs) (actual : physical s.mode xs) (tail : List UInt8)
    (b : Writer.Buffer) (clean : b.held.Clean) :
    let words := consume s.mode s.bits xs.length (buffer s.mode xs ++ tail)
    (∀ w ∈ words, w.Clean ∧ w.size ≤ 30) ∧
    (b.run .jpeg words).bits .jpeg = b.bits .jpeg ++ s.stream xs := by
  dsimp only
  rw [inputs (fun _ ht => bound record actual ht)]
  have ok (w : Word) (hw : w ∈ xs.map s.packed) : w.Clean ∧ w.size ≤ 30 := by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw
    have item := checked record t ht
    rw [item.equal]
    have ready := Issued.named item.ready
    exact ⟨ready.1, ready.2.1⟩
  exact ⟨ok, Writer.Buffer.run_bits _ _ _ clean (fun _ hw => (ok _ hw).1)⟩
/-- info: 'Kotsubu.Spec.Jpeg.TokenBuffer.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bound

/-- info: 'Kotsubu.Spec.Jpeg.TokenBuffer.little' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms little

/-- info: 'Kotsubu.Spec.Jpeg.TokenBuffer.next' depends on axioms: [propext] -/
#guard_msgs in #print axioms next

/-- info: 'Kotsubu.Spec.Jpeg.TokenBuffer.inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms inputs

/-- info: 'Kotsubu.Spec.Jpeg.TokenBuffer.packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms packed

end Kotsubu.Spec.Jpeg.TokenBuffer
