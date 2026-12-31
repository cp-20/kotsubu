import Spec.JpegPhysicalCodes

/-! # A counted JPEG word before and after serialization

The index is in tokens and the offset is in bytes. At each
offset the little-endian load recovers the original integer.
Directory lookup directly on the integer and lookup through
the byte buffer agree at every in-range position, even in
the presence of unrelated bytes after the buffer. -/

namespace Kotsubu.Spec.Jpeg.PhysicalBytes
open PhysicalCodes PhysicalScans

def packed (s : HeaderNames.Scan) (ws : List Nat) := ws.flatMap (TokenBuffer.put s.mode)

def read (s : HeaderNames.Scan) (ws : List Nat) (tail : List UInt8) (i : Nat) :=
  TokenBuffer.load s.mode ((packed s ws ++ tail).drop (i * TokenBuffer.size s.mode))

variable {s : HeaderNames.Scan} {ws : List Nat} {xs : List HeaderNames.Input}
  {i x : Nat}

theorem count (h : Given s ws xs) : ws.length = xs.length := by
  rw [(index h.counts h.seen).same, List.length_map]

theorem bytes (h : Given s ws xs) : packed s ws = TokenBuffer.buffer s.mode xs := by
  rw [packed, (index h.counts h.seen).same, ACFinish.bytes]

theorem length (h : Given s ws xs) :
    (packed s ws).length = ws.length * TokenBuffer.size s.mode := by
  rw [bytes h, count h, PhysicalSlot.length]

attribute [local irreducible] packed TokenBuffer.load TokenBuffer.buffer PhysicalInverse.resolve
  PhysicalLookup.resolve PhysicalInverse.recover

theorem loaded (h : Given s ws xs) (tail : List UInt8) (here : ws[i]? = some x) :
    read s ws tail i = x := by
  have p := index h.counts h.seen
  obtain ⟨t, atI, _⟩ := PhysicalValues.fields p here
  have eq := Option.some.inj ((PhysicalValues.word p atI).symm.trans here)
  rw [read, bytes h, ← eq]
  exact (PhysicalSlot.read (tables h.counts h.seen h.built) p.fit tail atI).1

theorem resolve (h : Given s ws xs) (tail : List UInt8) (here : ws[i]? = some x) :
    PhysicalInverse.resolve s (packed s ws ++ tail) i = PhysicalLookup.resolve s x := by
  rw [← loaded h tail here]
  unfold PhysicalInverse.resolve PhysicalLookup.resolve PhysicalLookup.find read PhysicalValues.unpack
  rfl

theorem recovered (h : Given s ws xs) (tail : List UInt8) :
    PhysicalInverse.recover s (packed s ws) tail = xs.map some := by
  rw [bytes h]
  exact PhysicalInverse.all (tables h.counts h.seen h.built) (index h.counts h.seen).fit tail

theorem same (h : Given s ws xs) (tail : List UInt8) :
    PhysicalInverse.recover s (packed s ws) tail = PhysicalLookup.recover s ws := by
  rw [recovered h tail, PhysicalScans.recovered h.counts h.seen]
/-- info: 'Kotsubu.Spec.Jpeg.PhysicalBytes.count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms count

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalBytes.bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bytes

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalBytes.length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms length

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalBytes.loaded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms loaded

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalBytes.resolve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms resolve

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalBytes.recovered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms recovered

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalBytes.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms same

end Kotsubu.Spec.Jpeg.PhysicalBytes
