import Spec.JpegPhysicalFields

/-! # The prefix bits and value bits in the stuffed JPEG file

Start with a token index. Determine the initial bit offset from
the physical bytes, remove byte stuffing, and inspect each of
the two consecutive fields at that position. -/

namespace Kotsubu.Spec.Jpeg.PhysicalBits
open Writer PhysicalCodes PhysicalFields PhysicalCursor

def valueAt (file : File) (i : Nat) :=
  Writer.unpack .jpeg file >>= fun data => bit .jpeg data i

def has (file : File) (pos : Nat) (bits : List Bool) : Prop :=
  ∀ i b, bits[i]? = some b → valueAt file (pos + i) = .ok b.toNat

attribute [local irreducible] asFile packedBytes bit

theorem two (front a b back : List Bool) :
    let file := pack .jpeg ((front ++ (a ++ b)) ++ back)
    has file front.length a ∧ has file (front.length + a.length) b := by
  have feed := (packed_feeds .jpeg ((front ++ (a ++ b)) ++ back)).append.1.append.2
  rw [Nat.zero_add] at feed
  simp only [has, valueAt, unpack_pack, read_bind]
  exact feed.append

attribute [local irreducible] has pack HeaderNames.Scan.stream Entropy.send

theorem fields {s : HeaderNames.Scan} {ws ns : List Nat} {xs : List HeaderNames.Input}
    {i : Nat} {t : HeaderNames.Input} {w : Writer.Buffer}
    (h : Given s ws xs) (total : ns.sum = ws.length) (here : xs[i]? = some t)
    (clean : w.held.Clean ∧ w.held.size < 8) (tail : List UInt8) (back : List Bool) :
    let file := PhysicalChunks.file s ws ns w tail back
    let pos := cursor s ws w tail i
    has file pos ((code s t).bits .jpeg) ∧
      has file (pos + (code s t).size) ((plain t).bits .jpeg) := by
  have room : i ≤ ws.length := by
    rw [PhysicalBytes.count h]
    exact Nat.le_of_lt (List.getElem?_eq_some_iff.mp here).choose
  have part : Given s ws (xs.take i ++ [t] ++ xs.drop (i + 1)) := by rwa [PhysicalAt.cut here]
  dsimp only
  rw [located h room, PhysicalAt.start, PhysicalChunks.same total, PhysicalFile.file, Entropy.finish,
    (PhysicalFile.bits part clean tail).2.2, PhysicalSlice.append, PhysicalSlice.append,
    ← List.append_assoc, ← List.append_assoc, List.append_assoc _ _ back,
    pieces h (List.mem_of_getElem? here), ← List.length_append, ← bits_length .jpeg (code s t)]
  exact two _ _ _ _
/-- info: 'Kotsubu.Spec.Jpeg.PhysicalBits.two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms two

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalBits.fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fields

end Kotsubu.Spec.Jpeg.PhysicalBits
