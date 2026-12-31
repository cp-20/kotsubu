import Spec.JpegPhysicalAt

/-! # Locating the bit cursor from the little-endian storage alone

Use the input word count, bytes and table lookups to calculate
the start of a field. In particular, the list of intended inputs
is not supplied to this calculation. -/

namespace Kotsubu.Spec.Jpeg.PhysicalCursor
open PhysicalCodes TokenBuffer

variable {s : HeaderNames.Scan} {ws ns : List Nat} {xs : List HeaderNames.Input}
  {i x : Nat} {t : HeaderNames.Input} {w : Writer.Buffer}

def cursor (s : HeaderNames.Scan) (ws : List Nat) (w : Writer.Buffer) (tail : List UInt8) (i : Nat) :=
  (w.bits .jpeg).length +
    ((consume s.mode s.bits i (PhysicalBytes.packed s ws ++ tail)).flatMap (·.bits .jpeg)).length

theorem prefixWords (h : Given s ws xs) (boundI : i ≤ ws.length) (tail : List UInt8) :
    consume s.mode s.bits i (PhysicalBytes.packed s ws ++ tail) = (xs.take i).map s.packed := by
  have len : (xs.take i).length = i := by
    rw [List.length_take, Nat.min_eq_left (PhysicalBytes.count h ▸ boundI)]
  have smaller : ∀ t ∈ xs.take i, value s.mode t < 2 ^ (8 * size s.mode) :=
    fun _ ht => bound (accounted h).1 (accounted h).2 (List.mem_of_mem_take ht)
  have kept := inputs smaller (buffer s.mode (xs.drop i) ++ tail)
  have bytes : buffer s.mode (xs.take i) ++ buffer s.mode (xs.drop i) = PhysicalBytes.packed s ws := by
    rw [PhysicalBytes.bytes h, buffer, buffer, ← List.flatMap_append, List.take_append_drop]
    rfl
  rwa [len, ← List.append_assoc, bytes] at kept

theorem located (h : Given s ws xs) (boundI : i ≤ ws.length) (w : Writer.Buffer) (tail : List UInt8) :
    cursor s ws w tail i = PhysicalAt.start s w xs i := by
  rw [cursor, prefixWords h boundI, PhysicalAt.start, HeaderNames.Scan.stream]

theorem next (h : Given s ws xs) (here : xs[i]? = some t) (w : Writer.Buffer) (tail : List UInt8) :
    cursor s ws w tail (i + 1) = cursor s ws w tail i + (s.stream [t]).length := by
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp here
  have room : i + 1 ≤ ws.length := by rw [PhysicalBytes.count h]; exact inside
  rw [located h room, located h (Nat.le_of_succ_le room), PhysicalAt.start, PhysicalAt.start,
    List.take_succ_eq_append_getElem inside, PhysicalSlice.append, List.length_append, Nat.add_assoc]

theorem endPos (h : Given s ws xs) (w : Writer.Buffer) (tail : List UInt8) :
    cursor s ws w tail ws.length = (w.bits .jpeg).length + (s.stream xs).length := by
  rw [located h (Nat.le_refl _), PhysicalAt.start, PhysicalBytes.count h, List.take_length]

attribute [local irreducible] PhysicalAt.reads PhysicalValues.unpack PhysicalChunks.file cursor

theorem read (h : Given s ws xs) (total : ns.sum = ws.length) (here : ws[i]? = some x)
    (clean : w.held.Clean ∧ w.held.size < 8) (tail : List UInt8) (back : List Bool) :
    ∃ j, PhysicalValues.points s x j ∧ PhysicalAt.reads s (PhysicalChunks.file s ws ns w tail back)
      (cursor s ws w tail i) (PhysicalValues.unpack s x j) := by
  obtain ⟨_, j, hit, _, reads, _⟩ := PhysicalAt.fromBytes h total here clean tail back
  have inside := (List.getElem?_eq_some_iff.mp here).choose
  rw [located h (Nat.le_of_lt inside)]
  exact ⟨j, hit, reads⟩
/-- info: 'Kotsubu.Spec.Jpeg.PhysicalCursor.prefixWords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms prefixWords

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalCursor.located' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms located

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalCursor.next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms next

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalCursor.endPos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms endPos

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalCursor.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms read

end Kotsubu.Spec.Jpeg.PhysicalCursor
