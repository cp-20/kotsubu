import Spec.JpegPhysicalRanges

/-! # The two bit strings of an individual JPEG word

Read the prefix width and value out of the selected Huffman entry.
The second string is the original payload at the kind's declared
width, including any correction bits. Both are most-significant-bit
first. A raw word has the empty prefix with value zero. -/

namespace Kotsubu.Spec.Jpeg.PhysicalFields
open Writer HeaderNames PhysicalCodes

def code (s : HeaderNames.Scan) (t : Input) : Word :=
  ⟨PhysicalWidth.prefixSize s t, Issued.prefixOf s.output (s.item t) / 256⟩

def plain (t : Input) : Word := ⟨t.meaning.plain, t.payload⟩

variable {s : HeaderNames.Scan} {ws : List Nat} {xs : List Input} {t : Input}

theorem clean (h : Given s ws xs) (ht : t ∈ xs) :
    (code s t).Clean ∧ (plain t).Clean := by
  refine ⟨?_, ((accounted h).1.input t ht).1⟩
  have sent := (Entries.value (accounted h).1 ht).2.1
  unfold Entries.issued at sent
  unfold code PhysicalWidth.prefixSize
  split at sent
  · rw [sent]
    unfold Word.Clean
    decide
  · obtain ⟨_, word, _, _, _, _, _, _, _, limit, ok, entry⟩ := sent
    rw [entry, show (256 * word.value + word.size) % 256 = word.size by omega,
      show (256 * word.value + word.size) / 256 = word.value by omega]
    exact ok

attribute [local irreducible] Sent.sent Issued.prefixOf

theorem loaded (h : Given s ws xs) (ht : t ∈ xs) :
    s.packed t = Sent.sent (Sent.entry (code s t) (plain t).size) (plain t).value := by
  have same : (s.item t).meaning.plain = t.meaning.plain := (Sharing.fields s.dc s.ac t.meaning).2
  have payload : (s.item t).payload = t.payload := rfl
  simp only [(Decoded.checked (accounted h).1 t ht).equal, Issued.word, Issued.liftCode, same,
    payload, code, PhysicalWidth.prefixSize, plain, Sent.entry]

theorem pieces (h : Given s ws xs) (ht : t ∈ xs) :
    s.stream [t] = (code s t).bits .jpeg ++ (plain t).bits .jpeg := by
  have room : (code s t).size + (plain t).size ≤ 30 := (PhysicalWidth.bound h ht).2
  obtain ⟨a, b⟩ := clean h ht
  simp only [HeaderNames.Scan.stream, List.map_cons, List.map_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, loaded h ht, (Sent.delivered _ _ room a b).2.2]

theorem prefixEnd (h : Given s ws xs) {i : Nat} (here : xs[i]? = some t)
    (w : Writer.Buffer) (tail : List UInt8) :
    PhysicalCursor.cursor s ws w tail (i + 1) =
      PhysicalCursor.cursor s ws w tail i + (code s t).size + (plain t).size := by
  rw [PhysicalCursor.next h here, pieces h (List.mem_of_getElem? here), List.length_append,
    bits_length, bits_length, Nat.add_assoc]
/-- info: 'Kotsubu.Spec.Jpeg.PhysicalFields.clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms clean

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalFields.loaded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms loaded

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalFields.pieces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pieces

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalFields.prefixEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms prefixEnd

end Kotsubu.Spec.Jpeg.PhysicalFields
