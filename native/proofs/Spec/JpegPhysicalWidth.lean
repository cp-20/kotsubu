import Spec.JpegPhysicalCursor

/-! # Length of each issued JPEG field

The low byte of the assigned code counts the prefix only.
The six-bit size of the packed word includes every payload
bit. A raw field has no prefix, but must carry at least one
bit. A zero-length payload still has a nonempty prefix. -/

namespace Kotsubu.Spec.Jpeg.PhysicalWidth
open PhysicalCodes HeaderNames KindsFollowed

variable {s : HeaderNames.Scan} {ws : List Nat} {xs : List Input} {t : Input}

theorem plain {mode k m n} (shape : Fields.Shape mode k m n) (raw : m.code = 4) :
    0 < m.plain := by
  cases shape <;> simp only at raw ⊢ <;> omega

theorem shared (dc ac : Bool) (m : Meaning) :
    (Sharing.chosen dc ac m).code = 4 ↔ m.code = 4 := by
  unfold Sharing.chosen
  split
  · rename_i first
    simp only [Bool.and_eq_true, beq_iff_eq] at first
    simp [first.2]
  · split
    · rename_i second
      simp only [Bool.and_eq_true, beq_iff_eq] at second
      simp [second.2]
    · exact Iff.rfl

def prefixSize (s : HeaderNames.Scan) (t : Input) := Issued.prefixOf s.output (s.item t) % 256
def width (s : HeaderNames.Scan) (t : Input) := prefixSize s t + t.meaning.plain

theorem prefixBound (h : Given s ws xs) (ht : t ∈ xs) :
    if t.meaning.code = 4 then prefixSize s t = 0 else 1 ≤ prefixSize s t ∧ prefixSize s t ≤ 16 := by
  have issued := (Entries.value (accounted h).1 ht).2.1
  unfold Entries.issued at issued
  have same : (s.item t).meaning.code = 4 ↔ t.meaning.code = 4 := shared _ _ _
  unfold prefixSize
  split
  next raw => rw [ite_eq_left (same.mpr raw)] at issued; rw [issued]
  next coded =>
    rw [ite_eq_right (mt same.mp coded)] at issued
    obtain ⟨_, word, _, _, _, _, _, _, pos, room, _, code⟩ := issued
    rw [code]
    omega

theorem bound (h : Given s ws xs) (ht : t ∈ xs) : 1 ≤ width s t ∧ width s t ≤ 30 := by
  obtain ⟨n, shape⟩ := ((accounted h).1.input t ht).2
  have fit := (Fields.room shape).2.2.2.2
  have len := prefixBound h ht
  unfold width
  split at len
  next raw =>
    have positive := plain shape raw
    rw [ite_eq_left raw] at fit
    omega
  next coded => rw [ite_eq_right coded] at fit; omega

theorem length (h : Given s ws xs) (ht : t ∈ xs) :
    (s.stream [t]).length = width s t := by
  have room := (bound h ht).2
  have same : (s.item t).meaning.plain = t.meaning.plain := (Sharing.fields s.dc s.ac t.meaning).2
  simp only [HeaderNames.Scan.stream, List.map_cons, List.map_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, Writer.bits_length]
  rw [(Decoded.checked (accounted h).1 t ht).equal, Issued.word, Issued.liftCode, same]
  simp only [Sent.sent]
  unfold width prefixSize at *
  omega
/-- info: 'Kotsubu.Spec.Jpeg.PhysicalWidth.plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms plain

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalWidth.shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms shared

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalWidth.prefixBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms prefixBound

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalWidth.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bound

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalWidth.length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms length

end Kotsubu.Spec.Jpeg.PhysicalWidth
