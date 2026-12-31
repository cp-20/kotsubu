import Spec.WriterAppend

/-! # JPEG table entries

A symbol has a prefix and a field of plain bits. The low byte
of an entry counts both. The prefix sits above the space for the
plain bits, even when there is no prefix or no payload. -/

namespace Kotsubu.Spec.Jpeg.Sent
open Writer

/-- bits_of puts a code above the uncoded field, reserving the
    low byte for their total length. -/
def entry (code : Word) (n : Nat) : Nat :=
  (code.value * 2 ^ n) * 256 + (code.size + n)

/-- append_bits takes the low six bits as the length. -/
def sent (e suffix : Nat) : Word :=
  ⟨e % 64, e / 256 ||| suffix⟩

theorem length_fields (code : Word) (n : Nat) (room : code.size + n ≤ 30) :
    entry code n / 256 = code.value * 2 ^ n ∧
    entry code n % 256 = code.size + n ∧ entry code n % 64 = code.size + n := by
  unfold entry
  omega

theorem joined (code suffix : Word) (room : code.size + suffix.size ≤ 30) :
    sent (entry code suffix.size) suffix.value = code.join .jpeg suffix := by
  obtain ⟨high, _, length⟩ := length_fields code suffix.size room
  simp only [sent, high, length, Word.join, ite_true, Nat.shiftLeft_eq]

/-- No payload bit overwrites any bit of the code. The word seen by
    jpeg_four and by the scalar tail has the same length and value. -/
theorem delivered (code suffix : Word) (room : code.size + suffix.size ≤ 30)
    (a : code.Clean) (b : suffix.Clean) :
    let e := entry code suffix.size
    let w := sent e suffix.value
    w.Clean ∧ w.size = e % 256 ∧ w.bits .jpeg = code.bits .jpeg ++ suffix.bits .jpeg := by
  dsimp only
  rw [joined code suffix room, (length_fields code suffix.size room).2.1]
  exact ⟨Word.join_clean .jpeg a b, rfl, Word.join_bits .jpeg a b⟩

/-- Several kinds can use the same symbol. Each still has its own
    field length and bit pattern. -/
def packed (tokens : List (Word × Word)) : List Bool :=
  tokens.flatMap fun (code, field) => (sent (entry code field.size) field.value).bits .jpeg

theorem sequence (tokens : List (Word × Word))
    (ok : ∀ t ∈ tokens, t.1.size + t.2.size ≤ 30 ∧ t.1.Clean ∧ t.2.Clean) :
    packed tokens = tokens.flatMap fun (code, field) => code.bits .jpeg ++ field.bits .jpeg := by
  induction tokens with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨code, field⟩ := t
    obtain ⟨room, a, b⟩ := ok (code, field) (by simp)
    have tail := ih (fun x hx => ok x (List.mem_cons_of_mem _ hx))
    simp only [packed, List.flatMap_cons] at tail ⊢
    rw [(delivered code field room a b).2.2, tail]

/-- info: 'Kotsubu.Spec.Jpeg.Sent.length_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms length_fields

/-- info: 'Kotsubu.Spec.Jpeg.Sent.joined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms joined

/-- info: 'Kotsubu.Spec.Jpeg.Sent.delivered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms delivered

/-- info: 'Kotsubu.Spec.Jpeg.Sent.sequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sequence

end Kotsubu.Spec.Jpeg.Sent
