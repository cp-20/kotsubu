import Spec.JpegPhysicalSlot

/-! # Both directions between stored bytes and listed JPEG kinds

A token's high bits address a unique entry. Its field comes from
the rest of the stored word, even when two entries have the same
Huffman symbol. Conversely every listed kind is the target of a
physical read. A plain suffix bypasses the Huffman book. -/

namespace Kotsubu.Spec.Jpeg.PhysicalIndex
open HeaderNames PhysicalSlot

def targets (s : HeaderNames.Scan) (xs : List Input) (tail : List UInt8) (i j : Nat) :=
  j < s.n ∧ s.kind j = high s.mode (wordAt s.mode xs tail i)

def unpack (s : HeaderNames.Scan) (xs : List Input) (tail : List UInt8) (i j : Nat) : Input :=
  let word := wordAt s.mode xs tail i
  ⟨high s.mode word, s.value j, low s.mode word⟩

variable {s : HeaderNames.Scan} {xs : List Input} {t : Input} {i j : Nat} {tail : List UInt8}

theorem unique (header : SquareBytes.Tables s xs) (fit : Events.fits s.mode xs)
    (tail : List UInt8) (here : xs[i]? = some t) :
    ∃ j, targets s xs tail i j ∧ unpack s xs tail i j = t ∧
      ∀ k, targets s xs tail i k → k = j := by
  have named := Entries.unique_kind (SquareBytes.accounted header fit).1 (List.mem_of_getElem? here)
  obtain ⟨j, inside, kind, meaning, only⟩ := named
  obtain ⟨_, upper, lower⟩ := read header fit tail here
  refine ⟨j, ⟨inside, kind.trans upper.symm⟩, ?_, fun k h => only k h.1 (h.2.trans upper)⟩
  simp only [unpack, upper, lower, meaning]

theorem exactInput (header : SquareBytes.Tables s xs) (fit : Events.fits s.mode xs)
    (here : xs[i]? = some t) (points : targets s xs tail i j) :
    unpack s xs tail i j = t ∧ Entries.issued s (s.item t) ∧
    Passes.load s.bits s.mode (wordAt s.mode xs tail i) = Issued.word s.output (s.item t) := by
  obtain ⟨k, _, same, only⟩ := unique header fit tail here
  obtain ⟨_, named, got, _⟩ :=
    Entries.value (SquareBytes.accounted header fit).1 (List.mem_of_getElem? here)
  rw [only j points, (read header fit tail here).1]
  exact ⟨same, named, got⟩

theorem every (header : SquareBytes.Tables s xs) (fit : Events.fits s.mode xs)
    (tail : List UInt8) (inside : j < s.n) :
    ∃ i, i < xs.length ∧ targets s xs tail i j ∧ xs[i]? = some (unpack s xs tail i j) := by
  have len : (xs.map Input.kind).length < 2 ^ 32 := by simpa using header.room
  have uses := (Tally.registered (Weights.batches header.counted) len header.slots).2 j inside
  obtain ⟨t, member, kind⟩ := List.mem_map.mp uses
  obtain ⟨i, here⟩ := List.mem_iff_getElem?.mp member
  have points : targets s xs tail i j :=
    ⟨inside, kind.symm.trans (read header fit tail here).2.1.symm⟩
  exact ⟨i, (List.getElem?_eq_some_iff.mp here).1, points, by
    rw [(exactInput header fit here points).1, here]⟩

theorem same (header : SquareBytes.Tables s xs) (fit : Events.fits s.mode xs)
    {a b i' j' tail'} (here : xs[i]? = some a) (there : xs[i']? = some b)
    (left : targets s xs tail i j) (right : targets s xs tail' i' j') :
    (j = j' ↔ a.kind = b.kind) ∧ (j = j' → a.meaning = b.meaning) := by
  obtain ⟨_, highA, _⟩ := read header fit tail here
  obtain ⟨_, highB, _⟩ := read header fit tail' there
  have ka := left.2.trans highA
  have kb := right.2.trans highB
  obtain ⟨_, _, _, only⟩ := unique header fit tail here
  refine ⟨⟨fun h => ka.symm.trans ((congrArg s.kind h).trans kb), ?_⟩, ?_⟩
  · intro equal
    exact (only j left).trans (only j' ⟨right.1, kb.trans (equal.symm.trans highA.symm)⟩).symm
  · intro eq
    rw [← (exactInput header fit here left).1, ← (exactInput header fit there right).1, eq]
    rfl
/-- info: 'Kotsubu.Spec.Jpeg.PhysicalIndex.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms unique

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalIndex.exactInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exactInput

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalIndex.every' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms every

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalIndex.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms same

end Kotsubu.Spec.Jpeg.PhysicalIndex
