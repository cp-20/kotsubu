import Spec.JpegRefinementOrder

/-! # The ordinary refinement sign in jpeg_last

The distance between consecutive entries includes the sign
itself. Subtract it from the distance in coefficient positions
to count the zeros. A short sign uses one word with the sign
above its correction bits, as in the compiled vector stores. -/

namespace Kotsubu.Spec.Jpeg.RefinementShort
open Refine RefinementSlots

def skipped (x : Sign) := 16 * x.skips.length + zeros x.path

def corrections (x : Sign) := ((x.skips.flatMap bits) ++ bits x.path).length

def steps (x : Sign) (places entries : Nat) :=
  entries = corrections x + 1 ∧ places = skipped x + entries

def odd (places entries : Nat) := 13 < entries - 1 ∨ 15 < places - entries

def ordinary (places entries : Nat) (p : Bool) (field : Nat) :=
  ((16 * (places - entries) + entries) <<< 23) +
    (if p then 1 <<< (entries - 1) else 0) + field

variable {x : Sign} {places entries : Nat}

theorem classifies (small : zeros x.path < 16) (pack : RefinementOrder.compact x)
    (seen : steps x places entries) :
    x.together = true ↔ ¬ odd places entries := by
  obtain ⟨n, k⟩ := seen
  unfold RefinementOrder.compact at pack
  rw [pack]
  unfold odd
  by_cases empty : x.skips = []
  · simp only [corrections, skipped, empty, List.flatMap_nil, List.nil_append, List.length_nil] at n k
    exact ⟨fun h => by omega, fun h => ⟨empty, by omega⟩⟩
  · have many : 0 < x.skips.length := List.length_pos_iff.mpr empty
    unfold skipped at k
    exact ⟨fun h => (empty h.1).elim, fun h => by omega⟩

attribute [local irreducible] TokenBuffer.value CorrectionString.word RefineWords.sign

theorem payload (z : Nat) (p : Bool) (bs : List Bool) :
    TokenBuffer.value 2 (RefineWords.sign z p (CorrectionString.word bs)) =
      ((16 * z + (bs.length + 1)) <<< 23) + (if p then 1 <<< bs.length else 0) +
        (CorrectionString.word bs).value := by
  have high : (p.toNat <<< bs.length) = (if p then 1 <<< bs.length else 0) := by
    cases p <;> simp [Nat.shiftLeft_eq]
  rw [RefineWords.signed _ _ (CorrectionString.value bs).1, CorrectionString.size, high]

theorem packed (small : zeros x.path < 16) (pack : RefinementOrder.compact x)
    (seen : steps x places entries) (short : ¬ odd places entries) :
    bytes x = [ordinary places entries x.positive (CorrectionString.word (bits x.path)).value] := by
  have together := (classifies small pack seen).mpr short
  obtain ⟨none, _⟩ := pack.mp together
  have n : entries = (bits x.path).length + 1 := by
    simpa [corrections, none] using seen.1
  have z : places - entries = zeros x.path := by
    simp [seen.2, skipped, none]
  rw [bytes, ops, none, List.map_nil, List.nil_append, together]
  have noBits : CorrectionString.tokens [] = [] := rfl
  simp only [RefineProgram.inputs, List.flatMap_cons, List.flatMap_nil, RefineOp.words,
    RefineOp.fieldWord, RefineOp.extra, ↓reduceIte, noBits, List.append_nil, List.map_singleton]
  rw [payload, ordinary, z, n, Nat.add_sub_cancel]
/-- info: 'Kotsubu.Spec.Jpeg.RefinementShort.classifies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms classifies

/-- info: 'Kotsubu.Spec.Jpeg.RefinementShort.payload' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms payload

/-- info: 'Kotsubu.Spec.Jpeg.RefinementShort.packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms packed

end Kotsubu.Spec.Jpeg.RefinementShort
