import Spec.JpegRefinementShort
import Spec.JpegACRebuild

/-! # The symbols and plain words of a long refinement sign

Each NEW_SECTION starts with a symbol. The following raw words
come from the last-bit string between the selected entries.
The final section has the sign in bit zero and the number of
zeros left after all the complete runs in its upper nibble. -/

namespace Kotsubu.Spec.Jpeg.RefinementLong
open Refine RefinementSlots RefinementShort

def signed (z width : Nat) (p : Bool) :=
  ((16 * z + width) <<< 23) ||| p.toNat

def symbol (gap part : Nat) (positive : Bool) :=
  if part < gap / 16 then 240 <<< 23
  else signed (gap % 16) 1 positive

def segment (firstWord : Nat) (path : Path) (ws : List Nat) :=
  ∃ t string first stop, ACRebuild.source t string first stop (bits path) ∧
    ws = firstWord :: ACRebuild.physical t first stop

inductive ListOf (gap : Nat) (positive : Bool) (final : Path) :
    Nat → List Path → List Nat → Prop where
  | sign {i ws} (last : i = gap / 16)
      (checked : segment (symbol gap i positive) final ws) :
      ListOf gap positive final i [] ws
  | skip {i path rest xs ys} (more : i < gap / 16)
      (checked : segment (symbol gap i positive) path xs)
      (next : ListOf gap positive final (i + 1) rest ys) :
      ListOf gap positive final i (path :: rest) (xs ++ ys)

variable {gap i : Nat} {path final : Path} {ps : List Path} {p : Bool} {ws : List Nat}

theorem words {a : Nat} (seen : segment a path ws) :
    ws = a :: ACCorrections.raw (bits path) := by
  obtain ⟨t, string, first, stop, got, rfl⟩ := seen
  rw [(ACRebuild.part got).1]

theorem skip (more : i < gap / 16) (seen : segment (symbol gap i p) path ws) :
    ws = (RefineOp.words ⟨path, .skip⟩).map (TokenBuffer.value 2) := by
  rw [words seen, symbol, ite_eq_left more]
  exact congrArg (· :: ACCorrections.raw (bits path)) RefineStep.skipValue.symm

theorem value (z : Nat) (p : Bool) :
    TokenBuffer.value 2 (RefineWords.sign z p (CorrectionString.word [])) =
      signed z 1 p := by
  unfold signed
  have room : p.toNat < 2 ^ 23 := by cases p <;> decide
  have unit : (if p then 1 <<< ([] : List Bool).length else 0) = p.toNat := by cases p <;> rfl
  have empty : (CorrectionString.word []).value = 0 := rfl
  rw [payload, unit, empty, Nat.add_zero, List.length_nil,
    Nat.shiftLeft_add_eq_or_of_lt room (16 * z + (0 + 1))]

theorem single (path : Path) (p : Bool) :
    (RefineOp.words ⟨path, .fresh p false⟩).map (TokenBuffer.value 2) =
      signed (zeros path) 1 p :: ACCorrections.raw (bits path) :=
  congrArg (· :: ACCorrections.raw (bits path)) (value _ p)

attribute [local irreducible] signed RefineOp.words

theorem last (endAt : i = gap / 16) (left : gap % 16 = zeros path)
    (seen : segment (symbol gap i p) path ws) :
    ws = (RefineOp.words ⟨path, .fresh p false⟩).map (TokenBuffer.value 2) := by
  rw [single, words seen, symbol, ite_eq_right (by omega), left]

theorem size (given : ListOf gap p final i ps ws) : i + ps.length = gap / 16 := by
  induction given with
  | sign last _ => exact last
  | skip _ _ _ ih => rw [List.length_cons]; omega

theorem list (given : ListOf gap p final i ps ws) (left : gap % 16 = zeros final) :
    ws = bytes ⟨ps, final, p, false⟩ := by
  induction given with
  | sign lastPart checked =>
    rw [last lastPart left checked]
    simp [bytes, ops, RefineProgram.inputs]
  | @skip i path rest xs ys more checked next ih =>
    rw [skip more checked, ih]
    simp [bytes, ops, RefineProgram.inputs, List.map_append]

theorem joined {x : Sign} (small : zeros x.path < 16) (marked : x.together = false)
    (checked : ListOf (skipped x) x.positive x.path 0 x.skips ws) :
    ws = bytes x := by
  have left : skipped x % 16 = zeros x.path := by unfold skipped; omega
  rw [list checked left, ← marked]
/-- info: 'Kotsubu.Spec.Jpeg.RefinementLong.words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms words

/-- info: 'Kotsubu.Spec.Jpeg.RefinementLong.skip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms skip

/-- info: 'Kotsubu.Spec.Jpeg.RefinementLong.value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms value

/-- info: 'Kotsubu.Spec.Jpeg.RefinementLong.single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms single

/-- info: 'Kotsubu.Spec.Jpeg.RefinementLong.last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms last

/-- info: 'Kotsubu.Spec.Jpeg.RefinementLong.size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms size

/-- info: 'Kotsubu.Spec.Jpeg.RefinementLong.list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms list

/-- info: 'Kotsubu.Spec.Jpeg.RefinementLong.joined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms joined

end Kotsubu.Spec.Jpeg.RefinementLong
