import Spec.JpegRefinementContinue

/-! # Reading the forced end of a carried refinement run

The writer closes this run at the end of the scan or when
fewer than 32 squares remain in the counter. There are no
outstanding correction bits. One run word suffices whenever
the count is nonzero, including the largest allowed count. -/

namespace Kotsubu.Spec.Jpeg.RefinementClose
open RefinementCarried

def words (m : Nat) (old : List ACMany.Block) :=
  if old.isEmpty then [] else Events.run m old.length

def raw (n : Nat) := if n = 0 then [] else [ACRunUpdate.code 2 n]

variable {s : HeaderNames.Scan} {scan : Scan} {old : List ACMany.Block}
  {left right : List HeaderNames.Input}

theorem count (old : List ACMany.Block) :
    (raw old.length).length = if old.isEmpty then 0 else 1 := by
  cases old <;> simp [raw]

theorem equal (m : Nat) (held : carried scan old) (live : 0 < old.length) :
    words m old = ACManyEnd.words m old := by
  have no : old.isEmpty = false := by cases old <;> simp_all
  rw [words, no, ACManyEnd.words, ACTailWords.wanted, held.2, RefineEnd.words]
  simp [CorrectionString.tokens, CorrectionString.put]

attribute [local irreducible] Events.run ACRunUpdate.code ACManyEnd.words ACFinish.file

theorem value (mode : s.mode = 2) (short : old.length ≤ 32767) :
    (words s.mode old).map (TokenBuffer.value s.mode) = raw old.length := by
  rw [mode]
  cases old with
  | nil => rfl
  | cons x xs =>
    have pos : 0 < (x :: xs).length := Nat.succ_pos _
    rw [raw, ite_eq_right (Nat.ne_of_gt pos)]
    exact RefinementInterval.code ⟨pos, short⟩

theorem read (mode : s.mode = 2) (ac : ACBytes.later scan)
    (held : carried scan old) (short : old.length ≤ 32767)
    (header : SquareBytes.Tables s (left ++ words s.mode old ++ right))
    (early : Events.fits s.mode left) (late : Events.fits s.mode right)
    (w : Writer.Buffer) (clean : w.held.Clean ∧ w.held.size < 8)
    (tail : List UInt8) (back : List Bool) :
    let ws := words s.mode old
    let data := ACFinish.file s left right (raw old.length) w tail back
    let i := (w.bits .jpeg).length + (s.stream left).length
    (∀ j y, (raw old.length)[j]? = some y →
      PhysicalWords.atWord s (left ++ ws ++ right) (left.length + j) y) ∧
    ACManyBytes.received s scan data old i =
      .ok (old.map (ACMany.updated scan), i + (s.stream ws).length, 0) := by
  have fits : Events.fits s.mode (words s.mode old) := by
    cases old with
    | nil => simp [words, Events.fits]
    | cons x xs => exact Events.run_fits (.inr mode) (Nat.succ_pos _) short
  have all := Events.append (Events.append early fits) late
  have same := value mode short
  refine ⟨fun j y h => ((PhysicalWords.all header all same).2 j y h).2, ?_⟩
  obtain ⟨known, _, got, feed⟩ := SquareBytes.bits header all w clean tail back
  dsimp only [ACManyBytes.received]
  rw [ACFinish.same same left right w tail back, got, Writer.read_bind]
  obtain ⟨order, first, high, prog⟩ := ac
  cases old with
  | nil => rfl
  | cons x xs =>
    have eq := equal s.mode held (Nat.succ_pos _)
    rw [eq] at known feed ⊢
    exact ACManyEnd.squares first (by omega) order.2.1 prog (held.1.1 x xs rfl)
      held.1.2 short known feed
/-- info: 'Kotsubu.Spec.Jpeg.RefinementClose.count' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms count

/-- info: 'Kotsubu.Spec.Jpeg.RefinementClose.equal' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms equal

/-- info: 'Kotsubu.Spec.Jpeg.RefinementClose.value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms value

/-- info: 'Kotsubu.Spec.Jpeg.RefinementClose.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms read

end Kotsubu.Spec.Jpeg.RefinementClose
