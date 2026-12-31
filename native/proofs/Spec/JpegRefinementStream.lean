import Spec.JpegRefinementAdjacent

/-! # One marked or ordinary refinement end through the reader

Use a single statement for both kinds of ending between adjacent
signed squares. Every output word has its table entry. The bit
cursor reflects the selected encoding, the levels agree and no
pending run reaches the next square. -/

namespace Kotsubu.Spec.Jpeg.RefinementStream
open LaterBand RefinementAdjacent RefinementSlots RefinementRead

def plan (scan : Scan) (q : Nat → Int) (marked : Bool) :=
  choose marked (ACTarget.layout scan q 1)

def final (s : HeaderNames.Scan) (scan : Scan) (q : Nat → Int) (marked : Bool) (bit : Nat) : Cursor :=
  ⟨bit + (s.stream (words s.mode (plan scan q marked))).length,
    0, scan.last + 1, ACSource.array scan q scan.low⟩

variable {s : HeaderNames.Scan} {scan : Scan} {q : Nat → Int} {marked : Bool}
  {d : RefinementNotice.Batch} {v : ACRunUpdate.Cell} {b : RefinementInterval.Bits}
  {left right : List HeaderNames.Input} {raw : List Nat}

attribute [local irreducible] ACSource.array LaterBand.result

theorem correct (s : HeaderNames.Scan) (order : ACTarget.band scan) (q : Nat → Int)
    (marked : Bool) (bit : Nat) :
    allowed s scan (ACSource.initial scan q bit) (plan scan q marked) ∧
      result s scan (ACSource.initial scan q bit) (plan scan q marked) = final s scan q marked bit := by
  have single : 0 < (1 : Nat) ∧ 1 ≤ 32767 := by decide
  have zero : ACRun.pending 1 (ACTarget.layout scan q 1) = 0 := by simp [ACRun.pending]
  cases marked with
  | false =>
    refine ⟨(ACTarget.valid s q bit order single).1, ?_⟩
    have got := ACTarget.restored s q bit order single
    rw [ACTarget.expected, zero] at got
    exact got
  | true =>
    refine ⟨(RefinementEnd.valid s q bit order single).1, ?_⟩
    have got := RefinementEnd.square s q bit order single
    rw [RefinementEnd.expected, zero] at got
    exact got

def returned (s : HeaderNames.Scan) (scan : Scan) (q : Nat → Int) (marked : Bool)
    (left right : List HeaderNames.Input) (raw : List Nat) :=
  let xs := words s.mode (plan scan q marked)
  (∀ i x, raw[i]? = some x → PhysicalWords.atWord s (left ++ xs ++ right) (left.length + i) x) ∧
  ∀ previous, ∀ w : Writer.Buffer, w.held.Clean ∧ w.held.size < 8 → ∀ tail back,
    let bit := (w.bits .jpeg).length + (s.stream left).length
    ACBytes.read s scan q bit previous (ACFinish.file s left right raw w tail back) =
      .ok (final s scan q marked bit)

attribute [local irreducible] ACBytes.read ACFinish.file SquareBytes.file final plan

theorem read (mode : s.mode = 2) (ac : ACBytes.later scan)
    (header : SquareBytes.Tables s (left ++ words s.mode (plan scan q marked) ++ right))
    (before : Events.fits s.mode left) (after : Events.fits s.mode right)
    (seen : (words 2 (plan scan q marked)).map (TokenBuffer.value 2) = raw) :
    returned s scan q marked left right raw := by
  obtain ⟨order, first, high, prog⟩ := ac
  have same : (words s.mode (plan scan q marked)).map (TokenBuffer.value s.mode) = raw := by
    rw [mode, seen]
  have all := Events.append (Events.append before (encoded (correct s order q marked 0).1 mode)) after
  refine ⟨fun i x h => ((PhysicalWords.all header all same).2 i x h).2, ?_⟩
  intro previous w clean tail back
  let bit := (w.bits .jpeg).length + (s.stream left).length
  obtain ⟨good, endAt⟩ := correct s order q marked bit
  have got := LaterBand.bytes good mode first (by omega) order.2.1 prog previous header
    before after w clean rfl tail back
  rw [endAt] at got
  have hit : ACBytes.read s scan q bit previous
      (SquareBytes.file s (left ++ words s.mode (plan scan q marked) ++ right) w tail back) =
      .ok (final s scan q marked bit) := by
    unfold ACBytes.read
    exact got
  dsimp only
  rw [ACFinish.same same left right w tail back, hit]

theorem square (mode : s.mode = 2) (ac : ACBytes.later scan)
    (seen : attached d v b (ACTarget.layout scan q 1))
    (header : SquareBytes.Tables s (left ++ words s.mode (plan scan q v.odd) ++ right))
    (before : Events.fits s.mode left) (after : Events.fits s.mode right) :
    let n := RefinementOrder.count (ACSource.cells scan q) scan.first (scan.last + 1 - scan.first)
    ∃ ys : List Sign, ys.length = n ∧ (∀ y ∈ ys, proper y) ∧
      ∀ raw, Written ys raw →
        returned s scan q v.odd left right (raw ++ RefinementNotice.output d v b) := by
  obtain ⟨ys, count, fine, wrote⟩ := RefinementAdjacent.square ac seen
  refine ⟨ys, count, fine, ?_⟩
  intro raw given
  apply read mode ac header before after
  rw [plan, wrote raw given]
/-- info: 'Kotsubu.Spec.Jpeg.RefinementStream.correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms correct

/-- info: 'Kotsubu.Spec.Jpeg.RefinementStream.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms read

/-- info: 'Kotsubu.Spec.Jpeg.RefinementStream.square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms square

end Kotsubu.Spec.Jpeg.RefinementStream
