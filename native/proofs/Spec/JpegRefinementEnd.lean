import Spec.JpegACTarget

/-! # An explicit end before the last correction words

At a chunk boundary the writer can send a run word even for a
single square and a short tail. The alternative has the same
positions, remaining run and final coefficients. Its bit cost
is computed from the actual run and correction words. -/

namespace Kotsubu.Spec.Jpeg.RefinementEnd
open Refine LaterBand ACLayout ACSource

def ending (blocks : Nat) (tail : Path) : RefineEnd.Kind :=
  if tail.isEmpty then .covered else .run blocks

def finish (blocks : Nat) (p : Plan) : Plan := { p with endKind := ending blocks p.tail }

def layout (scan : Scan) (q : Nat → Int) (blocks : Nat) :=
  finish blocks (ACTarget.layout scan q blocks)

variable {scan : Scan} {blocks : Nat} {xs : Nat → ACChange.Cell} {k r : Nat} {p : Plan}

theorem closeRun (count : 0 < blocks ∧ blocks ≤ 32767)
    (known : Fits scan xs k r p) (none : r = 0) :
    Fits scan xs k r (finish blocks p) := by
  induction known with
  | @endAt k pending e path gap last _ =>
    apply Fits.endAt gap last
    cases path with
    | nil =>
      simp only [List.length_nil, Nat.add_zero] at last
      exact (show scan.last < k ∨ 0 < pending from .inl (by omega))
    | cons v path =>
      rw [List.length_cons] at last
      exact (show k ≤ scan.last ∧ pending = 0 ∧ 0 < blocks ∧ blocks ≤ 32767 from
        ⟨by omega, none, count⟩)
  | @more k op p first _ ih => exact Fits.more first (ih rfl)

theorem fits (q : Nat → Int) (order : scan.first ≤ scan.last)
    (count : 0 < blocks ∧ blocks ≤ 32767) :
    Fits scan (cells scan q) scan.first 0 (layout scan q blocks) :=
  closeRun count (ACChoose.complete order count) rfl

theorem valid (s : HeaderNames.Scan) (q : Nat → Int) (bit : Nat)
    (order : ACTarget.band scan) (count : 0 < blocks ∧ blocks ≤ 32767) :
    allowed s scan (initial scan q bit) (layout scan q blocks) ∧
    ACState.Through scan.low (cells scan q) (result s scan (initial scan q bit) (layout scan q blocks)) :=
  followsPlan s (legal scan q) (ACSource.start scan q bit) order.2.1 order.2.2 (fits q order.1 count)

theorem ends (blocks : Nat) (p : Plan) {c : Cursor} (zero : c.ends = 0) :
    RefineEnd.ends c (finish blocks p).endKind - 1 = ACRun.pending blocks p := by
  unfold finish ending ACRun.pending
  split <;> simp [RefineEnd.ends, zero]

def expected (s : HeaderNames.Scan) (scan : Scan) (q : Nat → Int) (blocks bit : Nat) : Cursor :=
  ⟨bit + (s.stream (words s.mode (layout scan q blocks))).length,
    ACRun.pending blocks (ACTarget.layout scan q blocks), scan.last + 1, array scan q scan.low⟩

theorem square (s : HeaderNames.Scan) (q : Nat → Int) (bit : Nat)
    (order : ACTarget.band scan) (count : 0 < blocks ∧ blocks ≤ 32767) :
    result s scan (initial scan q bit) (layout scan q blocks) = expected s scan q blocks bit := by
  obtain ⟨ok, held⟩ := valid s q bit order count
  obtain ⟨_, _, run, _⟩ := RefineProgram.limits ok.2.2.1 ok.1
  have done := finished held rfl
  have rest := ends blocks (ACTarget.layout scan q blocks) run
  change (result s scan (initial scan q bit) (layout scan q blocks)).ends = _ at rest
  unfold expected
  rw [← rest, ← done]
  rfl
/-- info: 'Kotsubu.Spec.Jpeg.RefinementEnd.closeRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms closeRun

/-- info: 'Kotsubu.Spec.Jpeg.RefinementEnd.fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fits

/-- info: 'Kotsubu.Spec.Jpeg.RefinementEnd.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms valid

/-- info: 'Kotsubu.Spec.Jpeg.RefinementEnd.ends' depends on axioms: [propext] -/
#guard_msgs in #print axioms ends

/-- info: 'Kotsubu.Spec.Jpeg.RefinementEnd.square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms square

end Kotsubu.Spec.Jpeg.RefinementEnd
