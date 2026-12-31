import Spec.JpegMeanBuffer
import Spec.JpegMeanGray

/-! # The gray DC positions returned by gray_means

There is one word for each real sample. Recover the previous
sample at the left edge by sign-extending the saved predictor.
Positions in the unused portion of a vector have no obligation. -/

namespace Kotsubu.Spec.Jpeg.MeanPlain
open SequentialBlock SequentialPredict SequentialStrip MeanBuffer

def bounded (r : Source) (x y n : Nat) :=
  ∀ i, i < n → range (r.levels y (x + i) 0)

def base (p : State) (r : Source) (x y i : Nat) :=
  if i = 0 then MeanAddress.half (p 0) else r.levels y (x + (i - 1)) 0

def wrote (p : State) (r : Source) (x y n : Nat) (tokens : List Nat) :=
  ∀ i, i < n →
    let current := r.levels y (x + i) 0
    let old := base p r x y i
    ∃ t, tokens[i]? = some t ∧ r.raw y (x + i) = [t] ∧
      (range old → range current → MeanField.Says 0 t (current - old))

variable {x y n i : Nat} {p : State} {r : Source} {tokens : List Nat}

theorem previous (old : within p) (r : Source) (x y i : Nat) :
    base p r x y i = MeanGray.prior p r x y i := by
  cases i with
  | zero => exact MeanAddress.kept old 0
  | succ i => simp [base, MeanGray.prior]

theorem earlier (old : within p) (room : bounded r x y n) (inside : i < n) :
    range (base p r x y i) := by
  unfold base
  split
  · rw [MeanAddress.kept old]
    exact old 0
  · exact room _ (by omega)

theorem all (old : within p) (room : bounded r x y n) (seen : wrote p r x y n tokens) :
    MeanGray.all p r x y n := by
  intro i inside
  obtain ⟨t, _, raw, says⟩ := seen i inside
  have valid := says (earlier old room inside) (room i inside)
  rw [previous old] at valid
  exact ⟨room i inside, t, raw, valid⟩

theorem links (seen : wrote p r x y n tokens) : linked (MeanGray.row r x y n) tokens := by
  intro i small
  rw [MeanGray.order, List.length_map, List.length_range] at small
  obtain ⟨t, here, raw, _⟩ := seen i small
  refine ⟨MeanGray.block r (x + i) y, t, ?_, here, raw⟩
  rw [MeanGray.order, List.getElem?_map, List.getElem?_range small]
  rfl

theorem physical (seen : wrote p r x y n tokens) :
    n ≤ tokens.length ∧ tokens.take n = (MeanGray.row r x y n).flatMap Block.raw := by
  have rel := links seen
  have result := And.intro (enough rel) (slice rel)
  simpa only [MeanGray.order, List.length_map, List.length_range] using result
/-- info: 'Kotsubu.Spec.Jpeg.MeanPlain.previous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms previous

/-- info: 'Kotsubu.Spec.Jpeg.MeanPlain.earlier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms earlier

/-- info: 'Kotsubu.Spec.Jpeg.MeanPlain.all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms all

/-- info: 'Kotsubu.Spec.Jpeg.MeanPlain.links' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms links

/-- info: 'Kotsubu.Spec.Jpeg.MeanPlain.physical' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms physical

end Kotsubu.Spec.Jpeg.MeanPlain
