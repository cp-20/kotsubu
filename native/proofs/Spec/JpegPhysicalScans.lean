import Spec.JpegInitialGroups
import Spec.JpegRefinementCounted
import Spec.JpegMeanArrays

/-! # One lookup theorem for the four JPEG writer modes

The physical words come from the actual block lists, groups
or refinement calls. The intended inputs come from the source
coefficients and carried state. Only the measured integer
histogram and kind enumeration are shared between the modes.
No assumption on the later code assignment is used here. -/

namespace Kotsubu.Spec.Jpeg.PhysicalScans
open SequentialPredict PhysicalValues

inductive Observed (s : HeaderNames.Scan) : List Nat → List HeaderNames.Input → Prop where
  | means {p : State} {bs : List Block} (mode : s.mode = 0)
      (old : within p) (seen : MeanList.checked p bs) :
      Observed s (bs.flatMap Block.raw) (MeanList.stream p bs)
  | initial {scan : Scan} {gs : List InitialGroups.Group} (mode : s.mode = 1)
      (seen : InitialGroups.Seen scan gs) :
      Observed s (gs.flatMap InitialGroups.raw) (gs.flatMap (InitialGroups.fields s scan))
  | refinement {scan : Scan} {cs : List RefinementStored.Call} (mode : s.mode = 2)
      (ac : ACBytes.later scan) (seen : RefinementCalls.observed scan 0 cs) :
      Observed s (RefinementCalls.actual scan 0 cs) (RefinementCounted.intended s scan cs)
  | sequential {p : State} {bs : List Block} (mode : s.mode = 3)
      (old : within p) (seen : follows p bs) :
      Observed s (bs.flatMap Block.raw) (inputs s.mode p bs)

variable {s : HeaderNames.Scan} {ws : List Nat} {xs : List HeaderNames.Input} {i x j : Nat}

theorem index (counts : PhysicalCounts.Measured s ws) (seen : Observed s ws xs) :
    Indexed s ws xs := by
  cases seen with
  | means mode old seen =>
    exact ⟨counts, MeanList.clean mode old seen, (MeanList.emitted mode old seen).1.symm⟩
  | initial mode seen => exact InitialGroups.directory mode seen counts
  | refinement mode ac seen =>
    obtain ⟨same, good⟩ := RefinementCounted.issued ⟨mode, ac, seen, counts⟩
    exact ⟨counts, good, same⟩
  | sequential mode old seen =>
    exact ⟨counts, fits mode old seen, (SequentialPredict.raw mode seen).symm⟩

theorem tables (counts : PhysicalCounts.Measured s ws) (seen : Observed s ws xs)
    (built : Construction.passes s) : SquareBytes.Tables s xs :=
  PhysicalCounts.header counts built (index counts seen).fit (index counts seen).same

theorem unique (counts : PhysicalCounts.Measured s ws) (seen : Observed s ws xs)
    (here : ws[i]? = some x) :
    ∃ j, points s x j ∧ xs[i]? = some (unpack s x j) ∧ ∀ k, points s x k → k = j :=
  PhysicalValues.unique (index counts seen) here

theorem needed (counts : PhysicalCounts.Measured s ws) (seen : Observed s ws xs)
    (inside : j < s.n) :
    ∃ i x : Nat, ws[i]? = some x ∧ points s x j ∧ xs[i]? = some (unpack s x j) :=
  PhysicalValues.every (index counts seen) inside

theorem recovered (counts : PhysicalCounts.Measured s ws) (seen : Observed s ws xs) :
    PhysicalLookup.recover s ws = xs.map some :=
  PhysicalLookup.all (index counts seen)

theorem same (counts : PhysicalCounts.Measured s ws) {ys : List HeaderNames.Input}
    (first : Observed s ws xs) (second : Observed s ws ys) : xs = ys :=
  PhysicalLookup.unique (index counts first) (index counts second)
/-- info: 'Kotsubu.Spec.Jpeg.PhysicalScans.index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms index

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalScans.tables' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tables

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalScans.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms unique

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalScans.needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms needed

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalScans.recovered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms recovered

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalScans.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms same

end Kotsubu.Spec.Jpeg.PhysicalScans
