import Spec.JpegBudget

/-! # A check on the visible samples alone

Take zero for the error outside a partial square. The sum of the
squared errors, weighted by opacity squared, suffices for all three
tests if it fits the same weighted sum of squared allowances. This
allows an individual pixel to exceed its allowance. There is no need
to choose waves or to know what the file stores past the edge. -/

namespace Kotsubu.Spec.JpegWritten

open JpegPushed JpegSquares Loss

variable {p : Loss.Plane} {quality x y : Nat}

def wanted (p : Loss.Plane) (x y i : Nat) : Rat :=
  opacity p x y i * (p.want.nearest (x + i % 8) (y + i / 8) - 128)

def shownError (p : Loss.Plane) (x y i : Nat) : Rat :=
  opacity p x y i * (p.got.at (x + i % 8) (y + i / 8) - p.want.at (x + i % 8) (y + i / 8))

def Small (p : Loss.Plane) (quality x y : Nat) : Prop :=
  visibleSquares p x y (shownError p x y) ≤
    allowance quality ^ 2 * visibleSquares p x y (opacity p x y)

def Plain (p : Loss.Plane) (x y : Nat) : Prop :=
  ∀ i, i < 64 → inside p x y i →
    p.uneven.at (x + i % 8) (y + i / 8) = 0 ∧ opacity p x y i ^ 2 ≤ 1

theorem Plain.reads (plain : Plain p x y) :
    Reads p x y (wanted p x y) (shownError p x y) :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun i hi on => (plain i hi on).1⟩

private theorem filtered (l : List Nat) (f : Nat → Bool) (g : Nat → Rat) :
    total (l.map fun i => if f i then g i else 0) = total ((l.filter f).map g) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    cases h : f i <;> simp only [List.filter_cons, h, Bool.false_eq_true, ↓reduceIte,
      List.map_cons, total_cons, ih, Rat.zero_add]

theorem no_hidden_cost (e : Nat → Rat) :
    let r := residual p x y e (fun _ => 0)
    along 64 r r = visibleSquares p x y e := by
  dsimp only
  unfold along visibleSquares visible
  rw [Array.toList_filter, Array.toList_range, ← filtered]
  apply congrArg total
  apply List.map_congr_left
  intro i _
  dsimp only [residual]
  split <;> grind

private theorem count (l : List Nat) :
    total (l.map fun _ => (1 : Rat)) = l.length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons, total_cons, ih, List.length_cons, Rat.natCast_add, Rat.add_comm]
    rfl

theorem Plain.weight (plain : Plain p x y) :
    visibleSquares p x y (opacity p x y) ≤ (visible p x y).size := by
  rw [← Array.length_toList, ← count]
  apply total_le
  intro i hi
  have h : i < 64 ∧ inside p x y i := by simpa [visible] using hi
  exact (plain i h.1 h.2).2

theorem Small.budget (small : Small p quality x y) :
    Budget p quality x y (wanted p x y) (shownError p x y) := by
  have positive : 0 ≤ roundingSquares quality p.color (wanted p x y) := by
    rw [← total_zero (List.range 64)]
    apply total_le
    intro k _
    exact square_positive _
  unfold Budget
  exact Rat.le_trans small (by grind)

/-- A hidden sample can be omitted from the witness array when its
    prescribed error is zero. The array is ignored on visible pixels. -/
theorem empty_behind (p : Loss.Plane) (quality x y : Nat) (e : Nat → Rat) :
    p.square quality x y #[] =
      p.square quality x y (samplesOf (fillCut p x y e (fun _ => 0))) := by
  let seen := samplesOf (opacity p x y)
  let errors := fun (behind : Array Rat) => samplesOf fun i => if inside p x y i then
    seen[i]! * (p.got.at (x + i % 8) (y + i / 8) - p.want.at (x + i % 8) (y + i / 8))
    else behind.getD i 0
  have same : errors #[] = errors (samplesOf (fillCut p x y e (fun _ => 0))) := by
    apply same_samples
    intro i hi
    split
    · rfl
    · rename_i out
      simp [samplesOf, fillCut, out, Array.getD_eq_getD_getElem?, hi]
  unfold Loss.Plane.square samplesOf
  dsimp only
  unfold errors seen samplesOf inside opacity at same
  rw [same]

theorem Small.passes (small : Small p quality x y) (plain : Plain p x y) :
    Passes (p.square quality x y #[]) := by
  rw [empty_behind p quality x y (shownError p x y)]
  apply plain.reads.cut_small (free_zero _ _ _)
  rw [no_hidden_cost, Rat.mul_comm ((visible p x y).size : Rat)]
  exact Rat.le_trans small (Rat.mul_le_mul_of_nonneg_left plain.weight (square_positive _))

theorem visible_picture {w h : Nat} {planes : Way → List Loss.Plane} {choice : Choice}
    (check : AtSquares w h planes choice.ways fun plane _ x y =>
      Plain plane x y ∧ Small plane quality x y) :
    holds w h quality planes { choice with behind := fun _ _ _ => #[] } = true := by
  apply holds_at
  intro part which column row plane i member side k place x y width height
  obtain ⟨plain, small⟩ := check part which plane i member k place width height
  exact ⟨small.passes plain, _, _, plain.reads, small.budget⟩

/-- Width and height of both grids, including the last chroma sample
    when a shared grid is only half as wide and high. -/
def Layout (w h : Nat) (v : Values) : Prop :=
  (v.y.w, v.y.h) = (w, h) ∧
    (v.tints.w, v.tints.h) = if v.shared then ((w + 1) / 2, (h + 1) / 2) else (w, h)

theorem Layout.means {w h : Nat} {file shown : Values} (size : Layout w h file)
    (cut : file.means shown true = true) : Layout w h shown := by
  simp only [Values.means, Grid.both, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at cut
  rcases cut with ⟨⟨same, ⟨a, b⟩, _⟩, ⟨c, d⟩, _⟩
  unfold Layout
  rw [← a, ← b, ← c, ← d, ← same]
  exact size

private theorem same_screen (screen : Grid Light) :
    screen.both (fun a b => a = b) screen = true := by
  simp only [Grid.both, beq_self_eq_true, Bool.true_and]
  apply Array.all_eq_true_iff_forall_mem.mpr
  intro pair member
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp member
  simp only [Array.getElem_zip, decide_true]

private theorem still {r : Reference} {v : Values} {way : Way} {i : Nat}
    (hp : (p, i) ∈ (planesFor r v way).zipIdx) (u t : Nat) :
    p.uneven.at u t = 0 := by
  have member := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hp)
  cases way <;> simp only [planesFor, List.mem_cons, List.not_mem_nil, or_false] at member <;>
    rcases member with rfl | rfl | rfl <;> rfl

-- Compare the file and its interpretation before evaluating a whole picture.
attribute [local irreducible] Loss.holds planesFor Values.screen

/-- A direct sufficient condition for the still JPEG verdict. The file
    may clip the samples of the plane to zero and 255. The numerical
    check sees only the selected color grid and the visible pixels. -/
theorem file_right {source : Source} {file shown : Values} {ways : Grid Way} {tie : Tie}
    (layout : Layout source.levels.w source.levels.h file)
    (cut : file.means shown true = true)
    (chroma : (shown.shared || ways.values.all (· = .own)) = true)
    (check : AtSquares source.levels.w source.levels.h (planesFor (source.reference tie) shown) ways
      fun plane _ x y => (∀ i, i < 64 → inside plane x y i → opacity plane x y i ^ 2 ≤ 1) ∧
        Small plane quality x y) :
    rightFor source quality file true { ways, tie, meant := some shown } = true := by
  let choice : Choice := { ways, tie, meant := some shown }
  have visible : holds source.levels.w source.levels.h quality
      (planesFor (source.reference tie) shown) choice = true := by
    apply visible_picture (choice := choice)
    intro part which column row plane i member side k place x y width height
    obtain ⟨weight, small⟩ := check part which plane i member k place width height
    exact ⟨fun j hj on => ⟨still member _ _, weight j hj on⟩, small⟩
  have other := layout.means cut
  unfold rightFor
  dsimp only [Option.getD]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨layout, other⟩, other⟩, cut⟩, same_screen _⟩, chroma⟩, visible⟩

/-- info: 'Kotsubu.Spec.JpegWritten.file_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms file_right

end Kotsubu.Spec.JpegWritten
