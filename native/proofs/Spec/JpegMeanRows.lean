import Spec.JpegMeanChunk
import Spec.JpegMeanGray

/-! # All rows of a progressive DC scan

Split the reader's linear list at the start of each row. For
color every row contains the groups emitted by the writer. For
gray there is just one square per column. In both cases a row
starts with the predictors left by the entire preceding prefix. -/

namespace Kotsubu.Spec.Jpeg.MeanRows
open SequentialPredict SequentialStrip MeanList

def color (r : Source) (per w h : Nat) := (places w h).flatMap (emit r per w)

def colored (p : State) (r : Source) (per w h : Nat) :=
  ∀ y, y < h → MeanChunk.all (last p (color r per w y)) r per w 0 y w

def plain (p : State) (r : Source) (w h : Nat) :=
  ∀ y, y < h → MeanGray.all (last p (SequentialFile.plain r w y)) r 0 y w

variable {r : Source} {p : State} {per w h : Nat}

theorem add (w y : Nat) :
    places w (y + 1) = places w y ++ (List.range w).map (fun x => (x, y)) := by
  rw [places, Nat.mul_succ, List.range_add, List.map_append, List.map_map]
  refine congrArg ((places w y) ++ ·) (List.map_congr_left fun x inside => ?_)
  have col := List.mem_range.mp inside
  dsimp only [Function.comp]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt col, Nat.mul_add_div (by omega),
    Nat.div_eq_of_lt col, Nat.add_zero]

theorem groups (r : Source) (per w y : Nat) :
    color r per w (y + 1) = color r per w y ++ MeanChunk.row r per w 0 y w := by
  rw [color, add, List.flatMap_append, List.flatMap_map, MeanChunk.order]
  simp only [color, Nat.zero_add]

theorem squares (r : Source) (w y : Nat) :
    SequentialFile.plain r w (y + 1) =
      SequentialFile.plain r w y ++ MeanGray.row r 0 y w := by
  rw [SequentialFile.plain, add, List.map_append, List.map_map, MeanGray.order]
  simp only [SequentialFile.plain, MeanGray.block, Nat.zero_add]
  rfl

theorem enough (r : Source) (per w h : Nat) :
    (color r per w h).length = w * h * (per * per + 2) := by
  induction h with
  | zero => simp [color, places]
  | succ y ih => rw [groups, List.length_append, ih, MeanChunk.count, Nat.mul_succ w y, Nat.add_mul]

theorem count (r : Source) (w h : Nat) :
    (SequentialFile.plain r w h).length = w * h := by
  simp [SequentialFile.plain, places]

theorem checkColor (size : per = 1 ∨ per = 2) (seen : colored p r per w h) :
    checked p (color r per w h) := by
  induction h with
  | zero => trivial
  | succ y ih =>
    rw [groups, MeanList.both]
    exact ⟨ih (fun j hj => seen j (by omega)), MeanChunk.agrees size (by omega) (seen y (by omega))⟩

theorem checkGray (seen : plain p r w h) :
    checked p (SequentialFile.plain r w h) := by
  induction h with
  | zero => trivial
  | succ y ih =>
    rw [squares, MeanList.both]
    exact ⟨ih (fun j hj => seen j (by omega)), MeanGray.agrees (seen y (by omega))⟩
/-- info: 'Kotsubu.Spec.Jpeg.MeanRows.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms add

/-- info: 'Kotsubu.Spec.Jpeg.MeanRows.groups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms groups

/-- info: 'Kotsubu.Spec.Jpeg.MeanRows.squares' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms squares

/-- info: 'Kotsubu.Spec.Jpeg.MeanRows.enough' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms enough

/-- info: 'Kotsubu.Spec.Jpeg.MeanRows.count' depends on axioms: [propext] -/
#guard_msgs in #print axioms count

/-- info: 'Kotsubu.Spec.Jpeg.MeanRows.checkColor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkColor

/-- info: 'Kotsubu.Spec.Jpeg.MeanRows.checkGray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkGray

end Kotsubu.Spec.Jpeg.MeanRows
