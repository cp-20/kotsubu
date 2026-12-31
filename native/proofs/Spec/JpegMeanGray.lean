import Spec.JpegMeanList
import Spec.JpegSequentialStrip

/-! # DC-only rows of a gray image

The row can begin in the middle of the array. The predictor at
each place is the last real mean of the preceding prefix, and
the other predictors never change, even for a short vector. -/

namespace Kotsubu.Spec.Jpeg.MeanGray
open SequentialPredict SequentialStrip MeanList

def block (r : Source) (x y : Nat) : Block := ⟨0, r.levels y x, r.raw y x⟩

def row (r : Source) (x y : Nat) : Nat → List Block
  | 0 => []
  | n + 1 => row r x y n ++ [block r (x + n) y]

def prior (p : State) (r : Source) (x y n : Nat) :=
  if n = 0 then p 0 else r.levels y (x + n - 1) 0

def all (p : State) (r : Source) (x y n : Nat) :=
  ∀ i, i < n →
    let now := r.levels y (x + i) 0
    SequentialBlock.range now ∧ ∃ t, r.raw y (x + i) = [t] ∧
      MeanField.Says 0 t (now - prior p r x y i)

variable {p : State} {r : Source} {x y n : Nat} {s : HeaderNames.Scan}

theorem order (r : Source) (x y n : Nat) :
    row r x y n = (List.range n).map fun i => block r (x + i) y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [row, ih, List.range_succ, List.map_append, List.map_singleton]

theorem brightness (p : State) (r : Source) (x y n : Nat) :
    last p (row r x y n) 0 = prior p r x y n := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [row, SequentialPredict.carried]
    change r.levels y (x + n) 0 = _
    rw [prior, ite_eq_right (by omega), show x + n.succ - 1 = x + n from by omega]

theorem color (p : State) (r : Source) (x y n c : Nat) (other : c ≠ 0) :
    last p (row r x y n) c = p c := by
  apply initial
  rw [order]
  intro b inside
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp inside
  exact Ne.symm other

theorem agrees (seen : all p r x y n) : checked p (row r x y n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [row, MeanList.both, checked, checked, and_true]
    refine ⟨ih (fun i h => seen i (by omega)), ?_⟩
    dsimp only [recorded, block]
    rw [brightness]
    exact seen n (by omega)

theorem issued (mode : s.mode = 0) (old : within p) (seen : all p r x y n) :
    let xs := row r x y n
    (stream p xs).map (TokenBuffer.value s.mode) = xs.flatMap Block.raw ∧
    (xs.flatMap Block.raw).length = n ∧
    last p xs 0 = prior p r x y n ∧ last p xs 1 = p 1 ∧ last p xs 2 = p 2 := by
  obtain ⟨same, num⟩ := emitted mode old (agrees seen)
  have count : (row r x y n).length = n := by rw [order, List.length_map, List.length_range]
  rw [count] at num
  exact ⟨same, num, brightness _ _ _ _ _, color _ _ _ _ _ 1 (by decide), color _ _ _ _ _ 2 (by decide)⟩
/-- info: 'Kotsubu.Spec.Jpeg.MeanGray.order' depends on axioms: [propext] -/
#guard_msgs in #print axioms order

/-- info: 'Kotsubu.Spec.Jpeg.MeanGray.brightness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms brightness

/-- info: 'Kotsubu.Spec.Jpeg.MeanGray.color' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms color

/-- info: 'Kotsubu.Spec.Jpeg.MeanGray.agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms agrees

/-- info: 'Kotsubu.Spec.Jpeg.MeanGray.issued' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms issued

end Kotsubu.Spec.Jpeg.MeanGray
