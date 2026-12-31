import Spec.JpegMeanOrder

/-! # Consecutive color MCUs in one row

The starting column can be nonzero. Every lookup uses an item
number within its own group. Only the first group depends on
the incoming predictors. An incomplete final vector contributes
no additional groups or tokens. -/

namespace Kotsubu.Spec.Jpeg.MeanChunk
open SequentialPredict SequentialOrder SequentialStrip MeanList MeanOrder

def row (r : Source) (per w x y : Nat) : Nat → List Block
  | 0 => []
  | n + 1 => row r per w x y n ++ emit r per w (x + n, y)

def before (p : State) (r : Source) (per w x y n : Nat) : State :=
  fun c => if n = 0 then p c else MeanOrder.after r per w (x + n - 1) y c

def all (p : State) (r : Source) (per w x y n : Nat) :=
  ∀ j, j < n → ∀ i, i < per * per + 2 →
    field (before p r per w x y j) r per w (x + j) y i

variable {per x y w n c : Nat} {r : Source} {p : State} {s : HeaderNames.Scan}

theorem order (r : Source) (per w x y n : Nat) :
    row r per w x y n = (List.range n).flatMap fun j => emit r per w (x + j, y) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [row, ih, List.range_succ, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]

theorem count (r : Source) (per w x y n : Nat) :
    (row r per w x y n).length = n * (per * per + 2) := by
  induction n with
  | zero => simp [row]
  | succ n ih =>
    rw [row, List.length_append, ih, emit, List.length_map, List.length_range, Nat.succ_mul]

theorem carried (p : State) (r : Source) (size : per = 1 ∨ per = 2) (w x y n : Nat) (comp : c < 3) :
    last p (row r per w x y n) c = before p r per w x y n c := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [row, SequentialPredict.carried, saved _ _ size _ _ _ comp]
    rw [before, ite_eq_right (by omega), show x + n.succ - 1 = x + n from by omega]

theorem agrees (size : per = 1 ∨ per = 2) (inside : x + n ≤ w) (seen : all p r per w x y n) :
    checked p (row r per w x y n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [row, MeanList.both]
    refine ⟨ih (by omega) (fun j hj => seen j (by omega)), group size ?_⟩
    intro i valid
    have room := (located size (show x + n < w by omega) valid y).2.1
    have comp : channel per i < 3 := (located size (show x + n < w by omega) valid y).1 ▸ room
    have eq : prior (last p (row r per w x y n)) r per w (x + n) y i =
        prior (before p r per w x y n) r per w (x + n) y i := by
      unfold prior
      rw [carried p r size w x y n comp]
    unfold field
    rw [eq]
    exact seen n (by omega) i valid

theorem issued (mode : s.mode = 0) (old : within p) (size : per = 1 ∨ per = 2)
    (inside : x + n ≤ w) (seen : all p r per w x y n) :
    let xs := row r per w x y n
    (stream p xs).map (TokenBuffer.value s.mode) = xs.flatMap Block.raw ∧
    (xs.flatMap Block.raw).length = n * (per * per + 2) ∧
    ∀ c, c < 3 → last p xs c = before p r per w x y n c := by
  obtain ⟨same, num⟩ := emitted mode old (agrees size inside seen)
  rw [count] at num
  exact ⟨same, num, fun _ comp => carried p r size w x y n comp⟩
/-- info: 'Kotsubu.Spec.Jpeg.MeanChunk.order' depends on axioms: [propext] -/
#guard_msgs in #print axioms order

/-- info: 'Kotsubu.Spec.Jpeg.MeanChunk.count' depends on axioms: [propext] -/
#guard_msgs in #print axioms count

/-- info: 'Kotsubu.Spec.Jpeg.MeanChunk.carried' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms carried

/-- info: 'Kotsubu.Spec.Jpeg.MeanChunk.agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms agrees

/-- info: 'Kotsubu.Spec.Jpeg.MeanChunk.issued' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms issued

end Kotsubu.Spec.Jpeg.MeanChunk
