import Spec.Vp8Smoothed

/-! # The samples next to a macroblock

Predictions look at the plane before it is smoothed (12). Our reader doesn't have this plane. It
keeps the last row of samples in each column of macroblocks, the last column of the macroblock on
the left, and the sample in the corner between both. Here, these are the same samples, also
outside of the frame. -/

namespace Kotsubu.Spec.Vp8.Sides

open Smoothed (first index_same index_less)

/-- What the reader keeps of a plane. There is one column more than the frame has, for the samples
    above on the right of the last macroblock. -/
structure Sides where
  above : (column k : Nat) → Nat
  left : (k : Nat) → Nat
  corner : Nat

/-- Before macroblock number i, which can be the first one of a row. The frame has w of them in a row, with n × n samples each. -/
def begin (n w i : Nat) (s : Sides) : Sides :=
  if i % w = 0 then
    { above := fun column k => if column = w ∧ i / w ≠ 0 then s.above (w - 1) (n - 1) else s.above column k
      left := fun _ => 129
      corner := if i / w = 0 then 127 else 129 }
  else s

/-- Behind macroblock number i, with the plane where it is drawn -/
def keep (n w i : Nat) (plane : Samples) (s : Sides) : Sides where
  above := fun column k => if column = i % w then plane.at (n * (i % w) + k) (n * (i / w) + n - 1) else s.above column k
  left := fun k => plane.at (n * (i % w) + n - 1) (n * (i / w) + k)
  corner := s.above (i % w) (n - 1)

/-- What the reader has when it draws macroblock i. `planes i` is the plane with the macroblocks before this one. -/
def sides (n w : Nat) (planes : Nat → Samples) : Nat → Sides
  | 0 => begin n w 0 { above := fun _ _ => 127, left := fun _ => 0, corner := 0 }
  | i + 1 => begin n w (i + 1) (keep n w i (planes (i + 1)) (sides n w planes i))

/-- Each of these planes has one macroblock more than the one before. Nothing else is different. -/
def Drawn (n w h : Nat) (planes : Nat → Samples) : Prop :=
  (∀ i, (planes i).w = n * w ∧ (planes i).h = n * h) ∧
    ∀ i, i < w * h → ∀ x y, x < n * w → y < n * h → ¬(x / n = i % w ∧ y / n = i / w) → (planes (i + 1)).at x y = (planes i).at x y

/-- At each macroblock, these are the samples of the plane that a prediction can look at: n above it, n on the left, the one in
    the corner, and the next four above on the right. Behind the last macroblock of a row, the last sample above it counts
    (`predictInMacroblock`). -/
def SidesRight : Prop :=
  ∀ (n w h : Nat) (planes : Nat → Samples), n = 8 ∨ n = 16 → Drawn n w h planes → ∀ i, i < w * h →
    let s := sides n w planes i
    let plane := planes i
    let x := n * (i % w)
    let y := n * (i / w)
    (∀ k : Nat, k < n → plane.sample (x + k) (y - 1) = s.above (i % w) k) ∧ (∀ k : Nat, k < n → plane.sample (x - 1) (y + k) = s.left k) ∧
      plane.sample (x - 1) (y - 1) = s.corner ∧ ∀ k : Nat, k < 4 → plane.sample (min (x + n + k) (n * w - 1) : Nat) (y - 1) = s.above (i % w + 1) k

/-- The last row in a column of macroblocks which has so many of them -/
def lastRow (n : Nat) (plane : Samples) (column rows k : Nat) : Nat := if rows = 0 then 127 else plane.at (n * column + k) (n * rows - 1)

/-- How many rows this column has before macroblock i -/
def rowsOf (w i column : Nat) : Nat := if column < i % w then i / w + 1 else i / w

structure Knows (n w : Nat) (plane : Samples) (i : Nat) (s : Sides) : Prop where
  above : ∀ column k, column < w → k < n → s.above column k = lastRow n plane column (rowsOf w i column) k
  behind : ∀ k, k < 4 → s.above w k = if i / w = 0 then 127 else plane.at (n * w - 1) (n * (i / w) - 1)
  left : ∀ k, k < n → s.left k = if i % w = 0 then 129 else plane.at (n * (i % w) - 1) (n * (i / w) + k)
  corner : s.corner = if i / w = 0 then 127 else if i % w = 0 then 129 else plane.at (n * (i % w) - 1) (n * (i / w) - 1)

theorem next_place {w i : Nat} (wide : 0 < w) : (i % w + 1 < w ∧ (i + 1) % w = i % w + 1 ∧ (i + 1) / w = i / w) ∨ (i % w + 1 = w ∧ (i + 1) % w = 0 ∧ (i + 1) / w = i / w + 1) := by
  have a := Nat.div_add_mod i w
  have b := Nat.mod_lt i wide
  by_cases last : i % w + 1 = w
  · right
    have e : i + 1 = w * (i / w + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    exact ⟨last, by rw [e, Nat.mul_mod_right], by rw [e, Nat.mul_div_cancel_left _ wide]⟩
  · left
    have less : i % w + 1 < w := by omega
    have e : i + 1 = w * (i / w) + (i % w + 1) := by omega
    refine ⟨less, ?_, ?_⟩
    · rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt less]
    · rw [e, Nat.mul_add_div wide, Nat.div_eq_of_lt less, Nat.add_zero]

theorem knows {n w h : Nat} {planes : Nat → Samples} (pos : 0 < n) (drawn : Drawn n w h planes) (i : Nat) (hi : i < w * h) : Knows n w (planes i) i (sides n w planes i) := by
  have wide : 0 < w := Nat.pos_of_ne_zero fun z => by simp [z] at hi
  induction i with
  | zero =>
    have a : 0 % w = 0 := Nat.zero_mod w
    have b : 0 / w = 0 := Nat.zero_div w
    constructor <;> simp [sides, begin, lastRow, rowsOf, a, b]
  | succ i ih =>
    have old := ih (by omega)
    have less : i < w * h := by omega
    have hc : i % w < w := Nat.mod_lt i wide
    have hr : i / w < h := by rw [Nat.div_lt_iff_lt_mul wide, Nat.mul_comm]; exact less
    -- omega needs these about numbers that it can't divide.
    have := Nat.zero_le (i / w)
    have := Nat.zero_le ((i + 1) / w)
    have := Nat.zero_le (n * (i / w))
    have below : n * (i / w) + n ≤ n * h := by have := Nat.mul_le_mul_left n (show i / w + 1 ≤ h by omega); rwa [Nat.mul_add, Nat.mul_one] at this
    -- A sample of a row that was there before
    have before (column k rows : Nat) (hcolumn : column < w) (hk : k < n) (some : 0 < rows) (inside : rows ≤ i / w + 1) (other : column ≠ i % w ∨ rows ≤ i / w) :
        (planes (i + 1)).at (n * column + k) (n * rows - 1) = (planes i).at (n * column + k) (n * rows - 1) := by
      have x : (n * column + k) / n = column := by rw [Nat.mul_add_div pos, Nat.div_eq_of_lt hk, Nat.add_zero]
      have r : n * rows - 1 = n * (rows - 1) + (n - 1) := by
        have : n * rows = n * (rows - 1) + n := by rw [← Nat.mul_succ]; congr 1; omega
        omega
      have y : (n * rows - 1) / n = rows - 1 := by rw [r, Nat.mul_add_div pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have right : n * column + n ≤ n * w := by have := Nat.mul_le_mul_left n (show column + 1 ≤ w by omega); rwa [Nat.mul_add, Nat.mul_one] at this
      have low : n * rows ≤ n * (i / w) + n := by have := Nat.mul_le_mul_left n inside; rwa [Nat.mul_add, Nat.mul_one] at this
      refine drawn.2 i less _ _ (by omega) (by omega) fun ⟨a, b⟩ => ?_
      rw [x] at a
      rw [y] at b
      rcases other with other | other
      · exact other a
      · omega
    -- What is above each column behind macroblock i
    have kept (column k : Nat) (hcolumn : column < w) (hk : k < n) :
        (keep n w i (planes (i + 1)) (sides n w planes i)).above column k = lastRow n (planes (i + 1)) column (if column ≤ i % w then i / w + 1 else i / w) k := by
      unfold keep lastRow
      simp only
      by_cases same : column = i % w
      · subst same
        simp only [ite_true, Nat.le_refl, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false]
        rw [Nat.mul_add, Nat.mul_one]
      · rw [if_neg same, old.above column k hcolumn hk]
        unfold lastRow rowsOf
        have e : (column ≤ i % w) = (column < i % w) := by apply propext; omega
        simp only [e]
        have few : (if column < i % w then i / w + 1 else i / w) ≤ i / w + 1 := by split <;> omega
        generalize (if column < i % w then i / w + 1 else i / w) = rows at few ⊢
        by_cases none : rows = 0
        · rw [if_pos none, if_pos none]
        · rw [if_neg none, if_neg none]
          exact (before column k _ hcolumn hk (by omega) few (.inl same)).symm
    rcases next_place (i := i) wide with ⟨more, a, b⟩ | ⟨last, a, b⟩
    · have not_first : ¬(i + 1) % w = 0 := by omega
      have s : sides n w planes (i + 1) = keep n w i (planes (i + 1)) (sides n w planes i) := by rw [sides, begin, if_neg not_first]
      rw [s]
      refine ⟨fun column k hcolumn hk => ?_, fun k hk => ?_, fun k hk => ?_, ?_⟩
      · rw [kept column k hcolumn hk, rowsOf, a, b]
        congr 1
        by_cases e : column ≤ i % w
        · rw [if_pos e, if_pos (by omega)]
        · rw [if_neg e, if_neg (by omega)]
      · have : (keep n w i (planes (i + 1)) (sides n w planes i)).above w k = (sides n w planes i).above w k := by unfold keep; simp only; rw [if_neg (by omega)]
        rw [this, old.behind k hk, b]
        split
        · rfl
        · next some =>
          have := before (w - 1) (n - 1) (i / w) (by omega) (by omega) (by omega) (by omega) (.inr (Nat.le_refl _))
          have e : n * (w - 1) + (n - 1) = n * w - 1 := by
            have : n * w = n * (w - 1) + n := by rw [← Nat.mul_succ]; congr 1; omega
            omega
          rw [e] at this
          exact this.symm
      · rw [if_neg not_first, a, b, Nat.mul_add, Nat.mul_one]
        rfl
      · rw [b, if_neg not_first, a]
        have : (keep n w i (planes (i + 1)) (sides n w planes i)).corner = (sides n w planes i).above (i % w) (n - 1) := rfl
        rw [this, old.above _ _ hc (by omega), rowsOf, if_neg (by omega), lastRow]
        split
        · rfl
        · next some =>
          rw [← before (i % w) (n - 1) (i / w) hc (by omega) (by omega) (by omega) (.inr (Nat.le_refl _))]
          congr 1
          rw [Nat.mul_add, Nat.mul_one]
          omega
    · have s : sides n w planes (i + 1) = begin n w (i + 1) (keep n w i (planes (i + 1)) (sides n w planes i)) := rfl
      rw [s, begin, if_pos a]
      refine ⟨fun column k hcolumn hk => ?_, fun k hk => ?_, fun k hk => ?_, ?_⟩
      · simp only
        rw [if_neg (by omega), kept column k hcolumn hk, rowsOf, a, b, if_pos (by omega), if_neg (by omega)]
      · show (if w = w ∧ (i + 1) / w ≠ 0 then (keep n w i (planes (i + 1)) (sides n w planes i)).above (w - 1) (n - 1) else _) = _
        rw [if_pos ⟨rfl, by omega⟩, kept (w - 1) (n - 1) (by omega) (by omega), if_pos (by omega), lastRow, b, if_neg (by omega), if_neg (by omega)]
        congr 1
        have : n * w = n * (w - 1) + n := by rw [← Nat.mul_succ]; congr 1; omega
        omega
      · simp only [a, ite_true]
      · simp only [a, ite_true]

theorem sides_right : SidesRight := by
  intro n w h planes hn drawn i hi
  have pos : 0 < n := by omega
  have wide : 0 < w := Nat.pos_of_ne_zero fun z => by simp [z] at hi
  have hc : i % w < w := Nat.mod_lt i wide
  have known := knows pos drawn i hi
  have := Nat.zero_le (i / w)
  have := Nat.zero_le (n * (i / w))
  have := Nat.zero_le (n * (i % w))
  have : (0 : Int) ≤ (n : Int) * ((i : Int) / (w : Int)) := by exact_mod_cast Nat.zero_le (n * (i / w))
  have : (0 : Int) ≤ (n : Int) * ((i : Int) % (w : Int)) := by exact_mod_cast Nat.zero_le (n * (i % w))
  -- A sample above a macroblock. The plane has 127 there in the first row.
  have up (x : Nat) : (planes i).sample x ((n * (i / w) : Nat) - 1 : Int) = if i / w = 0 then (127 : Int) else ((planes i).at x (n * (i / w) - 1) : Int) := by
    unfold Samples.sample
    by_cases top : i / w = 0
    · simp [top]
    · have : 0 < n * (i / w) := Nat.mul_pos pos (by omega)
      rw [if_neg (by omega), if_neg (by omega), if_neg top]
      congr 2 <;> omega
  refine ⟨fun k hk => ?_, fun k hk => ?_, ?_, fun k hk => ?_⟩
  · have := up (n * (i % w) + k)
    rw [known.above _ k hc hk, rowsOf, if_neg (by omega), lastRow]
    push_cast at this ⊢
    rw [this]
    by_cases top : i / w = 0 <;> simp [top]
  · rw [known.left k hk]
    unfold Samples.sample
    by_cases side : i % w = 0
    · simp [side]; omega
    · have : 0 < n * (i % w) := Nat.mul_pos pos (by omega)
      rw [if_neg (by omega), if_neg (by omega), if_neg side]
      congr 2 <;> omega
  · rw [known.corner]
    unfold Samples.sample
    by_cases top : i / w = 0
    · simp [top]
    · have some : 0 < n * (i / w) := Nat.mul_pos pos (by omega)
      rw [if_neg (by omega), if_neg top]
      by_cases side : i % w = 0
      · simp [side]
      · have : 0 < n * (i % w) := Nat.mul_pos pos (by omega)
        rw [if_neg (by omega), if_neg side]
        congr 2 <;> omega
  · rw [up]
    by_cases last : i % w + 1 = w
    · rw [last, known.behind k hk]
      have : n * w = n * (i % w) + n := by
        have e : n * (i % w + 1) = n * w := by rw [last]
        rw [← e, Nat.mul_add, Nat.mul_one]
      rw [show min (n * (i % w) + n + k) (n * w - 1) = n * w - 1 by omega]
      by_cases top : i / w = 0 <;> simp [top]
    · have right : n * (i % w) + n + n ≤ n * w := by have := Nat.mul_le_mul_left n (show i % w + 1 + 1 ≤ w by omega); simpa [Nat.mul_add] using this
      have room : n * (i % w) + n + k ≤ n * w - 1 := by omega
      have rows : rowsOf w i (i % w + 1) = i / w := if_neg (by omega)
      rw [known.above _ k (by omega) (by omega), rows, lastRow, Nat.min_eq_left room,
        show n * (i % w + 1) + k = n * (i % w) + n + k by rw [Nat.mul_add, Nat.mul_one]]
      by_cases top : i / w = 0 <;> simp [top]

/-- info: 'Kotsubu.Spec.Vp8.Sides.sides_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sides_right

end Kotsubu.Spec.Vp8.Sides
