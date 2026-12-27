import Spec.Vp8DrawnFrom
import Spec.Vp8SidesFollowed

/-! # The program in C that knows the sides of each macroblock

native/proofs/memory/vp8-samples.h has a program that follows any sample of each side, and CBMC proves that the
functions for drawing get exactly these. Vp8SidesFollowed.lean is this program. Here, it is the one of the definition. -/

namespace Kotsubu.Spec.Vp8.Drawn

open Sides SidesFollowed

/-- The program in front of macroblock i, when the reader has drawn these ones. It follows sample k of a side. -/
def around_ (any : Any) (n w k : Nat) (drawn : (i column row : Nat) → Nat) : Nat → State
  | 0 => vp8SaysAroundRow any (vp8SaysPicture any default) w
  | i + 1 =>
    let s := vp8SaysAroundNext any { around_ any n w k drawn i with saidDrawn := ⟨drawn i k (n - 1), drawn i (n - 1) (n - 1), drawn i (n - 1) k⟩ } w
    if (i + 1) % w = 0 then vp8SaysAroundRow any (vp8SaysAroundEnd any s w) w else s

/-- The column whose last sample is followed -/
def endColumn (w c : Nat) : Nat := if c = w then w - 1 else c

/-- The program knows these sides, with sample k above column c. -/
structure Knows (n w i c k : Nat) (a : SaidAround) (t : Sides) : Prop where
  x : a.x = (i % w : Nat)
  y : a.y = (i / w : Nat)
  above : a.above = t.above c k
  last : a.«end» = t.above (endColumn w c) (n - 1)
  left : a.left = t.left k
  corner : i % w = 0 ∨ i % w = c + 1 → a.corner = t.corner

theorem planeOf_at {n w h i : Nat} (hi : i < w * h) (drawn : (i column row : Nat) → Nat) {c r : Nat} (hc : c < n) (hr : r < n) :
    (planeOf n w h drawn (i + 1)).at (n * (i % w) + c) (n * (i / w) + r) = drawn i c r := by
  have pos : 0 < n := by omega
  have wide : 0 < w := Nat.pos_of_ne_zero fun z => by simp [z] at hi
  have column : i % w < w := Nat.mod_lt i wide
  have row : i / w < h := by rw [Nat.div_lt_iff_lt_mul wide, Nat.mul_comm]; exact hi
  have right : n * (i % w) + n ≤ n * w := by have := Nat.mul_le_mul_left n (show i % w + 1 ≤ w by omega); rwa [Nat.mul_add, Nat.mul_one] at this
  have below : n * (i / w) + n ≤ n * h := by have := Nat.mul_le_mul_left n (show i / w + 1 ≤ h by omega); rwa [Nat.mul_add, Nat.mul_one] at this
  unfold planeOf
  rw [Smoothed.at_make _ (by omega) (by omega)]
  have a : (n * (i % w) + c) / n = i % w := by rw [Nat.mul_add_div pos, Nat.div_eq_of_lt hc, Nat.add_zero]
  have b : (n * (i / w) + r) / n = i / w := by rw [Nat.mul_add_div pos, Nat.div_eq_of_lt hr, Nat.add_zero]
  have all : i / w * w + i % w = i := by rw [Nat.mul_comm]; exact Nat.div_add_mod i w
  rw [a, b, all, if_pos (Nat.lt_succ_self i), Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hr]

theorem next_place (i : Nat) {w : Nat} (wide : 0 < w) :
    if (i + 1) % w = 0 then i % w = w - 1 ∧ (i + 1) / w = i / w + 1 else (i + 1) % w = i % w + 1 ∧ (i + 1) / w = i / w := by
  have := Nat.mod_lt i wide
  have a : i + 1 = w * (i / w) + (i % w + 1) := by have := Nat.div_add_mod i w; omega
  by_cases last : i % w + 1 = w
  · have b : i + 1 = w * (i / w + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    rw [b, Nat.mul_mod_right, if_pos rfl, Nat.mul_div_cancel_left _ wide]
    exact ⟨by omega, rfl⟩
  · have less : i % w + 1 < w := by omega
    have b : (i + 1) % w = i % w + 1 := by rw [a, Nat.mul_add_mod, Nat.mod_eq_of_lt less]
    have c : (i + 1) / w = i / w := by rw [a, Nat.mul_add_div wide, Nat.div_eq_of_lt less, Nat.add_zero]
    rw [if_neg (by omega)]
    exact ⟨b, c⟩

/-- What the two steps of the program change -/
theorem row_is (any : Any) (s : State) (across : Int) : (vp8SaysAroundRow any s across).saidAround =
    { x := 0, y := s.saidAround.y, above := if any.column = across ∧ s.saidAround.y ≠ 0 then s.saidAround.«end» else s.saidAround.above, «end» := s.saidAround.«end», left := 129,
      corner := if s.saidAround.y = 0 then 127 else 129 } := by
  unfold vp8SaysAroundRow
  by_cases a : any.column = across <;> by_cases b : s.saidAround.y = 0 <;> simp [a, b]

theorem next_is (any : Any) (s : State) (across : Int) : (vp8SaysAroundNext any s across).saidAround =
    { x := s.saidAround.x + 1, y := s.saidAround.y, above := if s.saidAround.x = any.column then s.saidDrawn.below else s.saidAround.above,
      «end» := if s.saidAround.x = (if any.column = across then across - 1 else any.column) then s.saidDrawn.«end» else s.saidAround.«end», left := s.saidDrawn.right,
      corner := s.saidAround.«end» } := by
  unfold vp8SaysAroundNext
  simp only [beq_iff_eq]
  by_cases a : s.saidAround.x = any.column
  · simp only [if_pos a]
    by_cases b : s.saidAround.x = (if any.column = across then across - 1 else any.column)
    · simp only [if_pos b]
    · simp only [if_neg b]
  · simp only [if_neg a]
    by_cases b : s.saidAround.x = (if any.column = across then across - 1 else any.column)
    · simp only [if_pos b]
    · simp only [if_neg b]

theorem endColumn_less {w c : Nat} (wide : 0 < w) (hc : c ≤ w) : endColumn w c < w := by
  unfold endColumn
  split <;> omega

theorem knows_row {any : Any} {n w i c k : Nat} {s : State} {t : Sides} (wide : 0 < w) (hc : c ≤ w) (column : any.column = c) (start : i % w = 0)
    (y : s.saidAround.y = (i / w : Nat)) (above : s.saidAround.above = t.above c k) (last : s.saidAround.«end» = t.above (endColumn w c) (n - 1)) :
    Knows n w i c k (vp8SaysAroundRow any s w).saidAround (begin n w i t) := by
  rw [row_is]
  unfold begin
  rw [if_pos start]
  have other := Nat.ne_of_lt (endColumn_less wide hc)
  refine ⟨by rw [start]; rfl, y, ?_, ?_, rfl, fun _ => ?_⟩ <;> dsimp only
  · rw [y, column]
    by_cases h : c = w ∧ i / w ≠ 0
    · rw [if_pos h, if_pos ⟨by rw [h.1], by have := h.2; omega⟩, last, endColumn, if_pos h.1]
    · rw [if_neg h, if_neg fun g => h ⟨by have := g.1; omega, fun z => g.2 (by rw [z]; rfl)⟩, above]
  · rw [if_neg fun g => other g.1, last]
  · rw [y]
    by_cases h : i / w = 0
    · rw [if_pos h, if_pos (by rw [h]; rfl)]; rfl
    · rw [if_neg h, if_neg (by omega)]; rfl

theorem around_knows {any : Any} {n w h c k : Nat} (hn : 0 < n) (hc : c ≤ w) (hk : k < n) (column : any.column = c) (drawn : (i column row : Nat) → Nat) :
    ∀ i, i < w * h → Knows n w i c k (around_ any n w k drawn i).saidAround (sides n w (planeOf n w h drawn) i) := by
  intro i
  induction i with
  | zero =>
    intro hi
    have wide : 0 < w := Nat.pos_of_ne_zero fun z => by simp [z] at hi
    simp only [around_, sides]
    exact knows_row wide hc column (Nat.zero_mod w) (by rw [Nat.zero_div]; rfl) rfl rfl
  | succ i ih =>
    intro less
    have hi : i < w * h := by omega
    have wide : 0 < w := Nat.pos_of_ne_zero fun z => by simp [z] at hi
    have old := ih hi
    have hx : i % w < w := Nat.mod_lt i wide
    simp only [around_, sides]
    generalize around_ any n w k drawn i = s at old ⊢
    generalize sides n w (planeOf n w h drawn) i = t at old ⊢
    obtain ⟨x, y, above, last, left, corner⟩ := old
    have at_ (c r : Nat) (hc : c < n) (hr : r < n) := planeOf_at (n := n) hi drawn hc hr
    have a : (planeOf n w h drawn (i + 1)).at (n * (i % w) + k) (n * (i / w) + n - 1) = drawn i k (n - 1) := by rw [Nat.add_sub_assoc hn]; exact at_ _ _ hk (by omega)
    have b : (planeOf n w h drawn (i + 1)).at (n * (i % w) + (n - 1)) (n * (i / w) + n - 1) = drawn i (n - 1) (n - 1) := by rw [Nat.add_sub_assoc hn]; exact at_ _ _ (by omega) (by omega)
    have d : (planeOf n w h drawn (i + 1)).at (n * (i % w) + n - 1) (n * (i / w) + k) = drawn i (n - 1) k := by rw [Nat.add_sub_assoc hn]; exact at_ _ _ (by omega) hk
    -- Behind this macroblock, before a new row can begin
    have e : (if (c : Int) = w then (w : Int) - 1 else c) = (endColumn w c : Nat) := by unfold endColumn; split <;> split <;> omega
    generalize new : ({ s with saidDrawn := ⟨drawn i k (n - 1), drawn i (n - 1) (n - 1), drawn i (n - 1) k⟩ } : State) = v
    have x' : (vp8SaysAroundNext any v w).saidAround.x = (i % w + 1 : Nat) := by rw [next_is, ← new]; dsimp only; rw [x]; rfl
    have y' : (vp8SaysAroundNext any v w).saidAround.y = (i / w : Nat) := by rw [next_is, ← new]; exact y
    have above' : (vp8SaysAroundNext any v w).saidAround.above = (keep n w i (planeOf n w h drawn (i + 1)) t).above c k := by
      rw [next_is, ← new]
      unfold keep
      dsimp only
      rw [x, column]
      by_cases here : c = i % w
      · rw [if_pos here, if_pos (by omega), a]
      · rw [if_neg here, if_neg (by omega), above]
    have last' : (vp8SaysAroundNext any v w).saidAround.«end» = (keep n w i (planeOf n w h drawn (i + 1)) t).above (endColumn w c) (n - 1) := by
      rw [next_is, ← new]
      unfold keep
      dsimp only
      rw [x, column, e]
      by_cases here : endColumn w c = i % w
      · rw [if_pos here, if_pos (by omega), b]
      · rw [if_neg here, if_neg (by omega), last]
    have left' : (vp8SaysAroundNext any v w).saidAround.left = (keep n w i (planeOf n w h drawn (i + 1)) t).left k := by
      rw [next_is, ← new]
      unfold keep
      dsimp only
      rw [d]
    have corner' : i % w = c → (vp8SaysAroundNext any v w).saidAround.corner = (keep n w i (planeOf n w h drawn (i + 1)) t).corner := by
      intro here
      rw [next_is, ← new]
      unfold keep
      dsimp only
      rw [last, here, endColumn, if_neg (by omega)]
    have place := next_place i wide
    by_cases row : (i + 1) % w = 0
    · rw [if_pos row] at place ⊢
      exact knows_row wide hc column row (by simp only [vp8SaysAroundEnd]; rw [y', place.2]; rfl) above' last'
    · rw [if_neg row] at place ⊢
      unfold begin
      rw [if_neg row]
      refine ⟨by rw [x', place.1], by rw [y', place.2], above', last', left', fun h => corner' ?_⟩
      omega

/-- What CBMC proves about the functions for drawing (`VP8_GETS_SIDES`, `VP8_GETS_RIGHT`): these sides have what the program knows. -/
structure Gets (n c k : Nat) (a : SaidAround) (g : Sides) : Prop where
  above : a.x = c → a.above = g.above c k
  right : n = 16 → k < 4 → a.x + 1 = c → a.above = g.above c k
  left : a.left = g.left k
  corner : a.x = 0 ∨ a.x - 1 = c → a.corner = g.corner

/-- So the reader has the sides of the definition. -/
theorem sides_followed {n w h : Nat} (hn : n = 8 ∨ n = 16) (drawn : (i column row : Nat) → Nat) (given : Nat → Sides)
    (gets : ∀ i, i < w * h → ∀ c k, c ≤ w → k < n → Gets n c k (around_ { column := c } n w k drawn i).saidAround (given i)) :
    ∀ i, i < w * h → SameSides n w i (given i) (sides n w (planeOf n w h drawn) i) := by
  intro i hi
  have pos : 0 < n := by omega
  have wide : 0 < w := Nat.pos_of_ne_zero fun z => by simp [z] at hi
  have hx : i % w < w := Nat.mod_lt i wide
  have knows (c k : Nat) (hc : c ≤ w) (hk : k < n) := around_knows (any := { column := c }) (h := h) pos hc hk rfl drawn i hi
  refine ⟨fun k hk => ?_, fun large k hk => ?_, fun k hk => ?_, ?_⟩
  · have a := knows (i % w) k (by omega) hk
    have b := gets i hi (i % w) k (by omega) hk
    exact Int.ofNat.inj ((b.above a.x).symm.trans a.above)
  · have a := knows (i % w + 1) k (by omega) (by omega)
    have b := gets i hi (i % w + 1) k (by omega) (by omega)
    exact Int.ofNat.inj ((b.right large hk (by rw [a.x]; rfl)).symm.trans a.above)
  · have a := knows 0 k (by omega) hk
    have b := gets i hi 0 k (by omega) hk
    exact Int.ofNat.inj (b.left.symm.trans a.left)
  · have a := knows (i % w - 1) 0 (by omega) pos
    have b := gets i hi (i % w - 1) 0 (by omega) pos
    have x := a.x
    exact Int.ofNat.inj ((b.corner (by omega)).symm.trans (a.corner (by omega)))

/- ---- Places in memory ---- -/

/-- So many bytes are in front of sample (x, y) of plane 0, 1 or 2 if `room` rows of macroblocks are in memory, from row `first` on. Colors
    have half the distance between two rows. -/
def address (plane first room stride x y : Nat) : Nat :=
  if plane = 0 then stride * (y - 16 * first) + x else (12 + 4 * plane) * (room * stride) + stride / 2 * (y - 8 * first) + x

/-- put_smoothed() gets the places of these samples (`VP8_PUT_PLACE`, `VP8_PUT_COLOR` and `VP8_PUT_APART`): sample (c, j) of macroblock (X, first + row)
    is j rows below and c samples behind them. That is where `lossy_placed` looks for it. -/
theorem place_right (first room half X row c j : Nat) :
    let stride := 2 * half
    let place := 16 * (row * stride) + 16 * X
    let color := 16 * (room * stride) + 4 * (row * stride) + 8 * X
    let apart := 4 * (room * stride)
    address 0 first room stride (16 * X + c) (16 * (first + row) + j) = place + j * stride + c ∧
      address 1 first room stride (8 * X + c) (8 * (first + row) + j) = color + j * (stride / 2) + c ∧
      address 2 first room stride (8 * X + c) (8 * (first + row) + j) = color + apart + j * (stride / 2) + c := by
  dsimp only
  unfold address
  have a : 16 * (first + row) + j - 16 * first = 16 * row + j := by omega
  have b : 8 * (first + row) + j - 8 * first = 8 * row + j := by omega
  have e : 2 * half * (16 * row + j) = 32 * (row * half) + 2 * (j * half) := by
    rw [Nat.mul_add, Nat.mul_comm row, Nat.mul_comm j, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_left_comm half]; omega
  have f : half * (8 * row + j) = 8 * (row * half) + j * half := by rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm half row, Nat.mul_comm half j]
  have g (m : Nat) : m * (2 * half) = 2 * (m * half) := Nat.mul_left_comm _ _ _
  have h : 2 * half / 2 = half := by omega
  simp only [a, b, h, e, f, g, ite_true, show ¬(1 = 0) by decide, show ¬(2 = 0) by decide, if_false]
  omega

/-- When `gone` rows of macroblocks go away, each sample moves forward by as many bytes as move_rows() has there (`VP8_SAMPLE_BEFORE`). -/
theorem kept_right (plane first gone room half x y : Nat) (stays : (if plane = 0 then 16 else 8) * (first + gone) ≤ y) :
    address plane first room (2 * half) x y = address plane (first + gone) room (2 * half) x y + (if plane = 0 then 16 else 4) * (gone * (2 * half)) := by
  unfold address
  by_cases h : plane = 0
  · simp only [h, if_true] at stays ⊢
    have : y - 16 * first = (y - 16 * (first + gone)) + 16 * gone := by omega
    have e : 2 * half * (16 * gone) = 16 * (gone * (2 * half)) := by rw [Nat.mul_left_comm, Nat.mul_comm gone]
    rw [this, Nat.mul_add, e]
    omega
  · simp only [h, if_false] at stays ⊢
    have : y - 8 * first = (y - 8 * (first + gone)) + 8 * gone := by omega
    have e : 2 * half / 2 * (8 * gone) = 4 * (gone * (2 * half)) := by
      rw [show 2 * half / 2 = half by omega, Nat.mul_left_comm, Nat.mul_left_comm gone, Nat.mul_comm half]; omega
    rw [this, Nat.mul_add, e]
    omega

/-- info: 'Kotsubu.Spec.Vp8.Drawn.sides_followed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sides_followed

end Kotsubu.Spec.Vp8.Drawn
