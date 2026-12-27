import Spec.Vp8DrawnRows
import Spec.Terms

/-! # What z3 proves about drawing, and what follows from it

Each condition here is a proof in ../../test/formulas.mjs, whose name is next to it. Its formula is compared
with the functions of the definition that are named here (../../test/definitions.mjs). Together they say that
a macroblock is drawn as the definition does it. -/

namespace Kotsubu.Spec.Vp8.Drawn

open Sides Smoothed
open Places (does_last)
open Terms (around predict_around)

/-- What the reader knows about a block: it has no levels, only a first one, or more. -/
inductive Kind where
  | empty | one | many

/-- `lossy_changes`: what the levels of a block become, if the numbers of the definition fit into 16 bits. Without levels nothing
    happens. Strong changes stop at 13 bits, which gives the same samples. -/
def Changed (kind : Kind) (products : Array Int) (change : Nat → Int) : Prop :=
  match kind with
  | .empty => (∀ k : Nat, k < 16 → products[k]! = 0) ∧ ∀ j, j < 16 → change j = 0
  | .one => ∀ out, inverseDct products = .ok out → ∀ j : Nat, j < 16 → change j = out[j]!
  | .many => ∀ out, inverseDct products = .ok out → ∀ j : Nat, j < 16 → change j = max (-4096) (min 4095 out[j]!)

/-- What the reader has of a macroblock while it draws one plane of it -/
structure Changes where
  /-- What the blocks of brightness get from the block of first levels -/
  firsts : Nat → Int
  kind : Nat → Kind
  /-- Sample j of block k, both row by row -/
  change : (k j : Nat) → Int
  /-- Does any block of this plane have one? (`parts`) -/
  any : Bool

/-- The numbers of a block of brightness: levels times steps, and the first one can come from the block of first levels. -/
def numbers (steps : Steps) (mb : MbHeader) (residue : Residue) (firsts : Nat → Int) (k : Nat) : Array Int :=
  if mb.yMode.isSome then (Block.of 1 residue.y[k]! steps.mean steps.waves).products.set! 0 (firsts k)
  else (Block.of 0 residue.y[k]! steps.mean steps.waves).products

structure LightParts (steps : Steps) (mb : MbHeader) (residue : Residue) (up side : Bool) (above right left : Nat → Int) (corner : Int) (m : Changes)
    (drawn : (column row : Nat) → Nat) : Prop where
  /-- `lossy_firsts` -/
  firsts : mb.yMode.isSome → ∀ out, inverseWht (Block.of 0 (residue.y2.getD []) steps.secondMean steps.secondWaves).products = .ok out →
    ∀ k : Nat, k < 16 → m.firsts k = out[k]!
  changed : ∀ k, k < 16 → Changed (m.kind k) (numbers steps mb residue m.firsts k) (m.change k)
  /-- CBMC: without its bit in `parts`, a plane has no changes. -/
  without : m.any = false → ∀ k j, k < 16 → j < 16 → m.change k j = 0
  /-- `lossy_drawn` -/
  large : ∀ mode, mb.yMode = some mode → ∀ column row, column < 16 → row < 16 →
    let p := (around above left corner up side 16 mode)[16 * row + column]!
    drawn column row = if m.any then clamp255 (p + m.change (4 * (row / 4) + column / 4) (4 * (row % 4) + column % 4)) else p
  /-- `lossy_small` says which samples each block gets, and `lossy_small_block` what it makes of them. -/
  small : mb.yMode = none → ∀ k j, k < 16 → j < 16 →
    let (a, l, c) := neighbours above right left corner (fun column row => (drawn column row : Int)) k
    drawn (4 * (k % 4) + j % 4) (4 * (k / 4) + j / 4) = clamp255 ((predictSubblock a l c mb.bModes[k]!)[j]! + m.change k j)

/-- The same for one of the colors -/
structure ColorParts (steps : Steps) (mode : MbMode) (levels : Array Levels) (up side : Bool) (above left : Nat → Int) (corner : Int) (m : Changes)
    (drawn : (column row : Nat) → Nat) : Prop where
  changed : ∀ k : Nat, k < 4 → Changed (m.kind k) (Block.of 0 levels[k]! steps.colorMean steps.colorWaves).products (m.change k)
  without : m.any = false → ∀ k j, k < 4 → j < 16 → m.change k j = 0
  /-- `lossy_drawn` -/
  large : ∀ column row, column < 8 → row < 8 →
    let p := (around above left corner up side 8 mode)[8 * row + column]!
    drawn column row = if m.any then clamp255 (p + m.change (2 * (row / 4) + column / 4) (4 * (row % 4) + column % 4)) else p

/- ---- Numbers ---- -/

theorem clamp_le (v : Int) : clamp255 v ≤ 255 := by unfold clamp255; omega

theorem clamp_same {p : Nat} (h : p ≤ 255) : clamp255 (p + 0) = p := by unfold clamp255; omega

theorem clamp_cut {p : Nat} (h : p ≤ 255) (v : Int) : clamp255 (p + max (-4096) (min 4095 v)) = clamp255 (p + v) := by unfold clamp255; omega

theorem zeros_give {products out : Array Int} (size : products.size = 16) (zero : ∀ k : Nat, k < 16 → products[k]! = 0) (h : inverseDct products = .ok out) :
    ∀ j : Nat, j < 16 → out[j]! = 0 := by
  have : products = Array.replicate 16 0 := by
    apply Array.ext
    · simp [size]
    · intro i a b
      have := zero i (by omega)
      rw [getElem!_pos products i a] at this
      simpa using this
  subst this
  have e : (match inverseDct (Array.replicate 16 0) with | .ok out => out == Array.replicate 16 0 | .error _ => false) = true := by decide +kernel
  rw [h] at e
  have : out = Array.replicate 16 0 := by simpa using e
  subst this
  decide

/-- Whatever is known about a block, its samples are those of the definition. -/
theorem Changed.sample {kind : Kind} {products out : Array Int} {change : Nat → Int} (c : Changed kind products change) (size : products.size = 16)
    (h : inverseDct products = .ok out) {p : Nat} (small : p ≤ 255) {j : Nat} (hj : j < 16) : clamp255 (p + change j) = clamp255 (p + out[j]!) := by
  cases kind with
  | empty => rw [c.2 j hj, zeros_give size c.1 h j hj]
  | one => rw [c out h j hj]
  | many => rw [c out h j hj, clamp_cut small]

theorem products_size (b : Block) (h : b.levels.size = 16) : b.products.size = 16 := by simp [Block.products, h]

theorem of_size (first : Nat) (levels : Levels) (dc ac : Nat) : (Block.of first levels dc ac).products.size = 16 := products_size _ (by simp [Block.of])

/- ---- Squares ---- -/

/-- A sample inside of what is drawn -/
theorem draw_inside {w h n x y : Nat} (canvas : Canvas) (prediction : Array Nat) (residue : Array Int) (hw : canvas.plane.w = w) (hh : canvas.plane.h = h)
    (right : x + n ≤ w) (below : y + n ≤ h) {c r : Nat} (hc : c < n) (hr : r < n) :
    (canvas.draw x y n prediction residue).plane.at (x + c) (y + r) = clamp255 (prediction[n * r + c]! + residue[n * r + c]!) := by
  have pos : 0 < n := by omega
  have place : n * r + c < n * n := by have := Nat.mul_le_mul_left n (show r + 1 ≤ n by omega); rw [Nat.mul_add, Nat.mul_one] at this; omega
  have all : ∀ m, m ≤ n * n → let p := (List.range m).foldl (init := canvas.plane) fun plane i => plane.set (x + i % n) (y + i / n) (clamp255 (prediction[i]! + residue[i]!))
      (p.w = w ∧ p.h = h) ∧ (n * r + c < m → p.at (x + c) (y + r) = clamp255 (prediction[n * r + c]! + residue[n * r + c]!)) := by
    intro m
    induction m with
    | zero => intro _; exact ⟨⟨hw, hh⟩, fun no => absurd no (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro less
      obtain ⟨⟨a, b⟩, old⟩ := ih (by omega)
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨⟨a, b⟩, fun inside => ?_⟩
      have hm : m % n < n := Nat.mod_lt m pos
      have := Nat.zero_le (m % n)
      rw [at_set _ _ (by omega) (by omega) (by omega)]
      by_cases last : m = n * r + c
      · subst last
        rw [if_pos ⟨by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hc], by rw [Nat.mul_add_div pos, Nat.div_eq_of_lt hc, Nat.add_zero]⟩]
      · rw [if_neg fun same => last (by have := Nat.div_add_mod m n; rw [show m % n = c by omega, show m / n = r by omega] at this; exact this.symm)]
        exact old (by omega)
  exact (all (n * n) (Nat.le_refl _)).2 place

theorem around_same {A B L M : Nat → Int} {P : Int} {up side : Bool} {n : Nat} {mode : MbMode} (above : ∀ k, k < n → A k = B k) (left : ∀ k, k < n → L k = M k) :
    around A L P up side n mode = around B M P up side n mode := by
  have a : (List.range n).map A = (List.range n).map B := List.map_congr_left fun k hk => above k (by simpa using hk)
  have b : (List.range n).map L = (List.range n).map M := List.map_congr_left fun k hk => left k (by simpa using hk)
  unfold around
  simp only [a, b]
  congr 1
  funext i
  have pos : 0 < n := Nat.pos_of_ne_zero fun z => by subst z; exact absurd i.isLt (by simp)
  have hc : i.val % n < n := Nat.mod_lt _ pos
  have hr : i.val / n < n := Nat.div_lt_of_lt_mul i.isLt
  cases mode <;> simp only [above _ hc, left _ hr]

theorem around_le (A L : Nat → Int) (P : Int) (up side : Bool) (n : Nat) (mode : MbMode) (k : Nat) : (around A L P up side n mode)[k]! ≤ 255 := by
  unfold around
  by_cases h : k < n * n
  · simp only [getElem!_def, Array.getElem?_ofFn, h, dite_true]
    exact clamp_le _
  · simp [getElem!_def, h]

theorem subblock_le (A L : Array Int) (P : Int) (mode : BMode) (j : Nat) : (predictSubblock A L P mode)[j]! ≤ 255 := by
  unfold predictSubblock
  simp only [getElem!_def, Array.getElem?_map]
  split
  · next v h =>
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨_, _, rfl⟩ := h
    exact clamp_le _
  · decide

theorem times_zero {n : Nat} (pos : 0 < n) (a : Nat) : (n * a != 0) = (a != 0) := by
  by_cases h : a = 0
  · subst h; simp
  · have : n * a ≠ 0 := Nat.ne_of_gt (Nat.mul_pos pos (Nat.pos_of_ne_zero h))
    rw [bne_iff_ne.mpr this, bne_iff_ne.mpr h]

/-- The prediction from what is next to a macroblock -/
theorem predict_next {n w i : Nat} {plane : Samples} {s : Sides} (pos : 0 < n) (next : NextTo n w i plane s) (mode : MbMode) :
    predict plane (n * (i % w)) (n * (i / w)) n mode = around (fun k => s.above (i % w) k) (fun k => s.left k) s.corner (i / w != 0) (i % w != 0) n mode := by
  obtain ⟨above, left, corner, _⟩ := next
  rw [predict_around, corner]
  have a : (n * (i / w) != 0) = (i / w != 0) := by
    exact times_zero pos _
  have b : (n * (i % w) != 0) = (i % w != 0) := by
    exact times_zero pos _
  rw [a, b]
  exact around_same above left

/- ---- Small blocks ---- -/

theorem sample_at (plane : Samples) (x y : Nat) : plane.sample x y = plane.at x y := by
  unfold Samples.sample
  rw [if_neg (by omega), if_neg (by omega)]
  simp

theorem neighbours_right : Neighbours := by
  intro plane w h i k s mode hi hw hh next hk
  obtain ⟨above, left, corner, behind⟩ := next
  dsimp only
  unfold predictInMacroblock neighbours
  dsimp only
  generalize ex : 16 * (i % w) = x at *
  generalize ey : 16 * (i / w) = y at *
  have hX : k % 4 < 4 := Nat.mod_lt _ (by decide)
  have hY : k / 4 < 4 := by omega
  generalize k % 4 = X at *
  generalize k / 4 = Y at *
  have side (j : Nat) (hj : j < 16) : plane.sample ((x + 4 * X : Nat) - 1 : Int) ((y + j : Nat) : Int) = if X = 0 then (s.left j : Int) else plane.at (x + (4 * X - 1)) (y + j) := by
    by_cases first : X = 0
    · subst first
      rw [if_pos rfl]
      simpa using left j hj
    · rw [if_neg first, show ((x + 4 * X : Nat) - 1 : Int) = ((x + (4 * X - 1) : Nat) : Int) by omega, sample_at]
  congr 1
  · congr 1
    funext j
    have hj := j.isLt
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    by_cases own : j.val < 4 ∨ X < 3
    · rw [if_pos own, if_pos (by omega)]
      by_cases top : Y = 0
      · subst top
        rw [if_pos (.inl rfl)]
        have := above (4 * X + j) (by omega)
        rw [← this]
        congr 1 <;> push_cast <;> omega
      · rw [if_neg (by omega), show ((y + 4 * Y : Nat) - 1 : Int) = ((y + (4 * Y - 1) : Nat) : Int) by omega,
          show (((x + 4 * X : Nat) : Int) + (j.val : Int)) = ((x + (4 * X + j) : Nat) : Int) by push_cast; omega, sample_at]
    · rw [if_neg own, if_neg (by omega), hw]
      have := behind rfl (4 * X + j - 16) (by omega)
      rw [← this]
      congr 2
      omega
  · congr 1
    funext j
    have hj := j.isLt
    have := side (4 * Y + j) (by omega)
    rw [← this]
    congr 1
    push_cast; omega
  · by_cases top : Y = 0
    · subst top
      rw [if_pos rfl]
      by_cases first : X = 0
      · subst first
        rw [if_pos rfl, ← corner]
        simp
      · rw [if_neg first]
        have := above (4 * X - 1) (by omega)
        rw [← this]
        congr 1 <;> push_cast <;> omega
    · rw [if_neg top]
      have := side (4 * Y - 1) (by omega)
      rw [← this]
      congr 1
      push_cast; omega

/-- Block k only looks at samples of the blocks before it. -/
theorem neighbours_same {above right left : Nat → Int} {corner : Int} {a b : (column row : Nat) → Int} {k : Nat} (hk : k < 16)
    (same : ∀ column row, column < 16 → row < 16 → 4 * (row / 4) + column / 4 < k → a column row = b column row) :
    neighbours above right left corner a k = neighbours above right left corner b k := by
  have hX : k % 4 < 4 := Nat.mod_lt _ (by decide)
  have side (j : Nat) (hj : j / 4 ≤ k / 4) (h : j < 16) : (if k % 4 = 0 then left j else a (4 * (k % 4) - 1) j) = if k % 4 = 0 then left j else b (4 * (k % 4) - 1) j := by
    by_cases first : k % 4 = 0
    · rw [if_pos first, if_pos first]
    · rw [if_neg first, if_neg first, same _ _ (by omega) h (by omega)]
  unfold neighbours
  dsimp only
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · dsimp only
    congr 1
    funext j
    have hj := j.isLt
    by_cases inside : 4 * (k % 4) + j.val < 16
    · rw [if_pos inside, if_pos inside]
      by_cases top : k / 4 = 0 ∨ (k % 4 = 3 ∧ 4 ≤ j.val)
      · rw [if_pos top, if_pos top]
      · rw [if_neg top, if_neg top, same _ _ inside (by omega) (by omega)]
    · rw [if_neg inside, if_neg inside]
  · dsimp only
    congr 1
    funext j
    exact side _ (by omega) (by omega)
  · dsimp only
    by_cases top : k / 4 = 0
    · rw [if_pos top, if_pos top]
    · rw [if_neg top, if_neg top]
      exact side _ (by omega) (by omega)

/-- What is next to macroblock i stays there while it is drawn. -/
theorem NextTo.stays {n w h i : Nat} {a b : Canvas} {s : Sides} (pos : 0 < n) (hi : i < w * h) (next : NextTo n w i a.plane s)
    (stays : Stays (n * w) (n * h) n (n * (i % w)) (n * (i / w)) a b) : NextTo n w i b.plane s := by
  have wide : 0 < w := Nat.pos_of_ne_zero fun z => by simp [z] at hi
  have hc : i % w < w := Nat.mod_lt i wide
  have hr : i / w < h := by rw [Nat.div_lt_iff_lt_mul wide, Nat.mul_comm]; exact hi
  have right : n * (i % w) + n ≤ n * w := by have := Nat.mul_le_mul_left n (show i % w + 1 ≤ w by omega); rwa [Nat.mul_add, Nat.mul_one] at this
  have below : n * (i / w) + n ≤ n * h := by have := Nat.mul_le_mul_left n (show i / w + 1 ≤ h by omega); rwa [Nat.mul_add, Nat.mul_one] at this
  have sample (x y : Int) (hx : x < (n * w : Nat)) (hy : y < (n * h : Nat)) (outside : x < (n * (i % w) : Nat) ∨ y < (n * (i / w) : Nat)) : b.plane.sample x y = a.plane.sample x y := by
    unfold Samples.sample
    split
    · rfl
    · split
      · rfl
      · rw [stays.2 x.toNat y.toNat (by omega) (by omega) (by omega)]
  obtain ⟨above, left, corner, behind⟩ := next
  refine ⟨fun k hk => ?_, fun k hk => ?_, ?_, fun large k hk => ?_⟩
  · rw [sample _ _ (by omega) (by omega) (by omega)]; exact above k hk
  · rw [sample _ _ (by omega) (by omega) (by omega)]; exact left k hk
  · rw [sample _ _ (by omega) (by omega) (by omega)]; exact corner
  · rw [sample _ _ (by omega) (by omega) (by omega)]; exact behind large k hk

/- ---- A macroblock ---- -/

theorem list_each {f : α → Read β} : ∀ {xs : List α} {ys : List β}, xs.mapM f = .ok ys → ys.length = xs.length ∧ ∀ i (h : i < xs.length) (h' : i < ys.length), f xs[i] = .ok ys[i] := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨rfl, fun i h => absurd h (by simp)⟩
  | cons x xs ih =>
    intro ys h
    simp only [List.mapM_cons, bind, Except.bind] at h
    split at h
    · simp at h
    next y hy =>
    split at h
    · simp at h
    next zs hz =>
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    have old := ih hz
    refine ⟨by simp [old.1], fun i a b => ?_⟩
    cases i with
    | zero => exact hy
    | succ i => simpa using old.2 i (by simpa using a) (by simpa using b)

theorem array_each {f : α → Read β} [Inhabited β] {xs : Array α} {ys : Array β} (h : xs.mapM f = .ok ys) : ys.size = xs.size ∧ ∀ i (h : i < xs.size), f xs[i] = .ok ys[i]! := by
  rw [Array.mapM_eq_mapM_toList] at h
  simp only [Functor.map, Except.map] at h
  split at h
  · simp at h
  next zs hz =>
  simp only [Except.ok.injEq] at h
  subst h
  have old := list_each hz
  refine ⟨by simpa using old.1, fun i a => ?_⟩
  have b : i < zs.length := by rw [old.1]; simpa using a
  have := old.2 i (by simpa using a) b
  simpa [getElem!_pos, b] using this

theorem inverse_size {one : (i0 i1 i2 i3 : Int) → List Int} (four : ∀ a b c d, (one a b c d).length = 4) {round : Int} {input out : Array Int}
    (h : inverse one round input = .ok out) : out.size = 16 := by
  unfold inverse at h
  simp only [bind, Except.bind] at h
  split at h
  · simp at h
  split at h
  · simp at h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  simp [List.range_succ, four]

theorem wht_size {input out : Array Int} (h : inverseWht input = .ok out) : out.size = 16 := inverse_size (one := wht1) (fun _ _ _ _ => rfl) h

end Kotsubu.Spec.Vp8.Drawn
