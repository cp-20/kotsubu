import Spec.Vp8DrawnBlocks

/-! # A macroblock from its parts -/

namespace Kotsubu.Spec.Vp8.Drawn

open Sides Smoothed
open Places (does_last)
open Terms (around predict_around)

theorem note_plane (canvas : Canvas) (n : Nat) (prediction : Array Nat) : (canvas.note n prediction).plane = canvas.plane := rfl

-- Lean would look for equal terms in there.
attribute [local irreducible] Canvas.draw Canvas.note predictInMacroblock predictSubblock inverseDct inverseWht around neighbours clamp255

section
variable {w h i : Nat} {steps : Steps} {mb : MbHeader} {residue : Residue} {s : Sides} {m : Changes} {drawn : (column row : Nat) → Nat}

/-- What `LightParts` says about macroblock i with these sides -/
abbrev LightAt (w i : Nat) (steps : Steps) (mb : MbHeader) (residue : Residue) (s : Sides) (m : Changes) (drawn : (column row : Nat) → Nat) : Prop :=
  LightParts steps mb residue (i / w != 0) (i % w != 0) (fun k => s.above (i % w) k) (fun k => s.above (i % w + 1) k) (fun k => s.left k) s.corner m drawn

/-- A macroblock with one prediction -/
theorem large_parts (sixteen : residue.y.size = 16) (parts : LightAt w i steps mb residue s m drawn) {mode : MbMode} (large : mb.yMode = some mode)
    (hi : i < w * h) {canvas next : Canvas} (hw : canvas.plane.w = 16 * w) (hh : canvas.plane.h = 16 * h) (near : NextTo 16 w i canvas.plane s)
    (e : drawY steps mb residue (16 * (i % w)) (16 * (i / w)) canvas = .ok next) :
    ∀ column row, column < 16 → row < 16 → next.plane.at (16 * (i % w) + column) (16 * (i / w) + row) = drawn column row := by
  have wide : 0 < w := Nat.pos_of_ne_zero fun z => by simp [z] at hi
  have hc : i % w < w := Nat.mod_lt i wide
  have hr : i / w < h := by rw [Nat.div_lt_iff_lt_mul wide, Nat.mul_comm]; exact hi
  unfold drawY at e
  rw [large] at e
  dsimp only at e
  intro column row hcolumn hrow
  simp only [bind, Except.bind] at e
  split at e
  · simp at e
  next out hout =>
  split at e
  · simp at e
  next squares hsquares =>
  simp only [pure, Except.pure, Except.ok.injEq] at e
  subst e
  have some : mb.yMode.isSome := by rw [large]; rfl
  have firsts := parts.firsts some out hout
  have size : out.size = 16 := wht_size hout
  have all := array_each hsquares
  have place : 16 * row + column < 256 := by omega
  have hk : 4 * (row / 4) + column / 4 < 16 := by omega
  have hj : 4 * (row % 4) + column % 4 < 16 := by omega
  have there : 4 * (row / 4) + column / 4 < ((residue.y.map fun levels => Block.of 1 levels steps.mean steps.waves).zip out).size := by simp [sixteen, size, hk]
  have square := all.2 _ there
  have big := parts.changed _ hk
  have same : numbers steps mb residue m.firsts (4 * (row / 4) + column / 4) =
      (Block.of 1 residue.y[4 * (row / 4) + column / 4]! steps.mean steps.waves).products.set! 0 out[4 * (row / 4) + column / 4]! := by
    unfold numbers
    rw [if_pos some, firsts _ hk]
  rw [same] at big
  simp only [note_plane]
  rw [draw_inside canvas _ _ hw hh (by omega) (by omega) hcolumn hrow, predict_next (by decide) near, parts.large mode large column row hcolumn hrow]
  have value (f : Fin 256 → Int) : (Array.ofFn f)[16 * row + column]! = f ⟨16 * row + column, place⟩ := by simp [getElem!_def, place]
  rw [value]
  dsimp only
  rw [show (16 * row + column) / 16 = row by omega, show (16 * row + column) % 16 = column by omega]
  have give := big.sample (by simp [of_size]) (by
    have := square
    simp only [Array.getElem_zip, Array.getElem_map] at this
    rw [getElem!_pos residue.y _ (by omega), getElem!_pos out _ (by omega)]
    exact this) (around_le (fun k => s.above (i % w) k) (fun k => s.left k) s.corner (i / w != 0) (i % w != 0) 16 mode (16 * row + column)) hj
  rw [← give]
  cases h : m.any
  · rw [if_neg (by simp), parts.without h _ _ hk hj, clamp_same (around_le _ _ _ _ _ _ _ _)]
  · rw [if_pos rfl]

/-- Block k behind those before it -/
theorem small_step (parts : LightAt w i steps mb residue s m drawn) (small : mb.yMode = none) (hi : i < w * h) {k : Nat} (hk : k < 16) {a c : Canvas}
    (hw : a.plane.w = 16 * w) (hh : a.plane.h = 16 * h) (near : NextTo 16 w i a.plane s)
    (old : ∀ column row, column < 16 → row < 16 → 4 * (row / 4) + column / 4 < k → a.plane.at (16 * (i % w) + column) (16 * (i / w) + row) = drawn column row)
    {square : Array Int} (made : inverseDct (Block.of 0 residue.y[k]! steps.mean steps.waves).products = .ok square)
    (last : c.plane = (a.draw (16 * (i % w) + 4 * (k % 4)) (16 * (i / w) + 4 * (k / 4)) 4 (predictInMacroblock a.plane (16 * (i % w)) (16 * (i / w)) k mb.bModes[k]!) square).plane) :
    Stays (16 * w) (16 * h) 16 (16 * (i % w)) (16 * (i / w)) a c ∧
      ∀ column row, column < 16 → row < 16 → 4 * (row / 4) + column / 4 < k + 1 → c.plane.at (16 * (i % w) + column) (16 * (i / w) + row) = drawn column row := by
  have wide : 0 < w := Nat.pos_of_ne_zero fun z => by simp [z] at hi
  have hc : i % w < w := Nat.mod_lt i wide
  have hr : i / w < h := by rw [Nat.div_lt_iff_lt_mul wide, Nat.mul_comm]; exact hi
  have number : numbers steps mb residue m.firsts k = (Block.of 0 residue.y[k]! steps.mean steps.waves).products := by
    unfold numbers
    rw [if_neg (by rw [small]; decide)]
  generalize ep : predictInMacroblock a.plane (16 * (i % w)) (16 * (i / w)) k mb.bModes[k]! = p at last
  have right : 16 * (i % w) + 4 * (k % 4) + 4 ≤ 16 * w := by clear last made near old parts; omega
  have below : 16 * (i / w) + 4 * (k / 4) + 4 ≤ 16 * h := by clear last made near old parts; omega
  have one := draw_stays a p square hw hh right below
  have within {c r : Nat} (hc : c < 4) (hr : r < 4) := draw_inside a p square hw hh right below hc hr
  generalize a.draw (16 * (i % w) + 4 * (k % 4)) (16 * (i / w) + 4 * (k / 4)) 4 p square = d at last one within
  unfold Stays at one ⊢
  rw [last]
  refine ⟨⟨one.1, fun x y hx hy no => one.2 x y hx hy (by omega)⟩, fun column row hcolumn hrow inside => ?_⟩
  by_cases here : 4 * (row / 4) + column / 4 = k
  · have hx : 4 * (k % 4) + column % 4 = column := by omega
    have hy : 4 * (k / 4) + row % 4 = row := by omega
    have look := neighbours_right a.plane w h i k s mb.bModes[k]! hi hw hh near hk
    dsimp only at look
    rw [neighbours_same (b := fun column row => (drawn column row : Int)) hk fun c r hc hr before => by exact_mod_cast old c r hc hr before, ep] at look
    have hj : 4 * (row % 4) + column % 4 < 16 := by omega
    have mine := parts.small small k (4 * (row % 4) + column % 4) hk hj
    dsimp only at mine
    rw [show (4 * (row % 4) + column % 4) % 4 = column % 4 by omega, show (4 * (row % 4) + column % 4) / 4 = row % 4 by omega, hx, hy, ← look] at mine
    have inner := within (c := column % 4) (r := row % 4) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    rw [Nat.add_assoc, Nat.add_assoc, hx, hy] at inner
    rw [inner, mine]
    have big := parts.changed k hk
    rw [number] at big
    exact (big.sample (of_size _ _ _ _) made (by rw [look]; exact subblock_le _ _ _ _ _) hj).symm
  · rw [one.2 _ _ (by omega) (by omega) (by omega)]
    exact old column row hcolumn hrow (by omega)

/-- A macroblock with small predictions, each of which needs the blocks before it -/
theorem small_parts (parts : LightAt w i steps mb residue s m drawn) (small : mb.yMode = none)
    (hi : i < w * h) {canvas next : Canvas} (hw : canvas.plane.w = 16 * w) (hh : canvas.plane.h = 16 * h) (near : NextTo 16 w i canvas.plane s)
    (e : drawY steps mb residue (16 * (i % w)) (16 * (i / w)) canvas = .ok next) :
    ∀ column row, column < 16 → row < 16 → next.plane.at (16 * (i % w) + column) (16 * (i / w) + row) = drawn column row := by
  unfold drawY at e
  rw [small] at e
  dsimp only at e
  have all : ∀ count, count ≤ 16 → ∀ c : Canvas, (List.range count).foldlM (init := canvas) (fun canvas k => do
        let block := Block.of 0 residue.y[k]! steps.mean steps.waves
        let square ← inverseDct block.products
        let prediction := predictInMacroblock canvas.plane (16 * (i % w)) (16 * (i / w)) k mb.bModes[k]!
        return (canvas.draw (16 * (i % w) + 4 * (k % 4)) (16 * (i / w) + 4 * (k / 4)) 4 prediction square).note 4 prediction) = .ok c →
      Stays (16 * w) (16 * h) 16 (16 * (i % w)) (16 * (i / w)) canvas c ∧
        ∀ column row, column < 16 → row < 16 → 4 * (row / 4) + column / 4 < count → c.plane.at (16 * (i % w) + column) (16 * (i / w) + row) = drawn column row := by
    intro count
    induction count with
    | zero =>
      intro _ c e
      simp only [List.range_zero, List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at e
      subst e
      exact ⟨⟨⟨hw, hh⟩, fun _ _ _ _ _ => rfl⟩, fun _ _ _ _ no => absurd no (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro less c e
      obtain ⟨a, first, last⟩ := does_last e
      obtain ⟨stays, old⟩ := ih (by omega) a first
      simp only [bind, Except.bind] at last
      split at last
      · simp at last
      next square made =>
      simp only [pure, Except.pure, Except.ok.injEq] at last
      have next := small_step parts small hi (by omega) stays.1.1 stays.1.2 (near.stays (by decide) hi stays) old made (c := c) (by rw [← last, note_plane])
      exact ⟨stays.trans next.1, next.2⟩
  exact fun column row hcolumn hrow => (all 16 (Nat.le_refl _) next e).2 column row hcolumn hrow (by omega)

theorem light_parts (sixteen : residue.y.size = 16) (parts : LightAt w i steps mb residue s m drawn)
    (hi : i < w * h) {canvas next : Canvas} (hw : canvas.plane.w = 16 * w) (hh : canvas.plane.h = 16 * h) (near : NextTo 16 w i canvas.plane s)
    (e : drawY steps mb residue (16 * (i % w)) (16 * (i / w)) canvas = .ok next) :
    ∀ column row, column < 16 → row < 16 → next.plane.at (16 * (i % w) + column) (16 * (i / w) + row) = drawn column row := by
  cases mode : mb.yMode with
  | some _ => exact large_parts sixteen parts mode hi hw hh near e
  | none => exact small_parts parts mode hi hw hh near e

/-- One of the colors: a single prediction, and four blocks of changes -/
theorem color_parts {mode : MbMode} {levels : Array Levels}
    (parts : ColorParts steps mode levels (i / w != 0) (i % w != 0) (fun k => s.above (i % w) k) (fun k => s.left k) s.corner m drawn)
    (hi : i < w * h) {canvas next : Canvas} (hw : canvas.plane.w = 8 * w) (hh : canvas.plane.h = 8 * h) (near : NextTo 8 w i canvas.plane s)
    (e : drawColor steps mode levels (8 * (i % w)) (8 * (i / w)) canvas = .ok next) :
    ∀ column row, column < 8 → row < 8 → next.plane.at (8 * (i % w) + column) (8 * (i / w) + row) = drawn column row := by
  have wide : 0 < w := Nat.pos_of_ne_zero fun z => by simp [z] at hi
  have hc : i % w < w := Nat.mod_lt i wide
  have hr : i / w < h := by rw [Nat.div_lt_iff_lt_mul wide, Nat.mul_comm]; exact hi
  unfold drawColor at e
  rw [predict_next (by decide) near] at e
  have small := around_le (fun k => s.above (i % w) k) (fun k => s.left k) s.corner (i / w != 0) (i % w != 0) 8 mode
  have made := parts.large
  generalize around (fun k => (s.above (i % w) k : Int)) (fun k => (s.left k : Int)) s.corner (i / w != 0) (i % w != 0) 8 mode = prediction at e small made
  have all : ∀ count, count ≤ 4 → ∀ c : Canvas, (List.range count).foldlM (init := canvas.note 8 prediction) (fun canvas k => do
        let block := Block.of 0 levels[k]! steps.colorMean steps.colorWaves
        let residue ← inverseDct block.products
        return canvas.draw (8 * (i % w) + 4 * (k % 2)) (8 * (i / w) + 4 * (k / 2)) 4 (square prediction 8 k) residue) = .ok c →
      (c.plane.w = 8 * w ∧ c.plane.h = 8 * h) ∧
        ∀ column row, column < 8 → row < 8 → 2 * (row / 4) + column / 4 < count → c.plane.at (8 * (i % w) + column) (8 * (i / w) + row) = drawn column row := by
    intro count
    induction count with
    | zero =>
      intro _ c e
      simp only [List.range_zero, List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at e
      subst e
      exact ⟨by rw [note_plane]; exact ⟨hw, hh⟩, fun _ _ _ _ no => absurd no (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro less c e
      obtain ⟨a, first, last⟩ := does_last e
      obtain ⟨sizes, old⟩ := ih (by omega) a first
      simp only [bind, Except.bind] at last
      split at last
      · simp at last
      next change hchange =>
      simp only [pure, Except.pure, Except.ok.injEq] at last
      have right : 8 * (i % w) + 4 * (k % 2) + 4 ≤ 8 * w := by omega
      have below : 8 * (i / w) + 4 * (k / 2) + 4 ≤ 8 * h := by omega
      have one := draw_stays a (square prediction 8 k) change sizes.1 sizes.2 right below
      have within {c r : Nat} (hc : c < 4) (hr : r < 4) := draw_inside a (square prediction 8 k) change sizes.1 sizes.2 right below hc hr
      rw [last] at one within
      refine ⟨one.1, fun column row hcolumn hrow inside => ?_⟩
      by_cases here : 2 * (row / 4) + column / 4 = k
      · have hx : 4 * (k % 2) + column % 4 = column := by omega
        have hy : 4 * (k / 2) + row % 4 = row := by omega
        have hj : 4 * (row % 4) + column % 4 < 16 := by omega
        have inner := within (c := column % 4) (r := row % 4) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
        rw [Nat.add_assoc, Nat.add_assoc, hx, hy] at inner
        have place : (square prediction 8 k)[4 * (row % 4) + column % 4]! = prediction[8 * row + column]! := by
          unfold square
          simp only [getElem!_def, Array.getElem?_ofFn, hj, dite_true]
          rw [show 8 * (4 * (k / (8 / 4)) + (4 * (row % 4) + column % 4) / 4) + 4 * (k % (8 / 4)) + (4 * (row % 4) + column % 4) % 4 = 8 * row + column by omega]
        rw [inner, place, made column row hcolumn hrow, here]
        have big := (parts.changed k (by omega)).sample (of_size _ _ _ _) hchange (small (8 * row + column)) hj
        rw [← big]
        cases h : m.any
        · rw [if_neg (by simp), parts.without h _ _ (by omega) hj, clamp_same (small _)]
        · rw [if_pos rfl]
      · rw [one.2 _ _ (by omega) (by omega) (by omega)]
        exact old column row hcolumn hrow (by omega)
  exact fun column row hcolumn hrow => (all 4 (Nat.le_refl _) next e).2 column row hcolumn hrow (by omega)

end

end Kotsubu.Spec.Vp8.Drawn
