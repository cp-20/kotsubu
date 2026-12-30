import Spec.AnimationDisplay
import Spec.GifPlacesProof

/-! # Straight alpha in a PNG or WebP frame

Compare the integer weights in over.h with Color.over. Only the high
byte is alpha. Each other byte satisfies the same equation, so reversing
red and blue before the operation or after it makes no difference. -/

namespace Kotsubu.Spec.AnimationMix

def rest (a b : Nat) := b * (255 - a)
def weight (a b : Nat) := a * 255 + rest a b
def amount (a b x y : Nat) := x * (a * 255) + y * rest a b
def level (a b x y : Nat) : UInt8 :=
  ((amount a b x y + weight a b / 2) / weight a b).toUInt8

theorem weight_bounds {a b : Nat} (pos : 0 < a) (ha : a ≤ 255) (hb : b ≤ 255) :
    0 < weight a b ∧ weight a b ≤ 65025 := by
  have bound := Nat.mul_le_mul_right (255 - a) hb
  unfold weight rest
  omega

theorem amount_bound {x y : Nat} (a b : Nat) (hx : x ≤ 255) (hy : y ≤ 255) :
    amount a b x y ≤ 255 * weight a b := by
  rw [weight, Nat.mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hx) (Nat.mul_le_mul_right _ hy)

/-- The half in the integer numerator includes an exact tie. -/
theorem quotient {n d : Nat} {v : Rat} (pos : 0 < d) (fit : n ≤ 255 * d)
    (scaled : v * (d : Rat) = (n : Rat)) : nearest v = ((n + d / 2) / d).toUInt8 := by
  have positive := Rat.natCast_pos.mpr pos
  have bounded := Rat.natCast_le_natCast.mpr fit
  rw [Rat.natCast_mul, Rat.natCast_ofNat] at bounded
  have nonneg := Rat.natCast_nonneg (a := n)
  have lo : 0 ≤ v := Rat.le_of_mul_le_mul_right (by grind) positive
  have hi : v ≤ 255 := Rat.le_of_mul_le_mul_right (by grind) positive
  have inside : clamp 0 255 v = v := by rw [clamp, Rat.max_def, Rat.min_def]; grind
  rw [nearest, inside]
  change UInt8.ofNat (AnimationTime.rounded v) = _
  rw [AnimationTime.fraction v n d pos scaled, ← Nat.div_div_eq_div_mul,
    Nat.mul_add_div (by decide : 0 < 2)]

def opacity (a b : Nat) : Rat := (a : Rat) + (1 - (a : Rat) / 255) * b

theorem rest_eq {a : Nat} (b : Nat) (ha : a ≤ 255) :
    (rest a b : Rat) = b * (255 - (a : Rat)) := by
  have sum : ((255 - a : Nat) : Rat) + (a : Rat) = 255 := by
    rw [← Rat.natCast_add, Nat.sub_add_cancel ha, Rat.natCast_ofNat]
  rw [rest, Rat.natCast_mul]
  grind

theorem opacity_eq {a : Nat} (b : Nat) (ha : a ≤ 255) :
    opacity a b * 255 = (weight a b : Rat) := by
  rw [opacity, weight, Rat.natCast_add, Rat.natCast_mul, Rat.natCast_ofNat, rest_eq b ha]
  grind

theorem channel {a b x y : Nat} (pos : 0 < a) (ha : a ≤ 255) (hb : b ≤ 255)
    (hx : x ≤ 255) (hy : y ≤ 255) :
    nearest (((x : Rat) * a / 255 + (1 - (a : Rat) / 255) * (y * (b : Rat) / 255)) * 255 /
      opacity a b) = level a b x y := by
  have positive := (weight_bounds pos ha hb).1
  have nonzero : opacity a b ≠ 0 := by
    have gt := Rat.natCast_pos.mpr positive
    rw [← opacity_eq b ha] at gt
    grind
  apply quotient positive (amount_bound a b hx hy)
  rw [← opacity_eq b ha, ← Rat.mul_assoc, Rat.div_mul_cancel nonzero, amount, Rat.natCast_add,
    Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_ofNat, Rat.natCast_mul, rest_eq b ha]
  grind

/-- The sum is in 255ths of a unit of alpha. -/
theorem alpha {a b : Nat} (pos : 0 < a) (ha : a ≤ 255) (hb : b ≤ 255) :
    nearest (opacity a b) = ((weight a b + 127) / 255).toUInt8 := by
  apply quotient (show 0 < 255 by decide) (weight_bounds pos ha hb).2
  rw [Rat.natCast_ofNat, opacity_eq b ha]

def composite (p q : Color) : Color :=
  if p.a = 0 then q else
  let a := p.a.toNat
  let b := q.a.toNat
  ⟨level a b p.r.toNat q.r.toNat, level a b p.g.toNat q.g.toNat, level a b p.b.toNat q.b.toNat,
    ((weight a b + 127) / 255).toUInt8⟩

theorem agrees (p q : Color) : p.over q = composite p q := by
  have small (c : UInt8) : c.toNat ≤ 255 := by have := c.toNat_lt; omega
  by_cases clear : p.a = 0
  · simp [Color.over, composite, clear]
  have pos : 0 < p.a.toNat := by
    apply Nat.pos_of_ne_zero
    intro h
    exact clear (UInt8.toNat_inj.mp h)
  simp only [Color.over, composite, clear, ite_false, Color.light, Light.over, Light.color]
  have eq (x y : UInt8) := channel pos (small _) (small q.a) (small x) (small y)
  have al := alpha pos (small _) (small q.a)
  unfold opacity at eq al
  rw [eq p.r q.r, eq p.g q.g, eq p.b q.b, al]

/-- Hidden RGB in an entirely transparent pixel is immaterial. -/
def visible (p : Color) : Color := if p.a = 0 then default else p

theorem same {p q : Color} : p.same q = true ↔ visible p = visible q := by
  simp only [Color.same, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, visible]
  by_cases hp : p.a = 0 <;> by_cases hq : q.a = 0
  · simp [hp, hq]
  · have nq : (default : Color) ≠ q := by intro h; subst q; exact hq rfl
    simp [hp, hq, nq]
    grind
  · have np : p ≠ (default : Color) := by intro h; subst p; exact hp rfl
    simp [hp, hq, np]
    grind
  · simp [hp, hq]

theorem over_empty (p q : Color) (clear : q.a = 0) : visible (p.over q) = visible p := by
  by_cases top : p.a = 0
  · simp [Color.over, top, visible, clear]
  have pos : 0 < p.a.toNat * 255 := by
    have nz : p.a.toNat ≠ 0 := fun h => top (UInt8.toNat_inj.mp h)
    omega
  have eq (x : Nat) : (x * (p.a.toNat * 255) + p.a.toNat * 255 / 2) / (p.a.toNat * 255) = x := by
    rw [Nat.mul_comm x, Nat.mul_add_div pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have alpha : (p.a.toNat * 255 + 127) / 255 = p.a.toNat := by omega
  rw [agrees]
  simp only [composite, top, ite_false, level, amount, weight, rest, clear, UInt8.toNat_zero,
    Nat.zero_mul, Nat.mul_zero, Nat.add_zero, eq, alpha]
  simp

/-- The scalar and packed paths can both skip blending in these cases. -/
def paint (blend : Bool) (p q : Color) :=
  if !blend then visible p
  else if p.a = 0 then q
  else if p.a = 255 ∨ q.a = 0 then visible p
  else visible (composite p q)

theorem paint_right (blend : Bool) (p q : Color) :
    paint blend p (visible q) = visible (if blend then p.over q else p) := by
  cases blend
  · rfl
  by_cases top : p.a = 0
  · simp [paint, Color.over, top]
  by_cases under : q.a = 0
  · have blank : (visible q).a = 0 := by rw [visible, ite_eq_left under]; rfl
    simp [paint, top, blank, over_empty p q under]
  have same : visible q = q := ite_eq_right under
  by_cases full : p.a = 255
  · simp [paint, full, GifPlaces.over_opaque p q full]
  simp [paint, top, same, under, full, agrees]

theorem alone (p q : Color) (ok : p.a = 255 ∨ q.a = 0) :
    paint true p (visible q) = paint false p (visible q) := by
  rw [paint_right, paint_right, ite_eq_left rfl, ite_eq_right (by decide)]
  rcases ok with top | bottom
  · rw [GifPlaces.over_opaque p q top]
  · exact over_empty _ _ bottom

end Kotsubu.Spec.AnimationMix

namespace Kotsubu.Spec.AnimationCanvas

open AnimationMix

def sample (x y : Nat) (picture : Picture) : Color := visible (picture.at x y)

/-- The choice for one position on the canvas. The frame index is
    relative to the top left corner of the rectangle. -/
def draw (x y : Nat) (s : Step) (frame : Picture) (old : Color) : Color :=
  if s.place.has x y then
    paint s.front (frame.at (x - s.place.x) (y - s.place.y)) old
  else old

def leave (x y : Nat) (s : Step) (old shown : Color) : Color :=
  if s.place.has x y then
    match s.after with
    | .keep => shown
    | .clear => default
    | .restore => old
  else shown

def sequence (x y : Nat) : List Step → List Picture → Color → List Color
  | s :: ss, f :: fs, old =>
    let shown := draw x y s f old
    shown :: sequence x y ss fs (leave x y s old shown)
  | _, _, _ => []

variable {x y : Nat} {before : Picture}

theorem drawn (s : Step) (frame : Picture) (hx : x < before.w) (hy : y < before.h) :
    sample x y (s.show frame before) = draw x y s frame (sample x y before) := by
  simp only [sample, draw, Step.show, GifPlaces.make_at, ite_eq_left (And.intro hx hy)]
  split
  · exact (paint_right _ _ _).symm
  · rfl

theorem unchanged (s : Step) (frame : Picture) (hx : x < before.w) (hy : y < before.h)
    (outside : s.place.has x y = false) :
    sample x y (s.show frame before) = sample x y before := by
  rw [drawn _ _ hx hy, draw, ite_eq_right (by simp [outside])]

theorem disposal (s : Step) (frame : Picture) (hx : x < before.w) (hy : y < before.h) :
    let shown := s.show frame before
    sample x y (s.leave before shown) = leave x y s (sample x y before) (sample x y shown) := by
  dsimp only
  have across : x < (s.show frame before).w := hx
  have down : y < (s.show frame before).h := hy
  cases way : s.after <;> cases hit : s.place.has x y
  all_goals first
    | (simp only [Step.leave, way, leave, hit, Bool.false_eq_true, ite_false, ite_true]; exact (unchanged s frame hx hy hit).symm)
    | (simp only [Step.leave, way, leave, hit, Bool.false_eq_true, ite_false, ite_true, sample, GifPlaces.make_at, ite_eq_left (And.intro across down)] <;> rfl)

/-- There is no previous displayed frame before the first APNG step.
    Restoring the initial transparent canvas and clearing the rectangle
    therefore have the same result. -/
theorem first_previous (x y : Nat) (s : Step) (shown : Color) :
    leave x y { s with after := .restore } default shown =
      leave x y { s with after := .clear } default shown := by rfl

theorem screens_at (steps : List Step) (frames : List Picture) (hx : x < before.w) (hy : y < before.h) :
    (screens steps frames before).map (sample x y) =
      sequence x y steps frames (sample x y before) := by
  induction steps generalizing frames before with
  | nil => rfl
  | cons s ss ih =>
    cases frames with
    | nil => rfl
    | cons f fs =>
      let next := s.leave before (s.show f before)
      have across : x < next.w := by unfold next Step.leave; cases s.after <;> exact hx
      have down : y < next.h := by unfold next Step.leave; cases s.after <;> exact hy
      rw [screens, List.map_cons, sequence, ih fs across down, disposal _ _ hx hy, drawn _ _ hx hy]

/-- A reader and an animation writer associate each visible sample with
    the same duration, even across zeros and capped delays. -/
theorem presentation {movie : Movie} {times : List Nat}
    (clock : AnimationTime.Sequence movie.kind 0 movie.steps times)
    (frames : List Picture) (hx : x < before.w) (hy : y < before.h) :
    (sequence x y movie.steps frames (sample x y before)).zip times =
      ((screens movie.steps frames before).map (sample x y)).zip (MovieRight.millis movie) := by
  rw [screens_at _ _ hx hy, clock.movie]

/-- info: 'Kotsubu.Spec.AnimationCanvas.presentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms presentation

end Kotsubu.Spec.AnimationCanvas
