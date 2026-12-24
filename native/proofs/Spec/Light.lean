import Spec.Numbers

/-! # What pixels look like

Two pictures are alike if nobody sees a difference of more than a few levels in
front of any background. The definitions of right results need just this one
measure: it includes the colors, alpha, and that hidden colors don't matter. -/

namespace Kotsubu.Spec

/-- What a pixel does to the light: it adds these colors, from 0 to 255, and
    holds back what is behind it, from 0 for nothing to 255 for everything. In
    these numbers, mixing pixels means taking averages. -/
structure Light where
  r : Rat
  g : Rat
  b : Rat
  a : Rat
  deriving Repr, DecidableEq

/-- A transparent pixel -/
instance : Inhabited Light := ⟨0, 0, 0, 0⟩

def Light.solid (r g b : Rat) : Light := ⟨r, g, b, 255⟩

/-- A pixel of a file -/
def Color.light (c : Color) : Light :=
  let a : Rat := c.a.toNat
  ⟨c.r.toNat * a / 255, c.g.toNat * a / 255, c.b.toNat * a / 255, a⟩

/-- What both show if the first one is in front -/
def Light.over (p q : Light) : Light :=
  let open' := 1 - p.a / 255
  ⟨p.r + open' * q.r, p.g + open' * q.g, p.b + open' * q.b, p.a + open' * q.a⟩

/-- Do they look the same up to t levels? The difference changes evenly from a
    black to a white background, so it's enough to look at both ends. -/
def Light.near (t : Rat) (p q : Light) : Bool :=
  [solid 0 0 0, solid 255 255 255].all fun behind =>
    let u := p.over behind
    let v := q.over behind
    distance u.r v.r ≤ t && distance u.g v.g ≤ t && distance u.b v.b ≤ t

/-- The same for all pixels of two pictures -/
def near (t : Rat) (p q : Grid Light) : Bool := p.both (Light.near t) q

/- ---- Pixels with 8 bits ---- -/

/-- Does this pixel stand for that light? Alpha may be wrong by so many levels, and
    the colors by so many, before they are multiplied with alpha. -/
def Color.stands (alpha color : Rat) (c : Color) (p : Light) : Bool :=
  distance c.a.toNat p.a ≤ alpha && (c.a = 0 ||
    [(c.r, p.r), (c.g, p.g), (c.b, p.b)].all fun (level, x) => distance level.toNat (x * 255 / p.a) ≤ color)

/-- A pixel in front of another one, with 8 bits again: every number is the nearest
    one to the exact mixture, and the larger one of two. A pixel in front of itself
    keeps its color, and nothing in front of it changes it if alpha is 0. So errors
    can't add up over many frames. -/
def Color.over (p q : Color) : Color :=
  if p.a = 0 then q else
    let mixed := p.light.over q.light
    let level (x : Rat) : UInt8 := .ofNat (x + 1 / 2).floor.toNat
    ⟨level (mixed.r * 255 / mixed.a), level (mixed.g * 255 / mixed.a), level (mixed.b * 255 / mixed.a), level mixed.a⟩

#guard Color.over ⟨255, 255, 255, 3⟩ ⟨0, 0, 0, 0⟩ == ⟨255, 255, 255, 3⟩
#guard Color.over ⟨0, 0, 0, 1⟩ ⟨0, 0, 0, 255⟩ == ⟨0, 0, 0, 255⟩
#guard Color.over ⟨255, 0, 9, 128⟩ ⟨0, 255, 9, 128⟩ == ⟨170, 85, 9, 192⟩

/- ---- Turned pictures ---- -/

/-- The picture as it's meant to be seen, for an EXIF orientation from 1 to 8
    (Exif 2.32, 4.6.4 A, tag 274) -/
def turned [Inhabited α] (orientation : Nat) (g : Grid α) : Grid α :=
  let right := g.w - 1
  let bottom := g.h - 1
  match orientation with
  | 2 => .make g.w g.h fun x y => g.at (right - x) y
  | 3 => .make g.w g.h fun x y => g.at (right - x) (bottom - y)
  | 4 => .make g.w g.h fun x y => g.at x (bottom - y)
  | 5 => .make g.h g.w fun x y => g.at y x
  | 6 => .make g.h g.w fun x y => g.at y (bottom - x)
  | 7 => .make g.h g.w fun x y => g.at (right - y) (bottom - x)
  | 8 => .make g.h g.w fun x y => g.at (right - y) x
  | _ => g

end Kotsubu.Spec
