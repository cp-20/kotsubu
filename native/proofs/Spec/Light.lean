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
