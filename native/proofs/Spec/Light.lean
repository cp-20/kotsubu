import Spec.Numbers

/-! # What pixels look like

Files have colors and alpha. What one sees is light: the pixel adds some, and holds back
a part of what is behind it. -/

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

/- ---- Pixels with 8 bits ---- -/

/-- The pixel for this light. Every number is the nearest level: alpha, and the colors
    as they are before they get multiplied with alpha. -/
def Light.color (p : Light) : Color :=
  let level (x : Rat) : UInt8 := nearest (x * 255 / p.a)
  ⟨level p.r, level p.g, level p.b, nearest p.a⟩

#guard (Light.mk 0 (1 / 2) 1 1).color == ⟨0, 128, 255, 1⟩

/-- Is this the pixel for a light which is almost p? Each number of p may be wrong by as
    much as the one of `off`. Some sums are no light: they can have less than nothing, or
    more than alpha. Then the nearest possible level counts.

    So there has to be an amount of alpha for which every number of the pixel is the nearest
    level: the one of alpha itself, and the three colors divided by it. Each level has a lower
    and an upper limit for this amount, except for 255 and 0. Such an amount exists if no
    lower limit is above an upper one. -/
def Color.stands (c : Color) (p off : Light) : Bool :=
  let colors := [(c.r, p.r, off.r), (c.g, p.g, off.g), (c.b, p.b, off.b)]
  let least := [p.a - off.a, c.a.toNat - 1 / 2] ++ colors.map fun (level, x, e) =>
    if level = 255 then 0 else 255 * (x - e) / (level.toNat + 1 / 2)
  let most := [p.a + off.a, if c.a = 255 then p.a + off.a else c.a.toNat + 1 / 2] ++ colors.map fun (level, x, e) =>
    if level = 0 then p.a + off.a else 255 * (x + e) / (level.toNat - 1 / 2)
  if c.a = 0 then p.a - off.a ≤ 1 / 2 else least.all fun low => most.all fun high => low ≤ high

/-- A pixel in front of another one, with 8 bits again. A pixel in front of itself keeps
    its color, and one without alpha changes nothing.

    So a screen has 8 bits after each frame of an animation, as in browsers. What is lost
    by rounding can add up if many translucent frames lie in front of each other.

    PNG (13.16) and RFC 9649 (2.7.1.1) would rather mix amounts of light, for which one has
    to undo the encoding of the samples first: white with alpha 128 on black then becomes
    188 and not 128. But browsers mix the samples as they are, and so does everything that
    was made for them. -/
def Color.over (p q : Color) : Color := if p.a = 0 then q else (p.light.over q.light).color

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
