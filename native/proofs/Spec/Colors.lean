import Spec.Resize

/-! # Colors in files

JPEG and lossy WebP files don't store red, green and blue, but brightness and
two differences of colors. Often these have only half as many samples in each
direction. -/

namespace Kotsubu.Spec

/-- Brightness, and how much more blue and red there is. All of them go from 0
    to 255. No difference is 128. -/
structure Ycc where
  y : Rat
  cb : Rat
  cr : Rat
  deriving Repr, DecidableEq

instance : Inhabited Ycc := ⟨0, 128, 128⟩

/-- JFIF 1.02, "Conversion to and from RGB" -/
def Light.ycc (p : Light) : Ycc :=
  let y := 0.299 * p.r + 0.587 * p.g + 0.114 * p.b
  ⟨y, 128 + (p.b - y) / 1.772, 128 + (p.r - y) / 1.402⟩

/-- The other direction. Some values are no colors, and are replaced by the
    nearest one. -/
def Ycc.light (c : Ycc) : Light :=
  let r := c.y + 1.402 * (c.cr - 128)
  let b := c.y + 1.772 * (c.cb - 128)
  let g := (c.y - 0.299 * r - 0.114 * b) / 0.587
  .solid (clamp 0 255 r) (clamp 0 255 g) (clamp 0 255 b)

/-- WebP uses the smaller range of video (ITU-R BT.601): from 16 to 235 for
    brightness, and from 16 to 240 for differences. -/
def Ycc.video (c : Ycc) : Ycc :=
  ⟨16 + c.y * 219 / 255, 128 + (c.cb - 128) * 224 / 255, 128 + (c.cr - 128) * 224 / 255⟩

def Ycc.full (c : Ycc) : Ycc :=
  ⟨(c.y - 16) * 255 / 219, 128 + (c.cb - 128) * 255 / 224, 128 + (c.cr - 128) * 255 / 224⟩

/- ---- What a decoder may do ---- -/

/-- A number that a decoder knows up to rounding: anything from `low` to `high` -/
structure Span where
  low : Rat
  high : Rat
  deriving Repr, DecidableEq, Inhabited

/-- The nearest whole number. In the middle between two of them, both are possible. -/
def Span.whole (s : Span) : Span := ⟨(s.low - 1 / 2).ceil, (s.high + 1 / 2).floor⟩

#guard [100, 100.25, 100.5, 100.75].map (fun x => (Span.mk x x).whole) == [⟨100, 100⟩, ⟨100, 100⟩, ⟨100, 101⟩, ⟨101, 101⟩]

/-- A color up to rounding -/
structure Shade where
  r : Span
  g : Span
  b : Span
  deriving Repr, DecidableEq, Inhabited

/-- The color for brightness and differences. A decoder rounds these to whole numbers first,
    and has whole coefficients. So the level that it takes is up to 0.54 from the exact color
    of its whole numbers, and not only 1 / 2. This is so for all 2^24 of them, for our code
    and libwebp's. -/
def shaded (y cb cr : Span) : Shade :=
  -- There is more red for a larger cr, more blue for a larger cb, and less green for both.
  let least := (Ycc.mk y.low cb.low cr.low).light
  let most := (Ycc.mk y.high cb.high cr.high).light
  let green (y : Rat) (cb cr : Rat) := (Ycc.mk y cb cr).light.g
  let wide (low high : Rat) : Span := ⟨low - 0.04, high + 0.04⟩
  ⟨wide least.r most.r, wide (green y.low cb.high cr.high) (green y.high cb.low cr.low), wide least.b most.b⟩

/-- Inks for printing: each one holds back light, and black holds back all
    colors. Adobe's programs store what remains, and not the amount of ink. -/
def printed (inverted : Bool) (c m y k : Span) : Shade :=
  let rest (ink : Span) : Span := if inverted then ink else ⟨255 - ink.high, 255 - ink.low⟩
  let color (ink : Span) : Span := ⟨(rest ink).low * (rest k).low / 255, (rest ink).high * (rest k).high / 255⟩
  ⟨color c, color m, color y⟩

/-- Has a pixel this color? Each number is the nearest level. -/
def Color.shows (c : Color) (s : Shade) : Bool :=
  [(c.r, s.r), (c.g, s.g), (c.b, s.b)].all fun (level, span) =>
    span.low - 1 / 2 ≤ level.toNat && level.toNat ≤ span.high + 1 / 2

/- ---- Samples for several pixels ---- -/

/-- Which samples of a row or column with n of them make sample i of a row that
    is `times` as long. Decoders may repeat samples. If there are twice as many,
    they may also make smooth steps: then a new sample has 3 / 4 of the nearest
    old one, and 1 / 4 of the next one on its side.

    So each sample is in the middle of the pixels that it stands for, also the last
    one of a picture with an odd size: encoders take the mean of whole groups of
    pixels, and repeat the pixels at the edge for the last ones. If one takes the
    formula of JFIF (T.871, clause 9) literally, 3 samples for 5 pixels would be a
    bit closer to each other. No encoder and no decoder does that. -/
def enlarged (n times : Nat) (smooth : Bool) (i : Nat) : List (Nat × Rat) :=
  let near := i / times
  if smooth && times == 2 then
    [(near, 3 / 4), (if i % 2 = 0 then near - 1 else min (near + 1) (n - 1), 1 / 4)]
  else [(near, 1)]

/-- A sample of a plane with fewer samples than the picture has pixels -/
def Grid.sample (g : Grid Rat) (across down : Nat) (smooth : Bool) (x y : Nat) : Rat :=
  total ((enlarged g.h down smooth y).map fun (row, w) =>
    w * total ((enlarged g.w across smooth x).map fun (column, v) => v * g.at column row))

def Grid.exact (g : Grid UInt8) : Grid Rat := g.map fun v => (v.toNat : Rat)

end Kotsubu.Spec
