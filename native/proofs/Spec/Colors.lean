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

/-- The whole numbers that a decoder can have instead of this one: the nearest one, and others
    that are up to `more` farther away than 1 / 2. In the middle between two whole numbers, both
    are the nearest one. -/
def near (x : Rat) (more : Rat := 0) : List Int :=
  let first := (x - 1 / 2 - more).ceil
  (List.range ((x + 1 / 2 + more).floor + 1 - first).toNat).map fun (i : Nat) => first + i

#guard [100, 100.25, 100.5, 100.75].map (near ·) == [[100], [100], [100, 101], [101]] && near 100.47 0.04 == [100, 101]

/-- All ways to take one member of each list -/
def choices : List (List α) → List (List α)
  | [] => [[]]
  | values :: others => values.flatMap fun value => (choices others).map (value :: ·)

#guard choices [[1, 2], [3], [4, 5]] == [[1, 3, 4], [1, 3, 5], [2, 3, 4], [2, 3, 5]]

/-- The levels that a pixel can have for each of its colors -/
structure Shade where
  r : List Int
  g : List Int
  b : List Int
  deriving Repr, DecidableEq, Inhabited

/-- The color for the brightness and differences that a decoder has. Its coefficients are whole
    numbers, so the level that it takes is up to 0.54 from the exact color, and not only 1 / 2.
    This is so for all 2^24 whole brightnesses and differences, for our code and libwebp's, and
    for all of their mixtures in our decoder for lossy WebP files. -/
def Ycc.shade (c : Ycc) : Shade := ⟨near c.light.r 0.04, near c.light.g 0.04, near c.light.b 0.04⟩

/-- Inks for printing: each one holds back light, and black holds back all
    colors. Adobe's programs store what remains, and not the amount of ink. -/
def printed (inverted : Bool) (c m y k : List Int) : Shade :=
  let rest (ink : Int) : Rat := if inverted then ink else 255 - ink
  let color (inks : List Int) := inks.flatMap fun ink => k.flatMap fun black => near (rest ink * rest black / 255)
  ⟨color c, color m, color y⟩

/-- Has a pixel one of these colors? -/
def Color.shows (c : Color) (s : Shade) : Bool :=
  [(c.r, s.r), (c.g, s.g), (c.b, s.b)].all fun (level, levels) => levels.contains (level.toNat : Int)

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
