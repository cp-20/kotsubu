import Spec.Lossy

/-! # What is in a file

Every format has a reader. It turns the bytes of a valid file into a `Movie`, or
says what is wrong with them. A still picture is a movie with a single frame. -/

namespace Kotsubu.Spec

/- ---- JPEG ---- -/

/-- One of the planes of a JPEG picture -/
structure Component where
  /-- Its sampling factors. A component whose factors are half of the largest
      ones has half as many samples in each direction. -/
  across : Nat
  down : Nat
  /-- The steps of the 64 patterns, row by row -/
  steps : Array Nat
  /-- The 64 levels of each square with a part of the picture (T.81, A.2.2),
      row by row -/
  squares : Grid (Array Int)

/-- What the planes of a JPEG picture mean -/
inductive Space where
  | gray | ycc | rgb
  /-- Four inks, or the amounts of light that they leave -/
  | cmyk (inverted : Bool)
  /-- The same, but the first three are stored like a color picture -/
  | ycck (inverted : Bool)
  deriving Repr, DecidableEq

structure Photo where
  w : Nat
  h : Nat
  /-- 8 or 12 for each sample -/
  bits : Nat := 8
  space : Space
  components : List Component
  progressive : Bool := false
  /-- All parts of the file with levels -/
  scans : Nat := 1
  arithmetic : Bool := false

def Photo.across (p : Photo) : Nat := (p.components.map (·.across)).foldl max 1
def Photo.down (p : Photo) : Nat := (p.components.map (·.down)).foldl max 1

/-- Refinements at the end of a progressive file add the last bit of each level.
    A lossy result may leave them out for a component whose steps are so small
    that the mean of the squared changes is at most 2 in every square. Without
    this bit, a level is one closer to zero, or the same. The first level is
    always complete. With n × n samples for a square, only that many waves
    count. -/
def Component.fine (c : Component) (n : Nat) : Bool :=
  let waves := (List.range 64).filter fun k => k % 8 < n && k / 8 < n && k != 0
  (waves.map fun k => c.steps[k]! ^ 2).sum ≤ 2 * 64

def withoutLastBit (level : Int) : Int := 2 * level.tdiv 2

/-- What wave k adds to sample i, if a row or column of a square gets n samples:
    1, 2, 4 or 8. Wave 0 is constant, and wave k has k half waves (T.81, A.3.3).
    A decoder that needs fewer than 8 samples makes a reduced picture. Either it
    only uses the n longest waves, and takes their values in the middle of each
    sample's part. Or a sample is the mean of its part. -/
def waveAt (n : Nat) (mean : Bool) (k i : Nat) : Rat :=
  let value (n i : Nat) : Rat :=
    cosine (if k = 0 then pi / 4 else ((2 * i + 1) * k % (4 * n) : Nat) * pi / (2 * n : Nat)) / 2
  short <| if mean then total ((List.range (8 / n)).map fun j => value 8 (8 / n * i + j)) / (8 / n : Nat)
    else if k < n then value n i else 0

/-- The samples of a component, with n × n for each square. For 8, this is T.81,
    A.3.3. There is no right value for a square that can't come from a picture:
    a sample is further from the middle than 4 times the largest number.
    Programs differ there. An encoder makes no such squares if it takes the
    nearest levels, and if no step is larger than the largest number. -/
def Photo.samples (p : Photo) (c : Component) (n : Nat) (mean coarse : Bool) : Grid (Option Rat) :=
  let most := 2 ^ p.bits - 1
  let middle : Rat := 2 ^ (p.bits - 1)
  let waves := Array.ofFn fun k : Fin 8 => Array.ofFn fun i : Fin n => waveAt n mean k i
  let squares := c.squares.map fun levels =>
    let strength (u v : Nat) : Rat :=
      let level := levels[8 * v + u]!
      (if coarse && u + v > 0 then withoutLastBit level else level) * c.steps[8 * v + u]!
    let rows := Array.ofFn fun v : Fin 8 => Array.ofFn fun x : Fin n =>
      total ((List.range 8).map fun u => strength u v * waves[u]![x]!)
    let square := Array.ofFn fun i : Fin (n * n) =>
      middle + total ((List.range 8).map fun v => rows[v]![i % n]! * waves[v]![i / n]!)
    if square.all fun value => distance value middle ≤ 4 * most then some square else none
  -- Only samples with a part of the picture count (A.1.1).
  let w := (p.w * c.across * n + 8 * p.across - 1) / (8 * p.across)
  let h := (p.h * c.down * n + 8 * p.down - 1) / (8 * p.down)
  .make w h fun x y => (squares.at (x / n) (y / n)).map fun square =>
    clamp 0 most square[n * (y % n) + x % n]! * 255 / most

/-- The color of a pixel, from one value of each component -/
def Space.light (s : Space) (values : List Rat) : Light :=
  match s, values with
  | .gray, [y] => .solid y y y
  | .ycc, [y, cb, cr] => (Ycc.mk y cb cr).light
  | .rgb, [r, g, b] => .solid r g b
  | .cmyk inverted, [c, m, y, k] => printed inverted c m y k
  | .ycck inverted, [y, cb, cr, k] =>
    let c := (Ycc.mk y cb cr).light
    printed inverted (255 - c.r) (255 - c.g) (255 - c.b) k
  | _, _ => default

/-- A plane with a value for every pixel. If a component has fewer samples, each
    of them stands for `right` pixels in a row, and `down` in a column. -/
structure Plane where
  samples : Grid Rat
  right : Nat
  down : Nat
  smooth : Bool

/-- The pixels of a picture with these planes -/
def Space.pixels (s : Space) (w h : Nat) (planes : List Plane) : Grid Light :=
  .make w h fun x y => s.light (planes.map fun p => p.samples.sample p.right p.down p.smooth x y)

/-- The squares of a JPEG picture. Each one is a middle gray and its patterns. -/
def Photo.pieces (p : Photo) : List Piece :=
  p.components.zipIdx.flatMap fun (c, plane) =>
    (List.range c.squares.h).flatMap fun row => (List.range c.squares.w).map fun column =>
      { plane, x := 8 * column, y := 8 * row, side := 8, prediction := .replicate 64 128
        terms := (List.range 64).map fun k =>
          { pattern := cosines[k]!, step := c.steps[k]!, level := (c.squares.at column row)[k]! } }

/- ---- Lossy WebP ---- -/

/-- How a decoder smoothes the edges of squares (RFC 6386, 15) -/
structure Smoothing where
  simple : Bool
  /-- The largest strength of all macroblocks -/
  level : Nat
  sharpness : Nat
  deriving Repr, DecidableEq

/-- A key frame of VP8, with alpha from its own chunk -/
structure Video where
  w : Nat
  h : Nat
  /-- The decoded planes, after smoothing. The planes of colors have half the
      size, rounded up. -/
  y : Grid UInt8
  u : Grid UInt8
  v : Grid UInt8
  alpha : Option (Grid UInt8)
  /-- The squares, before smoothing. They cover whole macroblocks. -/
  pieces : List Piece
  /-- Those of all segments -/
  steps : List Steps
  smoothing : Smoothing

/-- The pixels of planes in WebP's range, whose colors have half the size -/
def videoLight (y u v : Grid Rat) (smooth : Bool) : Grid Light :=
  .make y.w y.h fun i j => (Ycc.mk (y.at i j) (u.sample 2 2 smooth i j) (v.sample 2 2 smooth i j)).full.light

/-- A pixel with less alpha -/
def Light.fade (p : Light) (a : Rat) : Light := ⟨p.r * a / 255, p.g * a / 255, p.b * a / 255, p.a * a / 255⟩

def Video.light (v : Video) (smooth : Bool) : Grid Light :=
  let colors := videoLight v.y.exact v.u.exact v.v.exact smooth
  match v.alpha with
  | none => colors
  | some alpha => .make v.w v.h fun i j => (colors.at i j).fade (alpha.at i j).toNat

/- ---- All formats ---- -/

/-- A picture as its file has it -/
inductive Image where
  /-- Pixels. Programs may show them with this tolerance. It's zero if there is
      nothing to round. -/
  | pixels (p : Grid Light) (tolerance : Rat)
  | video (v : Video)
  | photo (p : Photo)

/-- What happens to the place of a frame when its time is over -/
inductive After where
  | keep
  /-- It becomes transparent. -/
  | clear
  /-- It becomes what it was before this frame. -/
  | restore
  deriving Repr, DecidableEq

/-- A frame, which changes a part of the screen -/
structure Step where
  place : Rect
  image : Image
  /-- Is it in front of what is there, or does it replace that? -/
  front : Bool := false
  after : After := .keep
  /-- In milliseconds -/
  time : Rat := 0

/-- Everything in a file that matters. The screen is transparent at first. -/
structure Movie where
  w : Nat
  h : Nat
  steps : List Step
  /-- How often it plays. None is for ever. -/
  plays : Option Nat := some 1
  /-- How to turn it, as in EXIF -/
  orientation : Nat := 1
  /-- An ICC profile -/
  profile : Option File := none

end Kotsubu.Spec
