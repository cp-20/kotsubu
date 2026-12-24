import Spec.Light

/-! # Smaller pictures

The size of a result, and its pixels: weighted means of the source. Kotsubu has
three kernels, which are defined here with exact numbers. What the program
computes may differ from that by a small tolerance, which this file defines,
too. -/

namespace Kotsubu.Spec

/- ---- Sizes ---- -/

/-- The largest size with the same proportions that fits into the box, but not
    more than the picture itself. One side is exact. The other one is rounded
    down to a whole pixel, and has at least one. -/
def fitted (w h : Nat) (width height : Option Nat) : Nat × Nat :=
  let x := min w (width.getD w)
  let y := min h (height.getD h)
  if x * h ≤ y * w then (x, max 1 (h * x / w)) else (max 1 (w * y / h), y)

/- ---- Kernels ---- -/

/-- How a row or column of samples becomes one of pixels. Sample j lies between
    j and j + 1. Pixel i lies between first + i · step and
    first + (i + 1) · step. -/
structure Axis where
  samples : Nat
  first : Rat := 0
  step : Rat
  pixels : Nat

inductive Kernel where
  /-- The mean of everything that a pixel covers -/
  | average
  /-- Lanczos with three lobes: it looks further, and so it keeps more of the
      details that the smaller picture can still show. -/
  | lanczos
  /-- The mean of two points, one in the middle of each half of a pixel. It's
      only for animations. -/
  | two
  deriving Repr, DecidableEq

def sinc (x : Rat) : Rat := if x = 0 then 1 else short (sine (pi * x) / (pi * x))

/-- How much sample j counts for pixel i, compared to the other samples -/
def Kernel.share (k : Kernel) (a : Axis) (i j : Nat) : Rat :=
  let left := a.first + i * a.step
  let right := left + a.step
  let covered := max 0 (min right (j + 1) - max left j)
  match k with
  | .average => covered
  | .lanczos =>
    let x := (j + 1 / 2 - (left + right) / 2) / max 1 a.step
    if -3 < x ∧ x < 3 then sinc x * sinc (x / 3) else 0
  | .two =>
    if a.step ≤ 2 then covered else
      total ([1 / 4, 3 / 4].map fun part =>
        let point := left + part * a.step
        -- A point between two samples takes half of both.
        if point < j ∨ j + 1 < point then 0 else if point = j ∨ point = j + 1 then 1 / 2 else 1)

/-- The samples that count for pixel i, with their weights. In sum, these are
    1. -/
def Kernel.weights (k : Kernel) (a : Axis) (i : Nat) : List (Nat × Rat) :=
  let shares := (List.range a.samples).filterMap fun j =>
    let share := k.share a i j
    if share = 0 then none else some (j, share)
  let sum := total (shares.map Prod.snd)
  shares.map fun (j, share) => (j, short (share / sum))

/-- Values that have weighted means -/
class Mean (α : Type) where
  mean : List (α × Rat) → α

instance : Mean Rat := ⟨fun values => total (values.map fun (v, weight) => v * weight)⟩

instance : Mean Light := ⟨fun values =>
  let of (channel : Light → Rat) := total (values.map fun (v, weight) => channel v * weight)
  ⟨of (·.r), of (·.g), of (·.b), of (·.a)⟩⟩

/-- The smaller picture: first new pixels in each row, then new rows of these.
    The weights in both directions multiply, so the order makes no
    difference. -/
def reduce [Mean α] [Inhabited α] (k : Kernel) (x y : Axis) (g : Grid α) : Grid α :=
  let across := Array.ofFn fun i : Fin x.pixels => k.weights x i
  let down := Array.ofFn fun i : Fin y.pixels => k.weights y i
  let rows : Grid α := .make x.pixels g.h fun i row => Mean.mean (across[i]!.map fun (j, w) => (g.at j row, w))
  .make x.pixels y.pixels fun column i => Mean.mean (down[i]!.map fun (j, w) => (rows.at column j, w))

/- ---- What rounding may change ---- -/

/-- How much rounded weights may change the sum of these samples. The program uses
    whole multiples of 1 / 2^14 for Lanczos. It chooses them so that the sum of the
    first ones, however many, is always next to the exact sum. So a flat area stays
    flat, and each step from one sample to the next one counts at most so much. In
    an average, only the first and the last sample can have a rounded weight. Together
    they change it by at most 1 / 190 of the difference between the darkest and the
    lightest sample, for up to 64 samples and a bit. -/
def Kernel.change (k : Kernel) (weights : List (Nat × Rat)) (sample : Nat → Rat) : Rat :=
  let values := weights.map fun (j, _) => sample j
  match k with
  | .lanczos => total (values.zipWith distance (values.drop 1)) / 2 ^ 14
  | .average => (values.foldl max (values.headD 0) - values.foldl min (values.headD 0)) / 190
  | .two => 0

/-- How far the reduced samples of a program may be from the exact ones, before it
    rounds these. The weights of an average for its columns are exact. -/
def slack (k : Kernel) (x y : Axis) (g : Grid Rat) : Grid Rat :=
  let across := Array.ofFn fun i : Fin x.pixels => k.weights x i
  let down := Array.ofFn fun i : Fin y.pixels => k.weights y i
  let rows : Grid Rat := .make x.pixels g.h fun i row =>
    if k = .lanczos then k.change across[i]! (g.at · row) else 0
  let columns : Grid Rat := .make g.w y.pixels fun column i => k.change down[i]! (g.at column)
  .make x.pixels y.pixels fun i j =>
    total (down[j]!.map fun (row, weight) => distance weight 0 * rows.at i row) +
    total (across[i]!.map fun (column, weight) => distance weight 0 * columns.at column j)

/-- Is this the pixel for these exact sums? Lanczos has negative weights, so alpha
    can leave the range from 0 to 255, and a color can get darker than black or
    lighter than white. Then the nearest possible number counts. The program divides
    the sums of the colors by the one of alpha, and rounds at the end. So colors are
    less precise if there is little alpha, but they count less by the same
    factor. For averages of translucent pixels, it also rounds each product of a color
    and alpha. -/
def Color.reduced (products : Rat) (c : Color) (sum slack : Light) : Bool :=
  let alpha := clamp 0 255 sum.a
  let color (level : UInt8) (x change : Rat) : Bool :=
    let exact := if sum.a ≤ 0 then 0 else 255 * clamp 0 1 (x / sum.a)
    (distance level.toNat exact - 0.52) * alpha / 255 ≤ products + change + 2 * slack.a
  distance c.a.toNat alpha ≤ 0.52 + products + slack.a &&
  (c.a = 0 || color c.r sum.r slack.r && color c.g sum.g slack.g && color c.b sum.b slack.b)

end Kotsubu.Spec
