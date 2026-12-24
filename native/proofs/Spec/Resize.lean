import Spec.Light

/-! # Smaller pictures

The size of a result, and its pixels. Each of them is a mean of pixels in the source, and
a *kernel* says how much each one counts. Kotsubu has three kernels, which are defined
here with exact numbers.

A program calculates with whole numbers instead: the *weights*. This file says how close
they have to be to the kernel, and how precise the sums with them. Spec/Meaning.lean says
how far a mean can be from the exact one. -/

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

/- ---- Weights ---- -/

/-- How much some samples count for one new pixel in a row, or in a column: whole
    numbers for sample `first` and the next ones. The others count nothing. -/
structure Weights where
  first : Nat
  values : List Int
  deriving Repr, Inhabited

def Weights.sum (w : Weights) : Int := w.values.sum

/-- The weight of sample j -/
def Weights.at (w : Weights) (j : Nat) : Int := if j < w.first then 0 else w.values.getD (j - w.first) 0

/-- The sum of the first value, of the first two, and so on -/
def sums (values : List Rat) : List Rat :=
  let rec go (sum : Rat) : List Rat → List Rat
    | [] => []
    | x :: others => (sum + x) :: go (sum + x) others
  go 0 values

#guard sums [1, 2, 3] == [1, 3, 6]

/-- Are these weights as close to the kernel as whole numbers can be? The weights of the
    first samples, however many, always have the nearest sum to their part of the whole
    sum. So a flat area stays exactly as it is, and rounding only matters where samples
    differ from their neighbours. `least` is a whole sum that is precise enough. -/
def Weights.right (w : Weights) (k : Kernel) (a : Axis) (i least : Nat) : Bool :=
  let samples := List.range a.samples
  let shares := samples.map (k.share a i)
  least ≤ w.sum && w.first + w.values.length ≤ a.samples &&
  ((sums (samples.map fun j => (w.at j : Rat))).zip (sums shares)).all fun (sum, part) =>
    distance sum (w.sum * part / total shares) ≤ 0.501

/-- How a program makes a picture smaller: the weights for each new column and row -/
structure Reduction where
  kernel : Kernel
  across : List Weights := []
  down : List Weights := []
  deriving Repr

/-- Averages have a small sum for rows, because all samples together have to fit into 16
    bits. -/
def Reduction.right (r : Reduction) (x y : Axis) : Bool :=
  let all (weights : List Weights) (a : Axis) (least : Nat) : Bool :=
    weights.length = a.pixels && weights.zipIdx.all fun (w, i) => w.right r.kernel a i least
  all r.across x (2 ^ 13) && all r.down y (if r.kernel = .lanczos then 2 ^ 13 else 2 ^ 7)

/- ---- Means ---- -/

/-- Values that have weighted means -/
class Mean (α : Type) where
  mean : List (α × Rat) → α

instance : Mean Rat := ⟨fun values => total (values.map fun (v, weight) => v * weight)⟩

instance : Mean Light := ⟨fun values =>
  let of (channel : Light → Rat) := total (values.map fun (v, weight) => channel v * weight)
  ⟨of (·.r), of (·.g), of (·.b), of (·.a)⟩⟩

/-- One new pixel for each column and row, from the samples that count for it: first new
    pixels in each row, and then new rows of these -/
def Reduction.apply [Inhabited α] (r : Reduction) (new : Weights → (sample : Nat → α) → α) (g : Grid α) : Grid α :=
  let across := r.across.toArray
  let down := r.down.toArray
  let rows : Grid α := .make across.size g.h fun i row => new across[i]! (g.at · row)
  .make across.size down.size fun column i => new down[i]! (rows.at column ·)

/-- The exact means for these weights. Those in both directions multiply, so their order
    makes no difference. -/
def Reduction.means [Mean α] [Inhabited α] (r : Reduction) : Grid α → Grid α :=
  r.apply fun w sample => Mean.mean (w.values.zipIdx w.first |>.map fun (weight, j) => (sample j, (weight : Rat) / w.sum))

/-- Is this true for any of the samples that count for a pixel? -/
def Reduction.any (r : Reduction) : Grid Bool → Grid Bool :=
  r.apply fun w sample => w.values.zipIdx w.first |>.any fun (weight, j) => weight != 0 && sample j

/-- How far the sums of a program may be from the exact means, for each new pixel. All of
    them keep at least 1 / 64 of a level between both directions. That is less than 0.02 in
    the end.

    The sums of an average have 16 bits. So it has to round the product of a weight, a
    color and alpha for each pixel in a row, if there is a translucent one or a hidden
    color. Two roundings change a product by less than 1.5.

    There is nothing to round if no sample has any light of a color, and for alpha if all
    of them are transparent or all are opaque. -/
def Reduction.off (r : Reduction) (screen : Picture) : Grid Light :=
  let has (test : Color → Bool) : Grid Bool := r.any (screen.map test)
  let (red, green, blue) := (has fun c => c.a != 0 && c.r != 0, has fun c => c.a != 0 && c.g != 0, has fun c => c.a != 0 && c.b != 0)
  let (visible, clear) := (has (·.a != 0), has (·.a != 255))
  let rounded := Array.ofFn fun row : Fin screen.h =>
    (List.range screen.w).any fun x => (screen.at x row).a != 255 && screen.at x row != default
  let products : Array Rat := r.down.toArray.map fun w =>
    let rows := w.values.zipIdx w.first |>.filter fun (weight, row) => weight != 0 && rounded[row]!
    if r.kernel = .lanczos then 0 else 1.5 * rows.length / w.sum
  .make r.across.length r.down.length fun x y =>
    let most := 0.02 + products[y]!
    let off (some : Bool) : Rat := if some then most else 0
    ⟨off (red.at x y), off (green.at x y), off (blue.at x y), off (visible.at x y && clear.at x y)⟩

end Kotsubu.Spec
