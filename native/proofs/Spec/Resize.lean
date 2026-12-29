import Spec.Light

/-! # Smaller pictures

The size of a result, and its pixels. Each of them is a mean of pixels in the source, and
a *kernel* says how much each one counts. Kotsubu has three kernels, which are defined
here with exact numbers. For a large reduction, Lanczos works on the means of small blocks
of pixels instead of the pixels.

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
  /-- Lanczos gets the means of blocks with so many samples. The first and the last one can have less. -/
  block : Nat := 1
  first : Rat := 0
  step : Rat
  pixels : Nat

/-- Blocks around the middle of all samples, so that both ends look the same. Their number is
    odd if that of the samples is. This needs an odd side, see blockSides(). -/
def blocksFor (n side : Nat) : Nat :=
  let count := (n + side - 1) / side
  if side % 2 = 1 ∧ count % 2 ≠ n % 2 then count + 1 else count

/-- Where a block starts and ends. The first and the last one lack the samples that aren't there. -/
def blockSpan (n side i : Nat) : Nat × Nat :=
  let out := (blocksFor n side * side - n) / 2
  let edge (j : Nat) := min n (j * side - out) -- never below 0
  (edge i, edge (i + 1))

-- The sizes of the blocks for 43, 9, 6 and 8 samples
#guard [(43, 11), (9, 3), (6, 4), (8, 3)].map (fun (n, side) => (List.range (blocksFor n side)).map fun i => (blockSpan n side i).2 - (blockSpan n side i).1) =
  [[5, 11, 11, 11, 5], [3, 3, 3], [3, 3], [1, 3, 3, 1]]

/-- How many blocks a row or column has. Without blocks, these are its samples. -/
def Axis.count (a : Axis) : Nat := blocksFor a.samples a.block

inductive Kernel where
  /-- The mean of everything that a pixel covers -/
  | average
  /-- Lanczos with three lobes: it looks further, and so it keeps more of the
      details that the smaller picture can still show. -/
  | lanczos
  /-- An average for columns. But a new row is the mean of 64 of the rows that it covers: those in
      the middle of 64 equal parts. It's only for more than 64 rows. -/
  | sparse
  deriving Repr, DecidableEq

def sinc (x : Rat) : Rat := if x = 0 then 1 else short (sine (pi * x) / (pi * x))

/-- How much sample j counts for pixel i, compared to the other samples. For Lanczos it is a block:
    each block counts at its middle, and as much as it has samples. -/
def Kernel.share (k : Kernel) (a : Axis) (i j : Nat) : Rat :=
  let left := a.first + i * a.step
  let right := left + a.step
  let covered := max 0 (min right (j + 1) - max left j)
  match k with
  | .average => covered
  | .lanczos =>
    let (first, last) := blockSpan a.samples a.block j
    let x := (((first + last : Nat) : Rat) / 2 - (left + right) / 2) / max 1 a.step
    if -3 < x ∧ x < 3 then (last - first : Nat) * (sinc x * sinc (x / 3)) else 0
  | .sparse =>
    total ((List.range 64).map fun (part : Nat) =>
      let point := left + ((part : Rat) + 1 / 2) / 64 * a.step
      -- A point between two samples takes the second one.
      if j ≤ point ∧ point < j + 1 then 1 else 0)

/-- The kernel for columns, if this is the one for rows -/
def Kernel.columns : Kernel → Kernel
  | .sparse => .average
  | k => k

/- ---- Blocks ---- -/

/-- The columns and rows of the blocks whose means Lanczos gets instead of pixels, or
    1 × 1. At least two blocks in each direction are left for a new pixel. A screen that
    becomes smaller by 4 to 12 looks nearly the same with and without them, and
    the sums for it have a fraction of the numbers. An odd number of samples needs an odd side,
    so that both ends can lack the same. -/
def blockSides (w h columns rows : Nat) : Nat × Nat :=
  let side (samples pixels : Nat) :=
    let most := min 11 (samples / (2 * pixels))
    if samples % 2 = 1 ∧ most % 2 = 0 then most - 1 else most
  let (x, y) := (side w columns, side h rows)
  if 2 ≤ x ∧ 2 ≤ y then (x, y) else (1, 1)

#guard blockSides 1920 1080 480 270 = (2, 2) && blockSides 1919 1080 480 270 = (1, 1) && blockSides 1920 1080 100 60 = (9, 9) &&
  blockSides 1921 1080 480 270 = (1, 1) && blockSides 1921 1081 240 135 = (3, 3)
#guard blockSides 9000 9000 1 1 = (11, 11) && blockSides 9000 7 100 1 = (11, 3) && blockSides 9000 3 100 1 = (1, 1)

/-- One value for the pixels in each block, with the same boundaries as the kernel. -/
def Grid.blocks [Inhabited α] (g : Grid α) (sides : Nat × Nat) (join : List α → β) : Grid β :=
  let (across, down) := sides
  .make (blocksFor g.w across) (blocksFor g.h down) fun x y =>
    let (left, right) := blockSpan g.w across x
    let (top, bottom) := blockSpan g.h down y
    join ((List.range' top (bottom - top)).flatMap fun j =>
      (List.range' left (right - left)).map fun i => g.at i j)

#guard ((Grid.make 5 2 fun x y => x + 10 * y).blocks (3, 2) id).values = #[[0, 10], [1, 2, 3, 11, 12, 13], [4, 14]]

/-- The value of all pixels in a block, if they have the same -/
def oneValue [BEq α] : List α → Option α
  | v :: others => if others.all (· == v) then some v else none
  | [] => none

/-- The most light of each color that a pixel in a block has -/
def brightest (block : List Color) : Color :=
  let most (channel : Color → UInt8) := block.foldl (fun most c => if c.a = 0 then most else max most (channel c)) 0
  ⟨most (·.r), most (·.g), most (·.b), most (·.a)⟩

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

/-- The samples that count -/
def Weights.used (w : Weights) : List Nat :=
  w.values.zipIdx w.first |>.filterMap fun (weight, j) => if weight = 0 then none else some j

/-- The sum of the first value, of the first two, and so on -/
def sums (values : List Rat) : List Rat :=
  let rec go (sum : Rat) : List Rat → List Rat
    | [] => []
    | x :: others => (sum + x) :: go (sum + x) others
  go 0 values

#guard sums [1, 2, 3] == [1, 3, 6]

/-- Is there a positive number so that every weight is the nearest whole number to this one times
    its share? Then equal shares have equal weights, and no share means no weight.

    Each weight has the numbers for which it is the nearest one between two limits. -/
def inProportion (shares weights : List Rat) : Bool :=
  let pairs := shares.zip weights
  let used := pairs.filter fun (share, _) => share ≠ 0
  let low : List Rat := used.map fun (share, weight) => (weight - 1 / 2) / share
  let high : List Rat := used.map fun (share, weight) => (weight + 1 / 2) / share
  shares.length = weights.length && pairs.all (fun (share, weight) => share ≠ 0 || weight = 0) &&
  match low.max?, high.min? with
  | some low, some high => low < high && 0 < high
  | _, _ => false

#guard inProportion [0, 1 / 2, 1, 1, 1 / 3] [0, 2, 3, 3, 1]
#guard !inProportion [1, 1] [2, 3] && !inProportion [0, 1] [1, 9] && !inProportion [1 / 3, 1] [3, 5]
#guard !inProportion [1, 1] [3] && !inProportion [1, 1] [-3, -3]

/-- Are these weights as close to the kernel as whole numbers can be? In both cases, a flat
    area stays exactly as it is. `least` is a sum of all weights that is precise enough.

    An average has the same weight for all samples that a pixel covers completely, which is
    at least `each`. So only the two samples at its ends can count a bit too much, or too little.

    Lanczos has another weight for each sample. The first ones, however many, always have the
    nearest sum to their part of the whole sum. So their errors never add up: a mean changes by at
    most 0.501 / w.sum times the sum of all steps from one sample to the next
    (`Weights.lanczos_close` in Meaning.lean). If one pixel covers a column of 8192 black and
    white ones that were chosen for this, it can be more than 20 levels. -/
def Weights.right (w : Weights) (k : Kernel) (a : Axis) (i least : Nat) (each : Nat := 1) : Bool :=
  let shares := (List.range a.count).map (k.share a i)
  let weights := (List.range a.count).map fun j => (w.at j : Rat)
  let whole := total shares
  least ≤ w.sum && w.first + w.values.length ≤ a.count &&
  match k with
  | .average | .sparse => inProportion shares weights && (shares.zip weights).all fun (share, weight) => share < 1 || each ≤ weight
  | .lanczos => ((sums weights).zip (sums shares)).all fun (sum, part) => distance sum (w.sum * part / whole) ≤ 0.501

/-- How a program makes a picture smaller: the weights for each new column and row -/
structure Reduction where
  kernel : Kernel
  across : List Weights := []
  down : List Weights := []
  deriving Repr

/-- Lanczos has 14 bits for its sums. If a plane gets the smaller range of videos at the same
    time, the sum for a row has as much less. That is its `gain`. Averages have a small sum
    for columns, because all samples together have to fit into 16 bits. -/
def Reduction.right (r : Reduction) (x y : Axis) (gain : Rat := 1) : Bool :=
  let all (weights : List Weights) (k : Kernel) (a : Axis) (least each : Nat) : Bool :=
    weights.length = a.pixels && weights.zipIdx.all fun (w, i) => w.right k a i least each
  if r.kernel = .lanczos then all r.across .lanczos x (2 ^ 14 * min 1 gain + 1 / 2).floor.toNat 0 && all r.down .lanczos y (2 ^ 14) 0
  else all r.across r.kernel.columns x (2 ^ 13) 2 && all r.down r.kernel y (2 ^ 7) 3

/- ---- Means ---- -/

/-- Values that have weighted means -/
class Mean (α : Type) where
  mean : List (α × Rat) → α

instance : Mean Rat := ⟨fun values => total (values.map fun (v, weight) => v * weight)⟩

instance : Mean Light := ⟨fun values =>
  let of (channel : Light → Rat) := total (values.map fun (v, weight) => channel v * weight)
  ⟨of (·.r), of (·.g), of (·.b), of (·.a)⟩⟩

/-- The mean of values that count the same -/
def plainMean [Mean α] (values : List α) : α := Mean.mean (values.map fun v => (v, 1 / (values.length : Rat)))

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

/-- How far the sums of a program may be from the exact means, for each new pixel. All of
    them keep at least 1 / 64 of a level between both directions. That is less than 0.02 in
    the end.

    The sums of an average have 16 bits. So it has to round the product of a weight, a
    color and alpha for each pixel in a row that isn't opaque everywhere. Two roundings change
    it by less than 1.5, and the product for alpha by 1 at most. An average has up to 66 rows,
    and almost all of them have a weight of at least 3. So alpha changes by less than 0.4 in
    the end, and stays as it is where all pixels have the same.

    A block has 16-bit sums. A short row is scaled to the full width before rounding.
    A block with fewer rows is then scaled to the full height and can round again.
    Without their signs, the weights of a new pixel add up to 1.59 times their sum in each
    direction. So all of this changes it by less than 0.01 for each row of a block.

    Pixels without any light of a color have nothing to round, so they don't count. -/
def Reduction.off (r : Reduction) (sides : Nat × Nat) (picture : Picture) : Grid Light :=
  let screen := picture.blocks sides brightest
  let least : Rat := 0.02 + if sides = (1, 1) then 0 else 0.01 * (sides.2 : Rat)
  let across := r.across.toArray
  let down := r.down.toArray
  let opaque' := Array.ofFn fun row : Fin screen.h => (List.range screen.w).all fun x => (screen.at x row).a = 255
  let error (channel : Color → UInt8) (each : Rat) : Grid Rat :=
    let light (row j : Nat) : Bool := (screen.at j row).a ≠ 0 && channel (screen.at j row) ≠ 0
    -- How much of a new pixel gets its light from rounded products in this row, or none if
    -- there is no light
    let rounded : Grid (Option Rat) := .make across.size screen.h fun x row =>
      let lit := across[x]!.used.filter (light row)
      if lit.isEmpty then none else if r.kernel = .lanczos || opaque'[row]! then some 0 else
        some (total (lit.map fun j => (across[x]!.at j : Rat) / across[x]!.sum))
    .make across.size down.size fun x y =>
      let rows := down[y]!.used.filterMap (rounded.at x ·)
      if rows.isEmpty then 0 else least + each * total rows / down[y]!.sum
  let (red, green, blue, alpha) := (error (·.r) 1.5, error (·.g) 1.5, error (·.b) 1.5, error (·.a) 1)
  .make across.size down.size fun x y => ⟨red.at x y, green.at x y, blue.at x y, alpha.at x y⟩

/-- The color of each new pixel for which only samples of a single color count. Some samples
    have none, like blocks with several colors. -/
def Reduction.flat [BEq α] (r : Reduction) (g : Grid (Option α)) : Grid (Option α) :=
  r.apply (g := g) fun w sample =>
    match w.used.map sample with
    | some color :: others => if others.all (· == some color) then some color else none
    | _ => none

/-- Nothing flat gets a texture: two values next to each other are the same if both stand for
    the same thing. `for'` says what this is, or none if it doesn't matter. Without this rule,
    a value between two levels could be the lower one in every other pixel. -/
def Grid.calm [BEq α] [BEq β] [Inhabited β] (g : Grid β) (for' : Grid (Option α)) : Bool :=
  everywhere g.w g.h fun x y => [(x + 1, y), (x, y + 1)].all fun (x', y') =>
    match for'.get? x y, for'.get? x' y' with
    | some (some a), some (some b) => a != b || g.at x y == g.at x' y'
    | _, _ => true

end Kotsubu.Spec
