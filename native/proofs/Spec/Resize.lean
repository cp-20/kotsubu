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

/-- Lanczos has negative weights. So a sum can leave the range from nothing to
    everything, and then the nearest possible light replaces it. -/
def Light.possible (p : Light) : Light :=
  let a := clamp 0 255 p.a
  ⟨clamp 0 a p.r, clamp 0 a p.g, clamp 0 a p.b, a⟩

/- ---- Tolerances ---- -/

/-- The most samples that count for a pixel -/
def Kernel.reach (k : Kernel) (a : Axis) : Rat :=
  min a.samples (match k with
    | .lanczos => 6 * max 1 a.step + 1
    | _ => a.step + 2)

/-- The weights in the program are whole multiples of 1 / one. It chooses them
    so that the sum of the first ones, however many, is always the nearest
    multiple to the exact sum. So flat areas stay flat, and each step from one
    sample to the next one changes a pixel by at most half a multiple of that
    step. This is the most for all samples together. -/
def rounding (one : Nat) (reach : Rat) : Rat := 255 * max 0 (reach - 1) / (2 * one)

/-- The most levels by which a pixel may differ from the exact one. The program
    rounds the colors and alpha of a result to whole numbers. Its weights for
    the columns have 14 bits. Those for the rows have 14 for Lanczos, 7 for
    animations, and otherwise 8. Without their signs, Lanczos weights have a sum
    of up to 1.6. -/
def Kernel.tolerance (k : Kernel) (solid moving : Bool) (x y : Axis) : Rat :=
  let whole : Rat := if solid then 1 / 2 else 1
  let one := match k with
    | .lanczos => 2 ^ 14
    | _ => if moving then 2 ^ 7 else 254
  let sum : Rat := if k = .lanczos then 16 / 10 else 1
  whole + 1 / 50 + sum * (rounding (2 ^ 14) (k.reach x) + rounding one (k.reach y))

end Kotsubu.Spec
