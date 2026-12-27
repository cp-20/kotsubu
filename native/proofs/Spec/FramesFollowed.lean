/-! # What native/frame-sum.h does

native/proofs/memory/lean.mjs has written this file from the C code, and explains it there. Don't change it by hand. -/

set_option linter.unusedVariables false

namespace Kotsubu.Spec.Frames.Followed

structure Rect where
  x : Int
  y : Int
  w : Int
  h : Int
  deriving Repr, DecidableEq, Inhabited

structure FrameSum where
  w : Int
  h : Int
  outW : Int
  outH : Int
  pixels : Int
  results : Int
  gone : Int
  last : Rect
  deriving Repr, DecidableEq, Inhabited

structure Window where
  start : Int
  «end» : Int
  deriving Repr, DecidableEq, Inhabited

structure State where

  deriving Inhabited

structure Any where

  deriving Inhabited

/-- rect_empty() -/
def rectEmpty (any : Any) (s : State) (a : Rect) : Int :=
  (((decide (a.w ≤ 0)) || (decide (a.h ≤ 0))).toNat : Int)

/-- rect_join() -/
def rectJoin (any : Any) (s : State) (a : Rect) (b : Rect) : Rect :=
  if ((rectEmpty any s a) != 0) then
    b
  else
    if ((rectEmpty any s b) != 0) then
      a
    else
      let x : Int := ((if (decide (a.x < b.x)) then a.x else b.x) : Int)
      let y : Int := ((if (decide (a.y < b.y)) then a.y else b.y) : Int)
      let right : Int := ((if (decide ((a.x + a.w) > (b.x + b.w))) then (a.x + a.w) else (b.x + b.w)) : Int)
      let bottom : Int := ((if (decide ((a.y + a.h) > (b.y + b.h))) then (a.y + a.h) else (b.y + b.h)) : Int)
      ({ x := x, y := y, w := (right - x), h := (bottom - y) } : Rect)

/-- between() -/
def between (any : Any) (s : State) (low : Int) (v : Int) (high : Int) : Int :=
  ((if (decide (v < low)) then low else ((if (decide (v < high)) then v else high) : Int)) : Int)

/-- samples_above() -/
def samplesAbove (any : Any) (s : State) (start : Int) («end» : Int) («from» : Int) (to : Int) : Window :=
  let last : Int := (between any s 1 ((((«end» * to) + «from») - 1).tdiv «from») to)
  ({ start := (between any s 0 ((start * to).tdiv «from») (last - 1)), «end» := last } : Window)

/-- count_pixels() -/
def countPixels (any : Any) (s : State) (sum : Int) (canvas : Int) (part : Int) (most : Int) : Int :=
  ((if (decide ((most + 1) ≤ (sum + ((if (decide (canvas ≤ (part + (canvas.tdiv 16)))) then canvas else (part + (canvas.tdiv 16))) : Int)))) then (most + 1) else (sum + ((if (decide (canvas ≤ (part + (canvas.tdiv 16)))) then canvas else (part + (canvas.tdiv 16))) : Int))) : Int)

/-- product() -/
def product (any : Any) (s : State) (lines : Nat) (size : Nat) : Nat :=
  ((lines * size) % 2 ^ 32)

/-- count_frame() -/
def countFrame (any : Any) (s : State) (sum : FrameSum) (r : Rect) (gone : Int) : FrameSum :=
  let part : Rect := ((if (!(sum.pixels != 0)) then ({ x := 0, y := 0, w := sum.w, h := sum.h } : Rect) else ((if (sum.gone != 0) then (rectJoin any s sum.last r) else r) : Rect)) : Rect)
  let x : Window := (samplesAbove any s part.x (part.x + part.w) sum.w sum.outW)
  let y : Window := (samplesAbove any s part.y (part.y + part.h) sum.h sum.outH)
  let sum := { sum with pixels := (countPixels any s sum.pixels (Int.bmod (((product any s (sum.h % 2 ^ 32).toNat (sum.w % 2 ^ 32).toNat) : Nat) : Int) (2 ^ 32)) (Int.bmod (((product any s (part.h % 2 ^ 32).toNat (part.w % 2 ^ 32).toNat) : Nat) : Int) (2 ^ 32)) 67108864) }
  let sum := { sum with results := (countPixels any s sum.results (Int.bmod (((product any s (sum.outH % 2 ^ 32).toNat (sum.outW % 2 ^ 32).toNat) : Nat) : Int) (2 ^ 32)) (Int.bmod (((product any s ((y.«end» - y.start) % 2 ^ 32).toNat ((x.«end» - x.start) % 2 ^ 32).toNat) : Nat) : Int) (2 ^ 32)) 16777216) }
  let sum := { sum with last := r }
  let sum := { sum with gone := gone }
  sum

end Kotsubu.Spec.Frames.Followed
