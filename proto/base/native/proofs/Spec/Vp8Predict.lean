import Spec.Vp8Transform

/-! # Predictions (RFC 6386, 12)

A prediction only uses samples above and to the left, which are already decoded
but not smoothed yet. Around the frame, there is a frame of samples with fixed
values: 127 above it, also in the corner, and 129 to its left. -/

namespace Kotsubu.Spec.Vp8

/-- A plane while it's decoded, with samples from 0 to 255. It has whole
    macroblocks. -/
abbrev Samples := Grid Nat

/-- The sample in column x of row y, as predictions see it (12) -/
def Samples.sample (plane : Samples) (x y : Int) : Int :=
  if y < 0 then 127 else if x < 0 then 129 else plane.at x.toNat y.toNat

/-- `clamp255` (12.2) -/
def clamp255 (v : Int) : Nat := (max 0 (min 255 v)).toNat

/-- The prediction of n × n samples from (x, y) on, for the colors of a macroblock
    (12.2) or its brightness (12.3). A mean leaves out the samples which are
    outside of the frame. It's 128 if all are. -/
def predict (plane : Samples) (x y n : Nat) (mode : MbMode) : Array Nat :=
  -- These have the names of the RFC: above, to the left, and in the corner
  let A (i : Nat) : Int := plane.sample (x + i) (y - 1)
  let L (i : Nat) : Int := plane.sample (x - 1) (y + i)
  let P : Int := plane.sample (x - 1) (y - 1)
  let known := (if y = 0 then [] else (List.range n).map A) ++ (if x = 0 then [] else (List.range n).map L)
  let mean : Int := if known.isEmpty then 128 else (known.sum + known.length / 2) / known.length
  Array.ofFn fun i : Fin (n * n) =>
    let column := i.val % n
    let row := i.val / n
    clamp255 <| match mode with
      | .dc => mean
      | .v => A column
      | .h => L row
      | .tm => L row + A column - P

/-- `subblock_intra_predict` (12.3): the prediction of 4 × 4 samples. A has the 8
    samples above and further to the right, L has the 4 to the left, and P is the
    corner. The RFC's assignments to B are in rows here. -/
def predictSubblock (A L : Array Int) (P : Int) (mode : BMode) : Array Nat :=
  let avg3 (x y z : Int) : Int := (x + y + y + z + 2) >>> 2
  let avg2 (x y : Int) : Int := (x + y + 1) >>> 1
  -- The edge from the lower left to the upper right. The RFC's E only has the
  -- first 9 of them. So A + i is E + 5 + i, and L + i goes down from E + 3 - i.
  let E := #[L[3]!, L[2]!, L[1]!, L[0]!, P] ++ A
  let e2 (i : Nat) : Int := avg2 E[i]! E[i + 1]!
  let e3 (i : Nat) : Int := avg3 E[i - 1]! E[i]! E[i + 1]!
  let a2 (i : Nat) : Int := e2 (5 + i)
  let a3 (i : Nat) : Int := e3 (5 + i)
  let l2 (i : Nat) : Int := e2 (2 - i)
  let l3 (i : Nat) : Int := e3 (3 - i)
  let l4 : Int := avg3 L[2]! L[3]! L[3]!
  Array.map clamp255 <| match mode with
    | .dc => .replicate 16 ((A[0]! + A[1]! + A[2]! + A[3]! + L[0]! + L[1]! + L[2]! + L[3]! + 4) >>> 3)
    | .tm => Array.ofFn fun i : Fin 16 => L[i.val / 4]! + A[i.val % 4]! - P
    | .ve => #[
      a3 0, a3 1, a3 2, a3 3,
      a3 0, a3 1, a3 2, a3 3,
      a3 0, a3 1, a3 2, a3 3,
      a3 0, a3 1, a3 2, a3 3]
    | .he => #[
      l3 0, l3 0, l3 0, l3 0,
      l3 1, l3 1, l3 1, l3 1,
      l3 2, l3 2, l3 2, l3 2,
      l4, l4, l4, l4]
    | .ld => #[
      a3 1, a3 2, a3 3, a3 4,
      a3 2, a3 3, a3 4, a3 5,
      a3 3, a3 4, a3 5, a3 6,
      a3 4, a3 5, a3 6, avg3 A[6]! A[7]! A[7]!]
    | .rd => #[
      e3 4, e3 5, e3 6, e3 7,
      e3 3, e3 4, e3 5, e3 6,
      e3 2, e3 3, e3 4, e3 5,
      e3 1, e3 2, e3 3, e3 4]
    | .vr => #[
      e2 4, e2 5, e2 6, e2 7,
      e3 4, e3 5, e3 6, e3 7,
      e3 3, e2 4, e2 5, e2 6,
      e3 2, e3 4, e3 5, e3 6]
    | .vl => #[
      a2 0, a2 1, a2 2, a2 3,
      a3 1, a3 2, a3 3, a3 4,
      a2 1, a2 2, a2 3, a3 5,
      a3 2, a3 3, a3 4, a3 6]
    | .hd => #[
      e2 3, e3 4, e3 5, e3 6,
      e2 2, e3 3, e2 3, e3 4,
      e2 1, e3 2, e2 2, e3 3,
      e2 0, e3 1, e2 1, e3 2]
    | .hu => #[
      l2 0, l3 1, l2 1, l3 2,
      l2 1, l3 2, l2 2, l4,
      l2 2, l4, L[3]!, L[3]!,
      L[3]!, L[3]!, L[3]!, L[3]!]

/-- The prediction of subblock i in the macroblock at (x, y), whose subblocks before
    it are decoded (12.3). For those at the right edge, the 4 samples above and
    further to the right are above the next macroblock, also for the three lower
    ones. At the right edge of the frame, the last sample above the macroblock takes
    their place. -/
def predictInMacroblock (plane : Samples) (x y i : Nat) (mode : BMode) : Array Nat :=
  let left := x + 4 * (i % 4)
  let top := y + 4 * (i / 4)
  let above (k : Nat) : Int :=
    if k < 4 || i % 4 < 3 then plane.sample (left + k) (top - 1)
    else plane.sample (min (left + k) (plane.w - 1) : Nat) (y - 1)
  predictSubblock (Array.ofFn fun k : Fin 8 => above k) (Array.ofFn fun k : Fin 4 => plane.sample (left - 1) (top + k))
    (plane.sample (left - 1) (top - 1)) mode

end Kotsubu.Spec.Vp8
