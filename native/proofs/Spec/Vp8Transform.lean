import Spec.Lossy
import Spec.Vp8Tokens

/-! # From levels to samples (RFC 6386, 14)

A level is a multiple of a step. Each of these products says how strong a pattern
is in a square of 4 × 4 samples. The transforms add up the patterns with integers.
For Y2 the values of a square aren't samples: they are the strengths of the first
pattern in the 16 subblocks of Y. -/

namespace Kotsubu.Spec.Vp8

/- ---- Steps ---- -/

/-- The steps of a segment (9.3, 9.6, 14.1, `dequant_init` in 20.4). A sum of indices
    can be behind both ends of the tables. Then the nearest entry counts. libvpx also
    moves the index of a segment into the tables before it adds the differences. The
    code in 20.4 keeps the steps if the index is the same as before. That is only to
    save time, and nothing is left from another picture here. -/
def Header.steps (h : Header) (segment : Nat) : Steps :=
  let change := h.segmentation.quantizer[segment]!
  let base : Int := if h.segmentation.absolute then change else h.quant.yAc + change
  let place (delta : Int) : Nat := (max 0 (min 127 (base + delta))).toNat
  { mean := meanSteps[place h.quant.yDc]!
    waves := waveSteps[place 0]!
    secondMean := 2 * meanSteps[place h.quant.y2Dc]!
    secondWaves := max 8 (waveSteps[place h.quant.y2Ac]! * 155 / 100)
    colorMean := min 132 meanSteps[place h.quant.uvDc]!
    colorWaves := waveSteps[place h.quant.uvAc]! }

#guard meanSteps.size == 128 && waveSteps.size == 128

/-- 16 levels row by row, and the steps of the first one and of all others -/
structure Block where
  levels : Array Int
  dc : Nat
  ac : Nat
  deriving Inhabited

/-- The levels of a subblock whose tokens start at this place of the zigzag order -/
def Block.of (first : Nat) (levels : Levels) (dc ac : Nat) : Block where
  levels := Array.ofFn fun k : Fin 16 =>
    let n := zigzag.toList.idxOf k.val
    if n < first then 0 else levels.getD (n - first) 0
  dc := dc
  ac := ac

def Block.step (b : Block) (k : Nat) : Nat := if k = 0 then b.dc else b.ac

/-- 14.1: levels times steps -/
def Block.products (b : Block) : Array Int := b.levels.mapIdx fun k level => level * b.step k

/- ---- The inverse transforms ---- -/

/-- The products, and what a transform keeps between its passes, "are all stored as
    arrays of 16-bit signed integers" (14.1, 14.3, 14.4). In files of encoders, they
    fit there by far, because residues are differences between samples. Decoders
    differ if they don't fit. -/
def fits (values : Array Int) : Read Unit :=
  rule "the numbers in the transforms fit into 16 bits" (values.all fun v => -2 ^ 15 ≤ v && v < 2 ^ 15)

/-- A transform of 4 × 4 numbers: first of the columns, and then of the rows. At the
    end, all values are divided by 8, so they always fit into 16 bits. The sums before
    that can have more, as in the RFC's code. Decoders that calculate them with 16
    bits show other samples then. -/
def inverse (one : (i0 i1 i2 i3 : Int) → List Int) (round : Int) (input : Array Int) : Read (Array Int) := do
  fits input
  let columns := (List.range 4).map fun x => one input[x]! input[4 + x]! input[8 + x]! input[12 + x]!
  let middle := Array.ofFn fun k : Fin 16 => columns[k.val % 4]![k.val / 4]!
  fits middle
  let rows := (List.range 4).flatMap fun y =>
    one middle[4 * y]! middle[4 * y + 1]! middle[4 * y + 2]! middle[4 * y + 3]!
  return (rows.map fun (value : Int) => (value + round) >>> 3).toArray

/-- `vp8_short_inv_walsh4x4_c` (14.3) for a column or a row -/
def wht1 (i0 i1 i2 i3 : Int) : List Int :=
  let a1 := i0 + i3
  let b1 := i1 + i2
  let c1 := i1 - i2
  let d1 := i0 - i3
  [a1 + b1, c1 + d1, a1 - b1, d1 - c1]

/-- The inverse WHT (14.3) -/
def inverseWht : Array Int → Read (Array Int) := inverse wht1 3

/-- x · √2 · sin(π / 8), for 35468 = `sinpi8sqrt2` (14.4) -/
def timesSin (x : Int) : Int := (x * 35468) >>> 16

/-- x · √2 · cos(π / 8), for 20091 = `cospi8sqrt2minus1` (14.4) -/
def timesCos (x : Int) : Int := x + (x * 20091) >>> 16

/-- `short_idct4x4llm_c` (14.4) for a column or a row -/
def dct1 (i0 i1 i2 i3 : Int) : List Int :=
  let a1 := i0 + i2
  let b1 := i0 - i2
  let c1 := timesSin i1 - timesCos i3
  let d1 := timesCos i1 + timesSin i3
  [a1 + d1, b1 + c1, b1 - c1, a1 - d1]

/-- The inverse DCT (14.4) -/
def inverseDct : Array Int → Read (Array Int) := inverse dct1 4

/- ---- What the transforms mean ---- -/

/-- Number k has k changes of the sign from left to right. These are the exact
    numbers in 14.4: √2 · cos(π / 8) and √2 · sin(π / 8), up to 16 bits behind the
    point. -/
def dctWaves : Array (Array Rat) :=
  let c : Rat := 1 + 20091 / 65536
  let s : Rat := 35468 / 65536
  #[#[1, 1, 1, 1], #[c, s, -s, -c], #[1, -1, -1, 1], #[s, -c, c, -s]]

def whtWaves : Array (Array Rat) := #[#[1, 1, 1, 1], #[1, 1, -1, -1], #[1, -1, -1, 1], #[1, -1, 1, -1]]

/-- What the strength 1 of pattern 4v + u adds to a square, without any rounding:
    the product of wave u from left to right and wave v from top to bottom -/
def patterns (waves : Array (Array Rat)) : Array (Array Rat) :=
  Array.ofFn fun k : Fin 16 => Array.ofFn fun i : Fin 16 =>
    waves[k.val % 4]![i.val % 4]! * waves[k.val / 4]![i.val / 4]! / 8

def dctPatterns : Array (Array Rat) := patterns dctWaves

def whtPatterns : Array (Array Rat) := patterns whtWaves

/-- Is this transform of a single strength its pattern, up to rounding? -/
def means (transform : Array Int → Read (Array Int)) (patterns : Array (Array Rat)) : Bool :=
  (List.range 16).all fun k => [-9999, -1000, 1000, 9999].all fun strength =>
    match transform (Array.ofFn fun i : Fin 16 => if i.val = k then strength else 0) with
    | .ok values => (values.zip patterns[k]!).all fun (value, one) => distance value (strength * one) ≤ 1
    | .error _ => false

#guard means inverseDct dctPatterns
#guard means inverseWht whtPatterns

/-- The patterns of a macroblock with Y2, for its 16 × 16 samples. The first 16 are
    those of Y2. They are constant in each subblock, because the first pattern of the
    DCT is 1 / 8 everywhere. Then there are 15 more of each subblock. -/
def macroblockPatterns : Array (Array Rat) :=
  let at16 (value : (square place : Nat) → Rat) : Array Rat := Array.ofFn fun i : Fin 256 =>
    let x := i.val % 16
    let y := i.val / 16
    value (4 * (y / 4) + x / 4) (4 * (y % 4) + x % 4)
  let y2 := Array.ofFn fun k : Fin 16 => at16 fun square _ => whtPatterns[k.val]![square]! / 8
  let y := (List.range 16).flatMap fun square => (List.range 15).map fun k =>
    at16 fun other place => if other = square then dctPatterns[k + 1]![place]! else 0
  y2 ++ y.toArray

/-- Are all of these at right angles to each other? Zeros in the second one of two
    patterns add nothing. -/
def atRightAngles (patterns : Array (Array Rat)) : Bool :=
  (List.range patterns.size).all fun k =>
    let some := (patterns[k]!.zipIdx.filter fun (value, _) => value != 0).toList
    some != [] && (List.range k).all fun j => total (some.map fun (value, i) => value * patterns[j]![i]!) == 0

#guard atRightAngles dctPatterns
#guard macroblockPatterns.size == 256 && atRightAngles macroblockPatterns

end Kotsubu.Spec.Vp8
