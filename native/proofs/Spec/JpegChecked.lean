import Spec.JpegWritten

/-! # The check of the JPEG writer for squares with samples behind white and black

`square_stays()` in jpeg-writer.c gets the strengths of a square, new levels for it, and which of these are left out. Here is its
calculation with whole numbers, step by step. z3 proves for the compiled code that it's the same (`jpeg_stays` in
native/test/formulas.mjs), with any numbers for all of its inputs. JpegStays.lean proves what a yes means. -/

namespace Kotsubu.Spec.JpegWritten

/-- The lowest 16 bits of a number, with a sign -/
def wrapped (x : Int) : Int := (x + 32768) % 65536 - 32768

/-- What square_stays() knows about waves: 16 / larger, 8 steps, and half a step of the standard times 16. How much a square
    may lose, and its mean. -/
structure Check where
  scale : Nat → Int
  eight : Nat → Int
  half : Nat → Int
  rest : Int
  mean : Int

/-- 16 times a wave -/
def Check.wave (c : Check) (strength : Nat → Int) (k : Nat) : Int := times (strength k) (c.scale k)

/-- 16 times what a wave loses, if it's off by so much -/
def Check.lost (c : Check) (wave off k : Nat) : Int := min 4095 (max 0 ((off : Int) - min (wave : Int) (c.half k)))

/-- Those that stay in the file if this says which levels are left out (0) and which are weak (-1) -/
def staysIn (kept : Nat → Int) (i : Nat) : Bool :=
  let some (i : Nat) : Bool := i ≠ 0 && kept JpegLimits.places[i]! < 0
  some i && (kept JpegLimits.places[i]! < -1 || 2 ≤ i && some (i - 2) || 1 ≤ i && some (i - 1) || i < 63 && some (i + 1) || i < 62 && some (i + 2))

/-- 8 times the waves of the file, in its order -/
def Check.inFile (c : Check) (level kept : Nat → Int) (i : Nat) : Int :=
  let k := JpegLimits.places[i]!
  if i = 0 ∨ staysIn kept i then wrapped (level k * c.eight k) else 0

/-- cos (k (2 i + 1) π / 16) / 2 in 32768 parts, or the same for the mean: wave k at place i -/
def patterns : Array (Array Int) := #[
  #[11585, 11585, 11585, 11585, 11585, 11585, 11585, 11585],
  #[16069, 13623, 9102, 3196, -3196, -9102, -13623, -16069],
  #[15137, 6270, -6270, -15137, -15137, -6270, 6270, 15137],
  #[13623, -3196, -16069, -9102, 9102, 16069, 3196, -13623],
  #[11585, -11585, -11585, 11585, 11585, -11585, -11585, 11585],
  #[9102, -16069, 3196, 13623, -13623, -3196, 16069, -9102],
  #[6270, -15137, 15137, -6270, -6270, 15137, -15137, 6270],
  #[3196, -9102, 13623, -16069, 16069, -13623, 9102, -3196]]

/-- Eight waves back to values, for one row or column -/
def back (x : Nat → Int) (i : Nat) : Int :=
  saturated ((((List.range 8).map fun k => patterns[k]![i]! * x k).sum + 16384) >>> 15)

/-- What is behind white and black in eight times a value: up to 15 levels. White is 127 here. -/
def behindOf (value : Int) : Int := max 0 (min 120 (value - 1020)) + min 0 (max (-120) (value + 1028))

/-- The first look: a weak level may be there or not. The mean is always there. -/
def Check.looksRight (c : Check) (level kept strength : Nat → Int) : Bool :=
  let wave k := c.wave strength k
  let file k := wrapped (2 * wrapped (level k * c.eight k))
  let lost k := c.lost (wave k).natAbs (max (saturated ((if k ≠ 0 ∧ kept k = 0 then 0 else file k) - wave k)).natAbs (if kept k = -1 then (wave k).natAbs else 0)) k
  ((List.range 64).map fun k => lost k * lost k).sum ≤ c.rest && (saturated (file 0 - wave 0)).natAbs ≤ c.mean

/-- The second one, with 8 times the waves of the file, their values in one direction, and the strengths of what is behind white and black -/
def Check.isRight (c : Check) (strength waves first behind : Nat → Int) : Bool :=
  let wave k := c.wave strength k
  let off k := saturated (wrapped (2 * waves k) - wave k)
  let part k := times (behind k) (c.scale k)
  let lost k := c.lost (wave k).natAbs (off k).natAbs k
  let other k := c.lost (wave k).natAbs (saturated (off k - part k)).natAbs k
  ((List.range 64).map fun k => (first k).natAbs).foldl max 0 ≤ 16383 && ((List.range 64).map fun k => other k * other k).sum ≤ c.rest &&
    ((off 0 - part 0).natAbs ≤ c.mean ||
      ((List.range 64).map fun k => lost k * lost k).sum ≤ c.rest && ((off 0).natAbs ≤ c.mean || off 0 < 0 && 0 ≤ off 0 - part 0 || 0 ≤ off 0 && off 0 - part 0 < 0))

end Kotsubu.Spec.JpegWritten
