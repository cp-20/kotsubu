import Spec.Loss

/-! # Examples for the definition of a right lossy picture

Each one shows what a rule in Loss.lean is for: a file that has to be right, or a mistake that has to be
refused. All of them are small pictures that are made here. -/

namespace Kotsubu.Spec.Loss.Examples

abbrev Rgb := UInt8 × UInt8 × UInt8

def picture (w h : Nat) (color : Nat → Nat → Rgb) (alpha : Nat → Nat → UInt8 := fun _ _ => 255) : Picture :=
  .make w h fun x y => let (r, g, b) := color x y; ⟨r, g, b, alpha x y⟩

def gray (level : UInt8) : Rgb := (level, level, level)

/-- A file with shared colors that is made from the source in this way, without losses. Then `change` adds something to
    the brightness, and `tint` to both colors of each group. -/
def made (source : Picture) (way : Way) (change : Nat → Nat → Rat := fun _ _ => 0)
    (tint : Nat → Nat → Rat × Rat := fun _ _ => (0, 0)) (tie : Tie := .stronger) : Values :=
  let r := referenceOf source tie
  let (y, tints) := match way with | .strong => (r.lit, r.strong) | _ => (r.y, r.mean)
  { shared := true, y := .make y.w y.h fun i j => y.at i j + change i j
    tints := .make tints.w tints.h fun i j => ((tints.at i j).1 + (tint i j).1, (tints.at i j).2 + (tint i j).2) }

/-- A file that has a color for each pixel -/
def each (y : Grid Rat) (tints : Grid Tint) : Values := { y, shared := false, tints }

/-- Is the file right if all parts of the picture follow this way? -/
def follows (source : Picture) (quality : Nat) (file : Values) (way : Way) (tie : Tie := .stronger) : Bool :=
  right source quality file false { ways := .make ((source.w + 15) / 16) ((source.h + 15) / 16) fun _ _ => way, tie }

/-- Is it refused, whichever way it follows? -/
def refused (source : Picture) (quality : Nat) (file : Values) : Bool :=
  [Way.own, .mean, .strong].all fun way => [Tie.stronger, .mean, .light].all fun tie => !follows source quality file way tie

/- ---- Rule 1: the mean of a square ---- -/

def flat := picture 16 16 fun _ _ => gray 128

#guard follows flat 80 (made flat .mean fun _ _ => 3) .mean
#guard follows flat 90 (made flat .mean fun _ _ => 2) .mean
#guard refused flat 90 (made flat .mean fun _ _ => 3)
-- One square alone is enough.
#guard refused flat 90 (made flat .mean fun x y => if x < 8 && y < 8 then 3 else 0)
-- The same for a color: the 16 × 16 pixels have 8 × 8 shared colors.
#guard follows flat 80 (made flat .mean (tint := fun _ _ => (3, 0))) .mean
#guard refused flat 80 (made flat .mean (tint := fun _ _ => (0, 3.1)))

/- ---- Rule 2: the detail of a square ---- -/

-- A weak pattern can appear in a square, but not a strong one. (In all four, rule 3 would allow less.)
def checked (much : Rat) (x y : Nat) : Rat := if x ≥ 8 || y ≥ 8 then 0 else if (x + y) % 2 = 0 then much else -much
#guard follows flat 80 (made flat .mean (checked 5)) .mean && refused flat 80 (made flat .mean (checked 5.3))
-- What rounding can lose is free: this pattern may vanish at quality 50, though it's stronger than that.
def pattern := picture 16 16 fun x y => gray (if (x + y) % 2 = 0 then 140 else 116)
#guard follows pattern 50 (made pattern .mean fun x y => 128 - (referenceOf pattern .stronger).y.at x y) .mean
-- The picture ends after one column of the last squares. Their errors behind the edge are free, but the column can't have much.
def narrow := picture 9 8 fun _ _ => gray 128
def column (much : Rat) : Values := made narrow .mean fun x _ => if x = 8 then much else 0
#guard follows narrow 80 (column 7) .mean && !follows narrow 80 (column 8) .mean

/- ---- Rule 3: the whole picture ---- -/

-- A dot in each square gets 13 levels darker. If all other pixels are transparent, that is too much.
def isDot (x y : Nat) : Bool := x % 8 = 3 && y % 8 = 3
def dots (alpha : UInt8) :=
  picture 16 16 (fun x y => gray (if isDot x y then 255 else 0)) fun x y => if isDot x y then 255 else alpha
def darker (x y : Nat) : Rat := if isDot x y then -13 else 0
#guard follows (dots 255) 100 (made (dots 255) .mean darker) .mean
#guard refused (dots 0) 100 (made (dots 0) .mean darker)

/- ---- Two ways to share a color ---- -/

-- Columns of two colors with nearly the same brightness become gray. That is right, because 2 × 2 pixels share a color.
def columns := picture 16 16 fun x _ => if x % 2 = 0 then (180, 101, 128) else (76, 155, 128)
#guard follows columns 95 (made columns .mean) .mean && !follows columns 95 (made columns .mean) .own

-- Green, green, cyan and yellow: the mean of their light is a stronger color.
def four := picture 16 16 fun x y => if y % 2 = 0 then (0, 255, 0) else if x % 2 = 0 then (0, 255, 255) else (255, 255, 0)
#guard follows four 95 (made four .strong) .strong
#guard !follows four 95 (made four .strong) .mean && !follows four 95 (made four .mean) .strong

-- Black and red columns: the stronger color needs another brightness than usual.
def seam := picture 16 16 fun x _ => if x % 2 = 0 then (0, 0, 0) else (255, 0, 0)
#guard follows seam 95 (made seam .strong) .strong
#guard refused seam 95 { made seam .strong with y := (referenceOf seam .stronger).y }

-- Each part of 16 × 16 pixels may follow another way. All others are wrong here.
def wide := picture 32 16 fun x _ => if x % 2 = 0 then (0, 0, 0) else (255, 0, 0)
def halves : Values :=
  let (a, b) := (made wide .mean, made wide .strong)
  { shared := true, y := .make 32 16 fun x y => if x < 16 then a.y.at x y else b.y.at x y
    tints := .make 16 8 fun x y => if x < 8 then a.tints.at x y else b.tints.at x y }
-- Both parts mix their colors at the border between them. So the two columns next to it are a bit off, but not too much.
#guard right wide 80 halves false { ways := .make 2 1 fun x _ => if x = 0 then .mean else .strong }
#guard refused wide 80 halves

/- ---- Only what one sees ---- -/

-- White is stored brighter than 255, and black darker than 0. The screen is the same.
def white := picture 16 16 fun _ _ => gray 255
def black := picture 16 16 fun _ _ => gray 0
#guard follows white 100 (made white .mean fun _ _ => 20) .mean && follows black 100 (made black .mean fun _ _ => -18) .mean
#guard refused white 100 (made white .mean fun _ _ => -2)
-- But only as far as all white pixels have it in common: letters could be hidden in the rest.
#guard refused white 100 (made white .mean fun x _ => if x < 8 then 20 else 0)

-- Nobody sees the color of a transparent pixel. If it spreads to visible ones, it counts.
def half (alpha : UInt8) :=
  picture 16 16 (fun x _ => if x < 8 then gray 128 else (0, 0, 255)) fun x _ => if x < 8 then 255 else alpha
#guard follows (half 0) 90 (made (half 0) .mean (tint := fun i _ => if i > 4 then (90, 0) else (0, 0))) .mean
#guard refused (half 0) 90 (made (half 0) .mean (tint := fun i _ => if i = 4 then (90, 0) else (0, 0)))

-- A sample of 255 in a JPEG file may stand for more. In a WebP file, it's only what it is.
def cut : Values := { made white .mean with y := .make 16 16 fun _ _ => 255 }
#guard cut.means { cut with y := .make 16 16 fun _ _ => 270 } true && !cut.means { cut with y := .make 16 16 fun _ _ => 270 } false
#guard !cut.means { cut with y := .make 16 16 fun _ _ => 254 } true

-- A file with a color for each pixel is right if these are. If shared colors show the same screen, they may be compared, too.
def own : Values := let r := referenceOf columns .stronger; each r.y r.own
#guard follows columns 100 own .own && !follows columns 100 own .mean
def grayed : Values := let v := made columns .mean; each v.y v.each
#guard !follows columns 95 grayed .own
#guard right columns 95 grayed false { ways := .make 1 1 fun _ _ => .mean, taken := some (made columns .mean) }

-- A choice doesn't help if it has the wrong size, or values that show another screen.
#guard !right flat 80 (made narrow .mean) false { ways := .make 1 1 fun _ _ => .mean }
#guard !right flat 80 (made flat .mean fun _ _ => 9) false { ways := .make 1 1 fun _ _ => .mean, taken := some (made flat .mean) }

end Kotsubu.Spec.Loss.Examples
