import Spec.Contract

/-! # Right and wrong results

Each example has a source, a result and the pictures between. `faults` lists the claims
that are false, so nothing is left for a right result. The wrong results come from reviews:
earlier versions of the contract accepted most of them.

There are no real files here. The movies are what a reader would find in them. -/

namespace Kotsubu.Spec.Examples

/- ---- Tools ---- -/

def plain (w h : Nat) (v : α) : Grid α := .make w h fun _ _ => v
def gray (v : UInt8) (a : UInt8 := 255) : Color := ⟨v, v, v, a⟩
def pixel (v : UInt8) (a : UInt8 := 255) : Picture := plain 1 1 (gray v a)
instance : Inhabited (Grid UInt8) := ⟨plain 0 0 0⟩
def row (values : List Color) : Picture := .make values.length 1 fun x _ => values[x]!
def column (values : List Color) : Picture := .make 1 values.length fun _ y => values[y]!

def frame (p : Picture) (front : Bool := false) (time : Rat := 10) : Step :=
  { place := ⟨0, 0, p.w, p.h⟩, image := .pixels (p.map Color.light), front, time }

/-- A picture of the size of the first step, with these steps -/
def movie (steps : List Step) (kind : Kind := .png) : Movie :=
  let place := (steps.headD (frame (pixel 0))).place
  { kind, animated := steps.length > 1, w := place.w, h := place.h, steps }

def still (image : Image) (kind : Kind := .png) : Movie :=
  let (w, h) := image.size
  { kind, w, h, steps := [{ place := ⟨0, 0, w, h⟩, image, time := 0 }] }

def picture (p : Picture) : Movie := movie [frame p]

/-- Another program that only accepts AVIF files whose colors are at most 9 levels off, and that
    knows no SVG files -/
def other : Trusted where
  read _ := .error (.undefined "AVIF")
  svg _ := false
  measure _ := .error (.undefined "SVG")
  strict _ := true
  close _ := Grid.both fun a b => distance a.r.toNat b.r.toNat ≤ 9

/-- The first bytes of a file of this kind, which say what a damaged file is -/
def first : Kind → File
  | .png => ⟨#[0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a]⟩
  | .jpeg => ⟨#[0xff, 0xd8, 0xff]⟩
  | .gif => "GIF89a".toUTF8
  | .bmp => "BM".toUTF8
  | .webp => "RIFF    WEBP".toUTF8
  | .tiff => ⟨#[0x49, 0x49, 42, 0]⟩
  | .avif => ⟨#[0, 0, 0, 16]⟩ ++ "ftypavif    ".toUTF8
  | .heic => ⟨#[0, 0, 0, 16]⟩ ++ "ftypheic    ".toUTF8
  | .svg => .empty

#guard [Kind.png, .jpeg, .gif, .bmp, .webp, .tiff, .avif, .heic].all fun k => signature (first k) = some k

/-- What a program should say about a file with this movie -/
def stated (m : Movie) : Result :=
  { file := .empty, format := m.kind.name, contentType := m.kind.type, w := m.w, h := m.h, frames := m.steps.length }

/-- The names of all false claims. The one about the file itself has its own examples. -/
def names (claims : Claims) : List String :=
  (claims.filter fun (name, holds) => !holds && name != "the file keeps all rules of its format").map (·.1)

/-- The names of all false claims, if the result says this -/
def faultsOf (job : Job) (source target : Movie) (b : Between) (r : Result) : List String :=
  names (claims other { job with file := first source.kind } source target b r)

/-- The names of all false claims for a file with the right format -/
def faults (job : Job) (source target : Movie) (b : Between) : List String :=
  let target := { target with kind := job.format.kind }
  faultsOf job source target b (stated target)

def png : Job := { file := .empty, format := .png }
def webp (quality : Nat) : Job := { file := .empty, quality }

/-- The pictures between if every frame is a whole picture -/
def frames (all reduced : List Picture) : Between :=
  { frames := all, reduced := reduced.map .pixels }

/-- The weights that a program has for this kernel, whose sum is `one`, or a bit less -/
def rounded (k : Kernel) (a : Axis) (one : Nat) : List Weights :=
  (List.range a.pixels).map fun i =>
    let shares := (List.range a.count).map (k.share a i)
    let unit := one / total shares
    let near (x : Rat) : Int := (x + 1 / 2).floor
    let sums := (sums shares).map fun sum => near (unit * sum)
    { first := 0, values := if k = .lanczos then (sums.zip (0 :: sums)).map fun (sum, before) => sum - before
                            else shares.map fun share => near (unit.floor * share) }

/-- The weights for a picture that becomes smaller -/
def weights (k : Kernel) (p q : Picture) (one : Nat := 254) : List Reduction :=
  let axis (samples pixels block : Nat) : Axis := { samples, block, step := samples / pixels, pixels }
  let rows := if k = .lanczos then 2 ^ 14 else one
  let (x, y) := if k = .lanczos then blockSides p.w p.h q.w q.h else (1, 1)
  [{ kernel := k, across := rounded k (axis p.w q.w x) (2 ^ 14), down := rounded k (axis p.h q.h y) rows }]

/- ---- Pictures without losses ---- -/

def copied (p q : Picture) : List String := faults png (picture p) (picture q) (frames [p] [p])

#guard copied (pixel 7) (pixel 7) = []
#guard copied (pixel 7) (pixel 8) = ["a lossless result has exactly the reduced pixels"]
#guard copied (pixel 7) (pixel 7 254) = ["a lossless result has exactly the reduced pixels"]
-- Nobody sees the color of a transparent pixel.
#guard copied (pixel 7 0) (pixel 99 0) = []
-- Nothing may be left over in the pictures between.
#guard faults png (picture (pixel 7)) (picture (pixel 7)) { frames [pixel 7] [pixel 7] with targets := [[pixel 7 |>.map (·.r)]] } =
  ["only lossy results have planes"]
#guard faults png (picture (pixel 7)) (picture (pixel 7)) { frames [pixel 7] [pixel 7] with targets := [[], []] } =
  ["there are planes for the frames only"]

/-- The numbers from 1 to 6, turned as orientation 6 says, by a quarter to the right -/
def turnedRight (numbers : List Nat) : List String :=
  let p : Picture := .make 3 2 fun x y => gray (.ofNat (1 + x + 3 * y))
  let q : Picture := .make 2 3 fun x y => gray (.ofNat numbers[2 * y + x]!)
  faults png { picture p with orientation := 6 } (picture q) (frames [p] [q])

#guard turnedRight [4, 1, 5, 2, 6, 3] = []
#guard turnedRight [3, 6, 2, 5, 1, 4] = ["the result has weighted means of the pixels"]

/-- A pixel with 16 bits for each number -/
def deep (v a : Nat) (q : Picture) : List String :=
  let light (n : Nat) : Rat := n * 255 / 65535
  let p : Grid Light := plain 1 1 (Light.fade (.solid (light v) (light v) (light v)) (light a))
  faults png (still (.pixels p)) (picture q) (frames [q] [q])

-- 32896 is 128 · 257. In the middle between two of these numbers, the level changes.
#guard deep 32896 65535 (pixel 128) = [] && deep 33024 65535 (pixel 128) = [] && deep 33025 65535 (pixel 129) = []
#guard deep 33025 65535 (pixel 128) = ["the frames have the pixels of the file"]
#guard deep 65535 129 (pixel 255 1) = [] && deep 65535 128 (pixel 255 1) = ["the frames have the pixels of the file"]

/- ---- Smaller pictures ---- -/

def smaller (k : Kernel) (p q : Picture) : List String :=
  faults { png with width := some q.w, height := some q.h } (picture p) (picture q)
    { frames [p] [q] with reductions := weights k p q }

/-- A black picture with 3 × 2 pixels in a box of 2 × 1 -/
def boxed (q : Picture) : List String :=
  let p := plain 3 2 (gray 0)
  faults { png with width := some 2, height := some 1 } (picture p) (picture q)
    { frames [p] [q] with reductions := weights .average p q }

-- The side that follows from the other one is 1.5 long, and rounded down.
#guard boxed (plain 1 1 (gray 0)) = []
#guard "the size is right" ∈ boxed (plain 2 1 (gray 0))

-- A flat area stays exactly as it is, whatever its size.
#guard smaller .average (column (.replicate 60 (gray 255))) (pixel 255) = []
#guard [.average, .lanczos].all fun k => [pixel 254, pixel 0, pixel 0 0, pixel 255 254].all fun q =>
  smaller k (column (.replicate 60 (gray 255))) q = ["the result has weighted means of the pixels"]

-- Lanczos would give the first pixel more alpha than there is. Its color stays the same.
#guard smaller .lanczos (row [gray 128, gray 128, gray 0 0]) (row [gray 128, gray 128 88]) = []
#guard smaller .average (row [gray 128, gray 128, gray 0 0]) (row [gray 128, gray 128 85]) = []
#guard smaller .average (row [gray 128, gray 128, gray 0 0]) (row [gray 128, gray 120 85]) ≠ []

-- Black and transparent rows in turn make black with half of the alpha, and nothing else.
def fence (rows : Nat) : Picture := column ((List.range rows).map fun y => gray 0 (if y % 2 = 0 then 255 else 0))
#guard smaller .average (fence 64) (pixel 0 128) = []
#guard [pixel 255 128, pixel 0 0, pixel 1 128, pixel 0 126, pixel 0 255].all fun q =>
  smaller .average (fence 64) q = ["the result has weighted means of the pixels"]
-- A still picture only has averages of up to 64 rows.
#guard smaller .average (fence 66) (pixel 0 128) = ["the kernel fits to the file"]

-- A transparent pixel can't change others which it doesn't touch, and nothing can't become something.
#guard smaller .average (column [gray 255 0, gray 255 0]) (pixel 0 1) ≠ []
#guard smaller .average (column [gray 255 1, gray 255 1]) (pixel 0 0) ≠ []
#guard smaller .average (column [gray 99 254, gray 99 254]) (pixel 99 254) = []
#guard smaller .average (column [gray 99 254, gray 99 254]) (pixel 98 253) ≠ []
#guard smaller .average (row [gray 0, gray 0, gray 255, gray 255 0]) (row [gray 0, gray 255 128]) = []
#guard smaller .average (row [gray 0, gray 0, gray 255, gray 255 0]) (row [gray 1 254, gray 255 128]) ≠ []

-- With alpha 1, there are only two levels of light. So the color isn't precise, but alpha is.
def faint : Picture := column (.replicate 7 (gray 4 1))
#guard smaller .lanczos faint (pixel 4 1) = [] && smaller .lanczos faint (pixel 6 1) = []
#guard smaller .lanczos faint (pixel 40 1) ≠ [] && smaller .lanczos faint (pixel 4 2) ≠ []
-- All three colors belong to the same amount of alpha, so gray doesn't become blue.
def faintGray : Picture := column (.replicate 7 (gray 200 1))
#guard smaller .average faintGray (pixel 200 1) = [] && smaller .average faintGray (pixel 180 1) = []
#guard smaller .average faintGray (row [⟨180, 255, 255, 1⟩]) = ["the result has weighted means of the pixels"]

/-- A white column in a black picture with 9 × 8 pixels, which becomes one pixel -/
def blockAt (column : Nat) (q : Picture) (sides : Nat × Nat := (3, 4)) : List String :=
  let p : Picture := .make 9 8 fun x _ => gray (if x = column then 255 else 0)
  let axis (samples block : Nat) : Axis := { samples, block, step := samples, pixels := 1 }
  let r : Reduction := { kernel := .lanczos, across := rounded .lanczos (axis 9 sides.1) (2 ^ 14), down := rounded .lanczos (axis 8 sides.2) (2 ^ 14) }
  faults { png with width := some q.w, height := some q.h } (picture p) (picture q) { frames [p] [q] with reductions := [r] }

-- Three blocks of three columns. Those at the ends are further away, and count less.
#guard (List.range 9).all fun x =>
  let level := if x / 3 = 1 then 32 else 26
  blockAt x (pixel level) = [] && blockAt x (pixel (level - 1)) ≠ [] && blockAt x (pixel (level + 2)) ≠ []
#guard [(1, 1), (2, 2), (4, 4), (3, 2)].all fun sides => "the weights are those of the kernel" ∈ blockAt 0 (pixel 26) sides

-- Fine stripes become gray, also in the middle of an odd number. 37 columns have no blocks, and 55 have blocks of three.
def fineStripes (w h : Nat) (levels : List UInt8) : List String :=
  smaller .lanczos (.make w h fun x _ => gray (if x % 2 = 0 then 255 else 0)) (row (levels.map (gray ·)))
#guard fineStripes 37 4 [138, 125, 128, 127, 127, 127, 128, 125, 138] = [] && fineStripes 37 4 [138, 125, 128, 127, 159, 127, 128, 125, 138] ≠ []
#guard fineStripes 55 6 [139, 126, 128, 128, 128, 128, 128, 126, 139] = [] && fineStripes 55 6 [139, 126, 128, 128, 159, 128, 128, 126, 139] ≠ []

-- A one-pixel frame stays equally bright at all four corners.
#guard
  let p : Picture := .make 45 45 fun x y => gray (if x % 44 = 0 || y % 44 = 0 then 255 else 0)
  let small (levels : List UInt8) : Picture := .make 2 2 fun x y => gray levels[2 * y + x]!
  smaller .lanczos p (small [15, 15, 15, 15]) = [] && smaller .lanczos p (small [0, 37, 37, 68]) ≠ []

-- A symmetric double line should give equal corners.
#guard
  let p : Picture := .make 9 9 fun x y =>
    gray (if [0, 3, 5, 8].contains x || [0, 3, 5, 8].contains y then 255 else 0)
  let skew : Picture := .make 2 2 fun x y => gray [185, 168, 168, 145][2 * y + x]!
  smaller .lanczos p (plain 2 2 (gray 168)) = [] && smaller .lanczos p skew ≠ []

/-- A picture with blocks of 2 × 2 pixels: the left half has another color -/
def twoColors (left right : Color) (q : Picture) : List String := smaller .lanczos (.make 8 4 fun x _ => if x < 4 then left else right) q

-- What nobody sees has no color, and flat areas stay as they are.
#guard twoColors (gray 77) (gray 77) (row [gray 77, gray 77]) = [] && twoColors (gray 77) (gray 77) (row [gray 77, gray 78]) ≠ []
#guard twoColors (gray 77 255) (gray 200 0) (row [gray 200 255, gray 77 0]) ≠ []

/-- A column that becomes this pixel with these weights, whatever the kernel says -/
def weighted (k : Kernel) (values : List Int) (p : Picture) (q : Color) : List String :=
  let q := plain 1 1 q
  faults { png with height := some 1 } (picture p) (picture q)
    { frames [p] [q] with reductions := [{ kernel := k, across := [⟨0, [2 ^ 14]⟩], down := [⟨0, values⟩] }] }

-- Every row counts as much as the others. So nobody can choose the light ones.
def lines : Picture := column ((List.range 64).map fun y => gray (if y % 2 = 0 then 0 else 255))
def pairs (first second : Int) : List Int := (List.replicate 32 [first, second]).flatten
#guard weighted .average (pairs 3 3) lines (gray 128) = [] && weighted .average (pairs 4 4) lines (gray 127) = []
#guard weighted .average (pairs 1 0) lines (gray 0) = ["the weights are those of the kernel"]
#guard weighted .average (pairs 0 1) lines (gray 255) = ["the weights are those of the kernel"]
#guard weighted .average (pairs 3 2) lines (gray 102) = ["the weights are those of the kernel"]
#guard weighted .average (pairs 2 3) lines (gray 153) = ["the weights are those of the kernel"]
#guard weighted .average (pairs 1 1) lines (gray 128) = ["the weights are those of the kernel"]

-- What is the same everywhere stays the same, also with little alpha.
def faded (v a : UInt8) : Picture := plain 1 64 (gray v a)
#guard weighted .average (pairs 3 3) (faded 0 1) (gray 0 1) = []
#guard weighted .average (pairs 3 3) (faded 0 1) (gray 0 0) = ["the result has weighted means of the pixels"]
#guard weighted .average (pairs 3 3) (faded 99 254) (gray 99 254) = []
#guard weighted .average (pairs 3 3) (faded 99 254) (gray 98 253) = ["the result has weighted means of the pixels"]
-- A transparent pixel has no color which others could get, whatever a program says about it.
def halfClear (hidden : UInt8) : Picture := column ((List.range 64).map fun y => if y % 2 = 0 then gray 0 1 else gray hidden 0)
#guard [0, 255].all fun hidden => weighted .average (pairs 3 3) (halfClear hidden) (gray 0 1) = []
#guard [0, 255].all fun hidden =>
  weighted .average (pairs 3 3) (halfClear hidden) (gray 255 1) = ["the result has weighted means of the pixels"]
#guard [0, 255].all fun hidden =>
  let p := column ((List.range 64).map fun y => if y < 32 then gray 254 else gray hidden 0)
  weighted .average (pairs 3 3) p (gray 254 128) = [] && weighted .average (pairs 3 3) p (gray 252 128) ≠ []
-- Rounding can change a translucent color, but in the same way everywhere, whatever the unit of
-- the weights is.
def twoTimes (first second : Color) (weight : Int := 3) : List String :=
  let (p, q) := (plain 1 128 (gray 99 254), column [first, second])
  faults { png with height := some 2 } (picture p) (picture q)
    { frames [p] [q] with reductions := [{ kernel := .average, across := [⟨0, [2 ^ 14]⟩]
                                           down := [⟨0, .replicate 64 3⟩, ⟨64, .replicate 64 weight⟩] }] }
#guard twoTimes (gray 99 254) (gray 99 254) = [] && twoTimes (gray 98 254) (gray 98 254) = []
#guard [3, 4].all fun weight => twoTimes (gray 98 254) (gray 100 254) weight = ["the result has weighted means of the pixels"]
-- Only pixels with some light have something to round. Here that's a white column of 64.
def oneColumn (v : UInt8) : List String :=
  let (p, q) := (.make 64 64 fun x _ => if x = 0 then gray 255 else default, pixel v 4)
  faults { png with width := some 1 } (picture p) (picture q)
    { frames [p] [q] with reductions := [{ kernel := .average, across := [⟨0, .replicate 64 256⟩], down := [⟨0, .replicate 64 3⟩] }] }
#guard oneColumn 255 = [] && oneColumn 205 = ["the result has weighted means of the pixels"]

/-- A row of 8192 pixels becomes a single one, and each of them has this weight. -/
def longRow (weight : Int) : Bool :=
  Reduction.right { kernel := .average, across := [⟨0, .replicate 8192 weight⟩], down := [⟨0, [254]⟩] }
    { samples := 8192, step := 8192, pixels := 1 } { samples := 1, step := 1, pixels := 1 }
-- These are as many pixels as a side can have. For fewer, 2^14 has room for more.
#guard longRow 2 && !longRow 1
-- Weights for rows that aren't there
#guard weighted .average [0, 0, 128] (plain 1 2 (gray 8)) (gray 8) =
  ["the weights are those of the kernel", "the result has weighted means of the pixels"]

-- Whole numbers can't be closer to the kernel than this. Row 25 of 131 covers 100, 131 and 27
-- parts of three rows from 258.
def tall : Axis := { samples := 258, step := 258 / 131, pixels := 131 }
#guard [Kernel.average, .two].all fun k => Weights.right ⟨49, [98, 129, 27]⟩ k tall 25 128
#guard !Weights.right ⟨49, [99, 129, 26]⟩ .average tall 25 128
#guard !Weights.right ⟨49, [98, 129, 27]⟩ .average tall 26 128
#guard !Weights.right ⟨49, [2, 2, 1]⟩ .average tall 25 128

/- ---- Kernels of animations ---- -/

/-- Two frames of a file of this kind, reduced to a single pixel each -/
def reduced (kind : Kind) (k : Kernel) (p₁ p₂ : Picture) (v₁ v₂ : Color) : List String :=
  let q (c : Color) : Picture := plain 1 1 c
  faults { png with width := some 1, height := some 1 } (movie [frame p₁, frame p₂] kind) (movie [frame (q v₁), frame (q v₂)])
    { frames [p₁, p₂] [q v₁, q v₂] with reductions := weights k p₁ (q v₁) }

def striped : Picture := row [gray 0, gray 255, gray 0, gray 0, gray 255, gray 0]
#guard reduced .png .average striped striped (gray 85) (gray 85) = []
#guard reduced .png .two striped striped (gray 255) (gray 255) = ["the kernel fits to the file"]

-- Two points are for GIF files with long runs of a color in their first frame. The colors of
-- transparent pixels don't matter.
def calm (hidden : Bool) : Picture := .make 101 1 fun x _ => gray (if hidden then .ofNat x else 0) 0
def dots : Picture := .make 101 1 fun x _ => gray (if x = 25 || x = 75 then 255 else 0)
#guard [false, true].all fun hidden => reduced .gif .two (calm hidden) dots (gray 0 0) (gray 255) = []
#guard reduced .png .two (calm false) dots (gray 0 0) (gray 255) = ["the kernel fits to the file"]
#guard reduced .png .average (calm false) dots (gray 0 0) (gray 5) = []
#guard reduced .gif .average (calm false) dots (gray 0 0) (gray 5) = ["the kernel fits to the file"]

-- They are also for all animations with more than 64 rows for a new one, and Lanczos never is.
def band (h : Nat) : Picture := .make 1 h fun _ y => gray (if 20 ≤ y && y < 45 then 255 else 0)
#guard reduced .png .two (band 65) (band 65) (gray 0) (gray 0) = []
#guard reduced .png .average (band 65) (band 65) (gray 98) (gray 98) = ["the kernel fits to the file"]
#guard reduced .png .average (band 64) (band 64) (gray 100) (gray 100) = []
#guard "the kernel fits to the file" ∈ reduced .png .lanczos (band 65) (band 65) (gray 111) (gray 111)

/- ---- Animations ---- -/

/-- An animation whose screens are given, and a result with whole pictures -/
def played (steps : List Step) (all shown : List Picture) : List String :=
  faults png (movie steps) (movie (shown.map frame)) (frames all shown)

-- Black in front of black stays black, and errors can't add up.
def layers : List Step := frame (pixel 0) :: List.replicate 255 (frame (pixel 0 1) true)
def always0 : List Picture := pixel 0 :: List.replicate 255 (pixel 0 1)
#guard played layers always0 (List.replicate 256 (pixel 0)) = []
#guard played layers always0 ((List.range 256).map fun i => pixel (.ofNat i)) = ["the result has weighted means of the pixels"]

-- White with less than half a level of alpha is nothing, however often it's there.
def veils : List Step :=
  let veil : Rat := 128 / 257
  frame (pixel 0) :: List.replicate 128 { frame (pixel 255 1) true with image := .pixels (plain 1 1 ⟨veil, veil, veil, veil⟩) }
#guard played veils (pixel 0 :: List.replicate 128 (pixel 255 0)) (List.replicate 129 (pixel 0)) = []
#guard played veils (pixel 0 :: List.replicate 128 (pixel 255 1)) ((List.range 129).map fun i => pixel (.ofNat i)) =
  ["the frames have the pixels of the file"]

#guard played [frame (pixel 1), frame (pixel 2)] [pixel 1, pixel 2] [pixel 1, pixel 2] = []
#guard played [frame (pixel 1), frame (pixel 2)] [pixel 1, pixel 2] [pixel 2, pixel 1] ≠ []
#guard played [frame (pixel 1), frame (pixel 2)] [pixel 1, pixel 2] [pixel 1] ≠ []

-- After the second frame, the first one comes back.
def back : List Step := [frame (pixel 0), { frame (pixel 255) with after := .restore }, frame (pixel 9 0) true]
#guard played back [pixel 0, pixel 255, pixel 9 0] [pixel 0, pixel 255, pixel 0] = []

-- Each picture has to lie inside of the screen.
def outside : Step := { frame (pixel 5) with place := ⟨1, 0, 1, 1⟩ }
#guard played [frame (pixel 5), outside] [pixel 5, pixel 5] [pixel 5, pixel 5] = ["the description of the source is complete"]
#guard faults png (movie []) (movie []) {} ≠ []

/-- A result may leave out what stays the same. -/
def held (second : UInt8) : List String :=
  faults (webp 100) (movie [frame (pixel 5), frame (pixel second)]) (movie [frame (pixel 5), frame (pixel 0 0) true])
    (frames [pixel 5, pixel second] [pixel 5, pixel second])
#guard held 5 = []
#guard held 6 = ["what stays on the screen doesn't change in the source"]

/-- An animation with these times, before and after -/
def timed (format : Format) (before after : List Rat) (plays shown : Option Nat := none) : List String :=
  let p := pixel 0
  let all := List.replicate before.length p
  let made (times : List Rat) := movie (times.map fun t => frame p false t)
  faults { png with format, quality := 100 } { made before with plays } { made after with plays := shown } (frames all all)

-- Six frames of 1 / 96 s take 62.5 ms.
#guard timed .webp (.replicate 6 (1000 / 96)) [10, 11, 10, 11, 10, 11] = []
#guard timed .webp (.replicate 6 (1000 / 96)) (.replicate 6 10) = ["each frame has its time"]
#guard timed .webp [1, 100] [100, 1] = ["each frame has its time"]
-- Errors can't add up, although a frame of an AVIF file has at least 1 ms.
#guard timed .avif [1 / 2, 0] [1, 1] = []
#guard timed .avif (1000 / 2003 :: .replicate 9 1) (.replicate 10 1) = []
#guard timed .avif (1000 / 2003 :: .replicate 9 1) [1, 2, 1, 2, 1, 2, 1, 2, 1, 2] = ["each frame has its time"]
-- WebP has 24 bits for a time, and APNG 16 with a unit.
#guard timed .webp [65535000, 1] [16777215, 1] = []
#guard timed .png [65535000, 1] [16777000, 1] = []
#guard timed .png [65535000, 1] [16777500, 1] = ["each frame has a time for such a file", "each frame has its time"]
#guard timed .png [16000000, 1] [16000000, 1] = []
#guard timed .png [16000000, 1] [16000500, 1] = ["each frame has a time for such a file", "each frame has its time"]
#guard timed .png [70000, 70000] [70005, 69995] = ["each frame has a time for such a file", "each frame has its time"]
#guard timed .png [70000, 70000] [70010, 69990] = ["each frame has its time"]

#guard timed .png [10, 10] [10, 10] (some 2000000000) (some 2000000000) = []
#guard timed .webp [10, 10] [10, 10] (some 65536) (some 65535) = []
#guard timed .webp [10, 10] [10, 10] none (some 65535) = ["it plays as often"]
-- 600 frames of more than four hours, 2^31 - 1 times, would take more milliseconds than 64 bits have.
def ages : List Rat := .replicate 600 16000000
#guard timed .avif ages ages (some (2 ^ 31 - 1)) (some ((2 ^ 64 - 2) / 9600000000)) = []
#guard timed .avif ages ages (some (2 ^ 31 - 1)) (some (2 ^ 31 - 1)) = ["it plays as often as such a file can say", "it plays as often"]

/- ---- The form of a result ---- -/

/-- A white picture, and a white result with something else -/
def white (job : Job) (change : Movie → Movie) (say : Result → Result := id) (size : Nat × Nat := (1, 1)) : List String :=
  let p := plain size.1 size.2 (gray 255)
  let target := change { picture p with kind := job.format.kind }
  faultsOf job (picture p) target (frames [p] [p]) (say (stated target))

#guard white png id = []
-- The file and the stated format have to be the right ones.
#guard white png ({ · with kind := .gif }) = ["the format is the one that was asked for"]
#guard white { png with format := .avif } ({ · with kind := .heic }) = ["the format is the one that was asked for"]
#guard white png id ({ · with format := "gif" }) = ["the format is the one that was asked for"]
#guard white png id ({ · with contentType := "image/jpeg" }) = ["the format is the one that was asked for"]
#guard "the file has this size and number of frames" ∈ white png id ({ · with h := 9999 })
#guard "the file has this size and number of frames" ∈ white png id ({ · with frames := 0 })
-- A program for still pictures would show something else.
#guard white png ({ · with cover := true }) = ["only animations say that they move"]
#guard white png ({ · with animated := true }) = ["only animations say that they move"]
#guard white png ({ · with orientation := 3 }) = ["the picture isn't turned any more"]
-- A picture can be too large.
#guard white png id (size := (8193, 1)) = ["the result isn't too large", "the source isn't too large"]

/-- A damaged source of this kind can have any result, but only with the right form. -/
def recovered (job : Job) (target : Movie) (source : Kind := .gif) : List String :=
  names (formClaims other { job with file := first source } target (stated target))
#guard recovered { png with width := some 2 } (picture (plain 2 2 (gray 0))) = []
#guard recovered { png with width := some 1 } (picture (plain 2 2 (gray 0))) = ["the result isn't larger than the box"]
#guard recovered (webp 90) (picture (pixel 0)) = ["the format is the one that was asked for"]

/-- An animation that comes from such a file -/
def found (source : Kind) (times : List Rat) (plays : Option Nat := none) (profile : Option File := none) : List String :=
  recovered png { movie (times.map fun t => frame (pixel 0) false t) with plays, profile } source
#guard found .gif [10, 65540] = [] && found .gif [10, 10] (some (2 ^ 31 - 1)) = []
#guard found .jpeg [10, 10] = ["only animations become animations"] && found .jpeg [10] = []
-- PNG has no 65536 ms, and WebP and AVIF no parts of a millisecond. So nothing gets them.
#guard [[10, 65536], [10, 1 / 3]].all fun times => found .gif times = ["each frame has a time for such a file"]
#guard found .gif [10, 10] (some (2 ^ 31)) = ["it plays as often as such a file can say"]
-- A GIF file has no profile that could be there.
#guard found .gif [10] (profile := some .empty) = ["a color profile comes from a file that can have one"]
#guard found .webp [10] (profile := some .empty) = []
/-- A lossy picture, and the names of the claims about its quality -/
def lossless : List String :=
  let video : Video := { w := 1, h := 1, y := plain 1 1 128, u := plain 1 1 128, v := plain 1 1 128, alpha := none
                         macroblocks := plain 1 1 default, simple := false, sharpness := 0 }
  recovered (webp 100) (still (.video video) .webp)
#guard lossless.contains "only lower qualities have losses"
#guard recovered png (movie [frame (pixel 0), { frame (pixel 0) with after := .clear }]) = ["a frame stays where it is"]

/- ---- Photos ---- -/

/-- One square of a photo in which pattern k has this step and level -/
def component (k step : Nat) (level : Int) (across : Nat := 1) : Component :=
  { across, down := 1, steps := (Array.replicate 64 1).set! k step
    squares := plain 1 1 ((Array.replicate 64 0).set! k level) }

def grayPhoto (c : Component) (w h : Nat := 8) (bits : Nat := 8) : Photo := { w, h, bits, space := .gray, components := [c] }

/-- A photo that becomes this gray picture without a reduction, with n × n samples -/
def developed (p : Photo) (n : Nat) (values : Grid Nat) : List String :=
  let q : Picture := .make p.w p.h fun x y => gray (nearest (values.at (x * n / 8) (y * n / 8) * p.unit))
  faults png (still (.photo p) .jpeg) (picture q) { frames [q] [q] with n, parts := [{ n, samples := values }] }

#guard developed (grayPhoto (component 0 1 8)) 8 (plain 8 8 129) = []
#guard developed (grayPhoto (component 0 1 8)) 8 (plain 8 8 130) = ["each sample is right"]

-- What is lighter than white is white, however strong it is.
#guard developed (grayPhoto (component 0 255 129)) 8 (plain 8 8 255) = []
#guard developed (grayPhoto (component 0 255 129)) 8 (plain 8 8 0) = ["each sample is right"]
#guard developed (grayPhoto (component 0 255 257) 8 8 12) 8 (plain 8 8 4095) = []
#guard developed (grayPhoto (component 0 255 257) 8 8 12) 8 (plain 8 8 0) = ["each sample is right"]
def shining : Photo := grayPhoto (let c := component 0 12 85; { c with squares := c.squares.map (·.set! 1 1) })
#guard developed shining 8 (plain 8 8 255) = []
#guard developed shining 8 (.make 8 8 fun x _ => 254 + x % 2) = ["each sample is right"]

-- A square without any wave has none in the result, either, and no color comes from nowhere.
def smooth : Photo := grayPhoto (component 0 1 0)
def stripes : Grid Nat := .make 8 8 fun x _ => 127 + 2 * (x % 2)
#guard developed smooth 8 (plain 8 8 128) = [] && developed smooth 8 stripes = ["each sample is right"]
def green : Picture := .make 8 8 fun x _ => if x % 2 = 0 then ⟨127, 129, 127, 255⟩ else gray 128
#guard faults png (still (.photo smooth) .jpeg) (picture green) { frames [green] [green] with parts := [{ samples := plain 8 8 128 }] } =
  ["the frames have the pixels of the file"]

-- A level has 11 bits with its sign, or 15 if samples have 12.
#guard [(1023, 8), (-1024, 8), (16383, 12), (-16384, 12)].all fun (level, bits) => (grayPhoto (component 0 1 level) 8 8 bits).sound
#guard [(1024, 8), (-1025, 8), (16384, 12), (-16385, 12)].all fun (level, bits) => !(grayPhoto (component 0 1 level) 8 8 bits).sound

/-- A photo with 12 bits whose components are the same everywhere, and this color for all its pixels -/
def deepPhoto (space : Space) (samples : List Nat) (color : Color) : List String :=
  let q := plain 8 8 color
  let photo : Photo := { w := 8, h := 8, bits := 12, space, components := samples.map fun (n : Nat) => component 0 1 (8 * ((n : Int) - 2048)) }
  faults png (still (.photo photo) .jpeg) (picture q) { frames [q] [q] with parts := samples.map fun n => { samples := plain 8 8 n } }
-- 2048 of 4096 levels is the middle, which means no color, and not a bit of one.
#guard deepPhoto .ycc [2056, 2048, 2048] (gray 128) = []
#guard deepPhoto .ycc [2056, 2048, 2048] ⟨127, 128, 127, 255⟩ = ["the frames have the pixels of the file"]
-- Inks become whole levels before anything else: half of a color with half of the black is 63.2, or 63.8.
#guard deepPhoto (.cmyk false) [2048, 2048, 2048, 2048] (gray 63) = []
#guard deepPhoto (.cmyk false) [2048, 2048, 2048, 2048] (gray 64) = ["the frames have the pixels of the file"]

/-- A color between two samples: the difference for blue is 128.5 in the last pixel but one, which
    makes blue 128.9. A decoder that rounds it has 128 or 129 there, which makes blue 128, or 129.8. -/
def step (blue : UInt8) : List String :=
  let part (across : Nat) (levels : List Int) : Component :=
    { across, down := 1, steps := .replicate 64 1
      squares := .make levels.length 1 fun x _ => (Array.replicate 64 0).set! 0 levels[x]! }
  let photo : Photo := { w := 17, h := 1, space := .ycc, components := [part 2 [0, 0, 0], part 1 [0, 16], part 1 [0, 0]] }
  let q : Picture := .make 17 1 fun x _ => ⟨128, 128, if x < 15 then 128 else if x = 15 then blue else 130, 255⟩
  faults png (still (.photo photo) .jpeg) (picture q) { frames [q] [q] with parts :=
    [{ samples := plain 17 1 128 }, { samples := .make 9 1 fun x _ => if x < 8 then 128 else 130 }, { samples := plain 9 1 128 }] }
#guard [128, 129, 130].all fun blue => step blue = []
#guard [127, 131].all fun blue => step blue = ["the frames have the pixels of the file"]

-- Only Cr is halfway between samples. Rounding it either way cannot change blue.
#guard
  let ok (a b : Color) := (column [a, b]).develops (plain 1 2 [100, 128.75, 128.5]) none videoShade
  let exact : Color := ⟨99, 97, 99, 255⟩
  let up : Color := ⟨99, 97, 100, 255⟩
  let down : Color := ⟨98, 97, 100, 255⟩
  ok exact exact && ok up down && !ok exact up

-- One pixel of a square doesn't look like the mean of all of them.
#guard developed (grayPhoto (component 1 1 640) 1 1) 8 (plain 1 1 239) = []
#guard "there is at least one sample for each pixel" ∈ developed (grayPhoto (component 1 1 640) 1 1) 1 (plain 1 1 128)

-- A photo has no alpha.
#guard faults png (still (.photo (grayPhoto (component 0 1 0))) .jpeg) (picture (plain 8 8 (gray 128 252)))
  { frames [plain 8 8 (gray 128 252)] [plain 8 8 (gray 128 252)] with parts := [{ samples := plain 8 8 128 }] } =
  ["the frames have the pixels of the file"]

/-- 2 × 2 pixels of a photo with one level of 1, which a lossy result may leave out if it's
    small, and if it comes from a scan of its own -/
def withoutBit (step : Nat) (refined : Bool) : List String :=
  let c := { component 1 step 1 with refined := (Array.replicate 64 false).set! 1 refined }
  let q := plain 2 2 (gray 128)
  let y := plain 16 16 (126 : UInt8)
  let video : Video := {
    w := 2, h := 2, y := plain 2 2 126, u := plain 1 1 128, v := plain 1 1 128, alpha := none, simple := false, sharpness := 0
    macroblocks := plain 1 1 {
      steps := stepsOf 80, smoothing := filterOf 80, second := some (.replicate 16 0)
      predictions := .replicate 16 (.replicate 16 126) ++ .replicate 8 (.replicate 16 128), levels := .replicate 24 (.replicate 16 0) } }
  faults { webp 80 with width := some 2 } (still (.photo (grayPhoto c)) .jpeg) (still (.video video))
    { frames [q] [q] with n := 2, parts := [{ n := 2, coarse := true, samples := plain 2 2 128 }], targets := [[y, plain 8 8 128, plain 8 8 128]] }
#guard withoutBit 11 true = []
#guard withoutBit 12 true ≠ []
#guard withoutBit 11 false ≠ []

/- ---- The planes of a photo ---- -/

/-- Which JPEG files a result can be, with 16384, 16385, 10000 and 10001 pixels: baseline with one scan (1), with two (2), or
    progressive (4). A small file has one scan, up to quality 80 also a bit larger ones. -/
def scansOf (format : Format) (quality : Nat) : List Nat :=
  [(128, 128), (113, 145), (100, 100), (73, 137)].map fun (w, h) =>
    let fits (p : Photo) := format.fits quality (still (.photo p) .jpeg)
    let photo : Photo := { w, h, space := .ycc, components := [] }
    (if fits { photo with baseline := true } then 1 else 0) + (if fits { photo with baseline := true, scans := 2 } then 2 else 0) +
      if fits { photo with progressive := true, scans := 6 } then 4 else 0

#guard scansOf .jpeg 80 = [1, 4, 1, 1] && scansOf .jpeg 81 = [4, 4, 1, 4] && scansOf .jpeg 100 = [4, 4, 1, 4]
#guard scansOf .baseline 80 = [1, 1, 1, 1] && scansOf .baseline 81 = [1, 1, 1, 1] && scansOf .png 80 = [0, 0, 0, 0]

/-- 4 × 2 pixels whose planes are reduced on their own, by half, and turned. The weights for
    columns have these sums. -/
def planesOf (orientation : Nat) (y u : List Nat) (format : Format := .webp) (source : Kind := .jpeg) (quality := 80)
    (sums : List Nat := [2 ^ 14, 2 ^ 14, 2 ^ 14]) : List String :=
  -- Brightness goes from 0 to 210 in steps of 30, and one color from 28 to 228.
  let brightness : Grid UInt8 := .make 4 2 fun x y => .ofNat (30 * (4 * y + x))
  let color : Grid UInt8 := .make 4 2 fun x _ => .ofNat (28 + 200 * x / 3)
  let c (samples : Grid UInt8) : Component :=
    -- One square with a level for each pattern makes any samples, at least almost.
    { across := 1, down := 1, steps := .replicate 64 1
      squares := plain 1 1 (.ofFn fun k : Fin 64 =>
        (dot cosines[k.val]! (.ofFn fun i : Fin 64 => (samples.nearest (i % 8) (i / 8)).toNat - 128) + 1 / 2).floor) }
  let photo : Photo := { w := 4, h := 2, space := .ycc, components := [c brightness, c color, c (plain 4 2 128)] }
  -- The colors of a WebP file already have half the size.
  let video : Video := { w := 4, h := 2, y := brightness, u := .make 2 1 fun x _ => color.at (3 * x) 0, v := plain 2 1 128
                         alpha := none, macroblocks := plain 1 1 default, simple := false, sharpness := 0 }
  let (w, h) := if orientation < 5 then (2, 1) else (1, 2)
  let job : Job := { webp quality with width := some w, format }
  let half := if job.halvesColors then 2 else 1
  let small : List (Grid UInt8) := [.make w h fun i j => .ofNat y[j * w + i]!,
    .make (2 / half) 1 fun i _ => .ofNat u[i]!, plain (2 / half) 1 128]
  let movie := { still (if source = .webp then .video video else .photo photo) source with orientation }
  let parts : List Part := if source = .webp then [] else [brightness, color, plain 4 2 128].map fun plane => { samples := plane.map (·.toNat) }
  let axis (per : Nat) (mirrored : Bool) (samples pixels : Nat) := planeAxis per mirrored samples samples pixels
  let reductions := ((movie.planes parts).zip ([1, half, half].zip sums)).map fun (plane, per, sum) =>
    { kernel := .lanczos
      across := rounded .lanczos (axis per ([2, 3, 7, 8].contains orientation) plane.samples.w 2) sum
      down := rounded .lanczos (axis per ([3, 4, 6, 7].contains orientation) plane.samples.h 1) (2 ^ 14) : Reduction }
  let b : Between := { parts, reductions, reduced := [.planes small[0]! small[1]! small[2]!] }
  let claims := (if source = .webp then [] else photo.claims job.lossy b) ++ reductionClaims job movie w h b
  names claims

-- The first two columns are darker, and the second row is brighter by 120.
#guard planesOf 1 [81, 131] [128] = []
#guard planesOf 2 [131, 81] [128] = []
#guard planesOf 1 [131, 81] [128] = ["the result has weighted means of the pixels"]
#guard planesOf 6 [81, 131] [128] = []
#guard planesOf 8 [131, 81] [128] = []
-- The range of brightness only changes if the formats differ.
#guard planesOf 1 [76, 134] [128] .jpeg .jpeg = []
#guard planesOf 1 [76, 134] [128] .webp .webp = []
#guard planesOf 1 [70, 137] [128] .jpeg .webp = []
#guard planesOf 1 [76, 134] [128] .jpeg .webp = ["the result has weighted means of the pixels"]
-- With the smaller range of WebP, sums can be smaller, too. 219 of 255 parts are 14071.
#guard planesOf 1 [81, 131] [128] (sums := [14071, 14392, 14392]) = []
#guard planesOf 1 [81, 131] [128] (sums := [14070, 14392, 14392]) = ["the weights are those of the kernel"]
#guard planesOf 1 [76, 134] [128] .jpeg .jpeg (sums := [14071, 14392, 14392]) = ["the weights are those of the kernel"]
-- JPEG files of high quality have colors at full size. This WebP file has two values for them.
#guard planesOf 1 [70, 137] [14, 242] .jpeg .webp 95 = []
-- AVIF files have other numbers for brightness and colors.
#guard planesOf 1 [76, 134] [128] .avif .jpeg = ["only lossy WebP and JPEG files take the planes of a photo"]

/- ---- Lossy WebP ---- -/

/-- A macroblock whose samples are what these numbers say, without any pattern -/
def flat (quality : Nat) (y u v : Nat) : Macroblock :=
  let square (n : Nat) : Array Nat := .replicate 16 n
  { steps := stepsOf quality, smoothing := filterOf quality, second := some (.replicate 16 0)
    predictions := .replicate 16 (square y) ++ .replicate 4 (square u) ++ .replicate 4 (square v)
    levels := .replicate 24 (.replicate 16 0) }

/-- A picture that becomes these macroblocks, which show `shown` -/
def coded (quality : Nat) (p : Picture) (blocks : List Macroblock) (targets : List (Grid UInt8)) (shown : List (Grid UInt8) := targets) :
    List String :=
  let part (plane : Grid UInt8) (w h : Nat) : Grid UInt8 := .make w h plane.at
  let video : Video := {
    w := p.w, h := p.h, y := part shown[0]! p.w p.h
    u := part shown[1]! ((p.w + 1) / 2) ((p.h + 1) / 2), v := part shown[2]! ((p.w + 1) / 2) ((p.h + 1) / 2)
    alpha := if p.values.all (·.a = 255) then none else some (p.map (·.a))
    macroblocks := .make blocks.length 1 fun x _ => blocks[x]!, simple := false, sharpness := 0 }
  faults (webp quality) (picture p) (still (.video video)) { frames [p] [p] with targets := [targets] }

def planes (y u v : UInt8) (blocks : Nat := 1) : List (Grid UInt8) :=
  [plain (16 * blocks) 16 y, plain (8 * blocks) 8 u, plain (8 * blocks) 8 v]

-- The brightness of this color is 127.45, so the levels have to stand for 127. That is one
-- less than the prediction, or a strength of 64 in the second transform, whose step is 32.
def olive : Picture := plain 1 1 ⟨130, 130, 128, 255⟩
def darker (level : Int) (u : Nat := 127) : Macroblock :=
  { flat 80 128 u 128 with second := some ((Array.replicate 16 0).set! 0 level) }
#guard coded 80 olive [darker (-2)] (planes 127 127 128) = []
#guard coded 80 olive [darker (-1)] (planes 127 127 128) = ["each level is right"]
#guard coded 80 olive [darker (-3)] (planes 127 127 128) = ["each level is right"]
#guard coded 80 olive [darker 0] (planes 127 127 128) (planes 128 127 128) = ["each level is right"]
#guard coded 80 olive [darker 0] (planes 128 127 128) = ["its planes stand for the pixels"]
#guard coded 80 olive [{ darker (-2) with steps := stepsOf 81 }] (planes 127 127 128) = ["the steps are those of the quality"]
-- The colors differ by 1 from their prediction, a strength of 8. Their means have a step of 10, so they need a level.
#guard coded 80 olive [darker (-2) 128] (planes 127 127 128) (planes 127 128 128) = ["each level is right"]

/- A square of 4 × 4 samples with a single wave: the one with this place among the patterns is as strong as these
   parts of a step of 40, and its level is `level`. A wave of a color or an average has no length. -/
def waved (k : Nat) (parts : Rat) (level : Int) (brightness : Bool := true) : Bool :=
  let pattern := Vp8.dctPatterns[k]!
  let term (j : Nat) : Term :=
    { pattern := Vp8.dctPatterns[j]!, step := 40, level := if j = k then level else 0, waves := if brightness then j % 4 + j / 4 else 0 }
  Piece.right { plane := 0, x := 0, y := 0, side := 4, prediction := .replicate 16 100, terms := (List.range 16).map term } webpPrecision
    fun x y => 100 + parts * 40 * pattern[4 * y + x]!

-- The shortest wave may be left out up to 0.95 of a step, and 0.67 for the precision of the encoder. The longest ones and all of
-- the colors and averages only up to 0.55. (0.67 is 0.017 of this step.)
#guard waved 15 0.94 0 && waved 15 (-0.94) 0 && waved 15 0.96 0 && !waved 15 0.97 0 && !waved 15 (-0.97) 0
#guard waved 1 0.55 0 && waved 4 0.55 0 && !waved 1 0.57 0 && !waved 4 0.57 0 && !waved 0 0.57 0
#guard waved 15 0.55 0 false && !waved 15 0.57 0 false
-- The limit for other levels is the same for all waves.
#guard waved 15 0.94 1 && waved 15 1.54 1 && !waved 15 1.6 1 && waved 15 (-1.54) (-1) && !waved 15 (-1.6) (-1)
-- A level is never further from zero than the nearest one.
#guard waved 15 0.5 1 && waved 15 1.5 2 && !waved 15 0.46 1 && !waved 15 (-0.46) (-1) && !waved 1 1.46 2 && !waved 15 0.94 (-1)

#guard coded 100 olive [flat 100 127 127 128] (planes 127 127 128) = ["only lower qualities have losses"]

-- 2 × 2 pixels share their color. One that nobody notices hardly counts for it, here one part of 33.
def noticed (blue : UInt8) : Bool :=
  let p : Picture := .make 2 2 fun x y => if y = 1 then default else if x = 0 then ⟨255, 0, 0, 255⟩ else ⟨0, 0, 255, 1⟩
  stands (plain 1 1 blue) (plain 1 1 ((groups (seen p) 2).at 0 0)) (·.ycc.video.cb)
#guard noticed 95 && !noticed 90 && !noticed 165

-- Behind a picture with a red and a blue column, their common color goes on, and not blue.
#guard let colors := coloring (.make 2 2 fun x _ => if x = 0 then ⟨255, 0, 0, 255⟩ else ⟨0, 0, 255, 255⟩)
  colors.w = 8 && (colors.at 0 0).length = 4 && colors.values.all (· = colors.at 0 0)

/-- A macroblock that only shows a quarter. The colors of the others get into the pixels at its edge. -/
def corner (hidden : UInt8) : List String :=
  let p : Picture := .make 16 16 fun x y => if x < 8 && y < 8 then gray 130 else default
  let u : Grid UInt8 := .make 8 8 fun x y => if x < 4 && y < 4 then 128 else hidden
  let block := flat 99 128 128 128
  let predictions := block.predictions.mapIdx fun i square => if 16 < i && i < 20 then .replicate 16 hidden.toNat else square
  coded 99 p [{ block with predictions }] [plain 16 16 128, u, plain 8 8 128]
#guard corner 128 = [] && corner 240 = ["its planes stand for the pixels"]

/-- 2 × 2 pixels share a color. The first two groups here are red and blue, and nobody sees the others. The two samples to
    the `right` touch only blue. `first` and `second` are below, and touch both. All others touch nothing. -/
def mixed (right first second : UInt8 × UInt8) (far : UInt8 × UInt8 := (0,255)) : Bool :=
  let p : Picture := .make 16 16 fun x y =>
    if y < 2 && x < 4 then (if x < 2 then ⟨255, 0, 0, 255⟩ else ⟨0, 0, 255, 255⟩) else default
  let uv : Grid (UInt8 × UInt8) := .make 8 8 fun x y =>
    if y = 0 && x < 2 then (if x = 0 then (90,240) else (240,110))
    else if y < 2 && x = 2 then right else if y = 1 && x < 2 then (if x = 0 then first else second) else far
  let (cb, cr) := (uv.map Prod.fst, uv.map Prod.snd)
  let colors := coloring p
  stands cb colors (·.ycc.video.cb) && stands cr colors (·.ycc.video.cr) && blends cb cr colors p
-- Two of three pixels are red for the first one, and two are blue for the second one.
#guard mixed (240,110) (140,197) (190,153) && mixed (240,110) (140,197) (190,153) (128,128)
#guard !mixed (165,175) (140,197) (190,153) && !mixed (239,110) (140,197) (190,153)
#guard !mixed (240,110) (139,197) (190,153) && !mixed (240,110) (140,197) (190,154) && !mixed (240,110) (190,153) (140,197)

/-- A macroblock with a mode for each small square. Their predictions say what the samples are:
    brightness by the number of the square, and the first color in its first square. -/
def small (y : Nat → Nat) (u : Nat := 128) : Macroblock :=
  let block := flat 99 0 128 128
  { block with
    second := none
    predictions := block.predictions.mapIdx fun i square => if i < 16 then .replicate 16 (y i) else if i = 16 then .replicate 16 u else square }

/-- The same with another level for a pattern of one square -/
def leveled (m : Macroblock) (square pattern : Nat) (level : Int) : Macroblock :=
  { m with levels := m.levels.modify square (·.set! pattern level) }

/-- A still picture in one macroblock without any levels: the decoder expects these samples. -/
def expected (p : Picture) (y : Grid UInt8) (uv : Grid (UInt8 × UInt8)) : List String :=
  let planes := [y, uv.map Prod.fst, uv.map Prod.snd]
  let square (plane : Grid UInt8) (across i : Nat) : Array Nat :=
    (List.range 16).toArray.map fun k => (plane.at (4 * (i % across) + k % 4) (4 * (i / across) + k / 4)).toNat
  let predictions := (List.range 24).toArray.map fun i =>
    if i < 16 then square y 4 i else square planes[(i - 12) / 4]! 2 (i % 4)
  coded 99 p [{ flat 99 128 128 128 with second := none, predictions }] planes

/-- The lower right quarter is blue. The first six rows and columns are yellow, and everything between them is transparent.
    Three hidden samples touch the corner of the blue quarter, and get 7 of 16 parts of its color. The one in the
    corner is `corner`, and those beside it are `edge`. -/
def blueCorner (yellow : UInt8) (corner edge : UInt8 × UInt8) : List String :=
  let p : Picture := .make 16 16 fun x y =>
    if x < 6 || y < 6 then ⟨255, 255, 0, yellow⟩ else if x ≥ 8 && y ≥ 8 then ⟨0, 0, 255, 255⟩ else default
  expected p (.make 16 16 fun x y => if x ≥ 8 && y ≥ 8 then 41 else 210) <| .make 8 8 fun x y =>
    if x ≥ 4 && y ≥ 4 then (240,110) else if x = 3 && y = 3 then corner else if (x = 3 && y > 3) || (y = 3 && x > 3) then edge else (16,146)
-- All of the hidden samples can't have the color of the yellow side, whether somebody notices it or not.
#guard blueCorner 1 (16,146) (16,146) = ["its planes stand for the pixels"]
#guard blueCorner 255 (16,146) (16,146) = ["its planes stand for the pixels"]
#guard blueCorner 1 (234,111) (239,110) = []

/-- A square of 4 × 4 pixels, whose lower half is transparent. Samples behind the picture are free. -/
def small4 (inside : UInt8) : List String :=
  let p : Picture := .make 4 4 fun _ y => if y < 2 then ⟨41, 0, 251, 255⟩ else default
  expected p (.make 16 16 fun _ y => if y < 2 then 51 else 128) (.make 8 8 fun x y =>
    if y = 0 then (232,128) else if x < 2 && y = 1 then (inside,128) else (128,128))
#guard small4 232 = [] && small4 128 = ["its planes stand for the pixels"]

/-- Two macroblocks. The left one is transparent, or not. Its neighbour uses its colors for
    pixels at the edge, so they matter in any case. -/
def besides (hidden : Bool) (left : Macroblock) (u : UInt8) : List String :=
  let p : Picture := .make 32 16 fun x _ => gray 130 (if hidden && x < 16 then 0 else 255)
  let shown (value : UInt8) : Grid UInt8 := .make 16 8 fun x _ => if x < 8 then value else 128
  coded 99 p [left, flat 99 128 128 128] (planes 128 128 128 2) [plain 32 16 128, shown u, shown 128]

def tinted : Macroblock :=
  { flat 99 128 128 128 with levels := (List.range 24).toArray.map fun i => (Array.replicate 16 (0 : Int)).set! 0 (if 16 ≤ i && i < 20 then 252 else 0) }
#guard besides true (flat 99 128 128 128) 128 = []
#guard besides true tinted 254 = ["each level is right"]
#guard besides false tinted 254 = ["each level is right"]
#guard besides true { flat 99 128 128 128 with smoothing := 9 } 128 = ["the edges are smoothed as usual for these steps"]

/-- Every level of this square was once allowed, but in sum they are too far away. -/
def far : List String :=
  let y := #[17, 17, 234, 16, 17, 232, 16, 233, 19, 234, 235, 16, 233, 17, 233, 18]
  let shown := #[15, 18, 237, 16, 16, 233, 18, 234, 19, 236, 233, 20, 233, 17, 232, 16]
  let square : Array Int := #[-32, -15, -82, 35, -35, -58, -7, -45, -28, 27, 26, 136, -13, 8, -85, 57]
  let p : Picture := .make 4 4 fun x j => gray (.ofNat ((y[4 * j + x]! - 16) * 255 / 219))
  let whole (values : Array Nat) : Grid UInt8 := .make 16 16 fun i j => .ofNat values[4 * min j 3 + min i 3]!
  let block := flat 99 128 128 128
  coded 99 p [{ block with second := none, levels := block.levels.set! 0 square }]
    [whole y, plain 8 8 128, plain 8 8 128] [whole shown, plain 8 8 128, plain 8 8 128]
#guard far.contains "each level is right"

/- ---- Lossy animations ---- -/

/-- Two macroblocks side by side with these amounts of gray -/
def halves (left right : UInt8) : Picture := .make 32 16 fun x _ => gray (if x < 16 then left else right)

/-- A lossy frame for that. Each macroblock only has a mean: gray 130 is brightness 128, and
    gray 140 is 136. -/
def lossyFrame (left right : UInt8) (alpha : UInt8 := 255) (block : Macroblock := flat 99 left.toNat 128 128) : Step :=
  let y : Grid UInt8 := .make 32 16 fun x _ => if x < 16 then left else right
  { frame (halves 0 0) with
    front := alpha ≠ 255
    image := .video {
      w := 32, h := 16, y, u := plain 16 8 128, v := plain 16 8 128
      alpha := if alpha = 255 then none else some (.make 32 16 fun x _ => if x < 16 then alpha else 255)
      macroblocks := .make 2 1 fun x _ => if x = 0 then block else flat 99 right.toNat 128 128
      simple := false, sharpness := 0 } }

/-- The planes that such frames stand for -/
def brightness (left right : UInt8) : List (Grid UInt8) :=
  [.make 32 16 fun x _ => if x < 16 then left else right, plain 16 8 128, plain 16 8 128]

/-- Its second frame should only change the right half. -/
def moved (second : Step) (left : UInt8 := 130) : List String :=
  let all := [halves 130 130, halves left 140]
  faults (webp 99) (movie (all.map frame)) (movie [lossyFrame 128 128, second])
    { frames all all with targets := [brightness 128 128, brightness (if left = 130 then 128 else 136) 136] }

-- A frame can keep what stays the same with transparent pixels, or have it once more.
#guard moved (lossyFrame 128 136 0) = [] && moved (lossyFrame 128 136) = []
-- It can't keep what changes, and nothing may shine through.
#guard moved (lossyFrame 128 136 0) (left := 140) = ["what stays on the screen doesn't change in the source"]
#guard moved (lossyFrame 128 136 1) = ["a frame hides what it changes", "a lossy result keeps alpha"]
-- Nobody sees the brightness of a macroblock that only keeps pixels, so it has no patterns. Its colors reach others.
#guard moved (lossyFrame 128 136 0 tinted) = ["each level is right"]
#guard moved (lossyFrame 128 136 0 { flat 99 128 128 128 with second := some ((Array.replicate 16 0).set! 0 16) }) = ["each level is right"]

/-- A frame that shows this macroblock without the first columns, so many of them are transparent.
    Before it, everything has brightness 128. Then its columns from 8 on have 136. Its levels stand for
    brightness `left` in the others. -/
def beside (columns : Nat) (block : Macroblock) (left : UInt8 := 128) : List String :=
  let screen (right : UInt8) : Picture := .make 16 16 fun x _ => gray (if x < 8 then 130 else right)
  let light (right : UInt8) : Grid UInt8 := .make 16 16 fun x _ => if x < 8 then 128 else right
  let all := [screen 130, screen 140]
  let step (right alpha : UInt8) (m : Macroblock) : Step :=
    { frame (screen 130) with
      front := alpha ≠ 255
      image := .video {
        w := 16, h := 16, y := light right, u := plain 8 8 128, v := plain 8 8 128
        alpha := if alpha = 255 then none else some (.make 16 16 fun x _ => if x < columns then alpha else 255)
        macroblocks := .make 1 1 fun _ _ => m, simple := false, sharpness := 0 } }
  let colors := [plain 8 8 128, plain 8 8 128]
  faults (webp 99) (movie (all.map frame)) (movie [step 128 255 (flat 99 128 128 128), step 136 0 block])
    { frames := all, reduced := [128, 136].map fun right => .planes (light right) (plain 8 8 128) (plain 8 8 128)
      targets := [light 128 :: colors, (.make 16 16 fun x _ => if x < 8 then left else 136) :: colors] }

-- All squares are right, and all of them are seen. The first two of each row are what was there before.
#guard beside 0 (small fun i => if i % 4 < 2 then 128 else 136) = []
-- If nobody sees them, they can be anything, but without levels.
#guard beside 8 (small fun _ => 136) = [] && beside 4 (small fun i => if i % 4 = 0 then 136 else if i % 4 = 1 then 128 else 136) = []
#guard beside 0 (small fun _ => 136) = ["each level is right"] && beside 4 (small fun _ => 136) = ["each level is right"]
#guard beside 8 (leveled (small fun _ => 136) 0 0 (-16)) = ["each level is right"]
#guard beside 8 (leveled (small fun _ => 136) 4 5 1) = ["each level is right"]
-- With one seen column, a square is seen. It could have the level that is missing here.
#guard beside 3 (small fun _ => 136) = ["each level is right"] && beside 7 (small fun _ => 136) = ["each level is right"]
#guard beside 3 ((List.range 4).foldl (init := small fun i => if i % 4 = 1 then 128 else 136) fun m row => leveled m (4 * row) 0 (-16)) = []
-- The squares next to them need their levels as before.
#guard beside 8 (small fun _ => 128) = ["each level is right"]
#guard beside 8 (small fun i => if i = 15 then 128 else 136) = ["each level is right"]
#guard beside 8 (leveled (small fun i => if i = 15 then 128 else 136) 15 0 16) = []
-- A square of a color stands for 8 × 8 pixels, and those around these get a part of it. If somebody sees
-- any of them, it needs its levels. With one more column, only the change that this hides is wrong.
#guard beside 8 (small (u := 140) fun _ => 136) = ["each level is right"]
#guard beside 8 (leveled (small (u := 140) fun _ => 136) 16 0 (-24)) = []
#guard beside 9 (small (u := 140) fun _ => 136) = ["what stays on the screen doesn't change in the source"]
#guard beside 4 (small (u := 140) fun i => if i % 4 = 1 then 128 else 136) = ["each level is right"]
#guard beside 4 (leveled (small (u := 140) fun i => if i % 4 = 1 then 128 else 136) 16 0 (-24)) = []
-- With the second transform, all 16 means of brightness count, also those that nobody sees.
#guard beside 8 (flat 99 136 128 128) = ["each level is right"]
#guard beside 8 { small fun i => if i % 4 < 2 then 128 else 136 with second := some (.replicate 16 0) } = []
#guard beside 8 (leveled { small fun i => if i % 4 < 2 then 128 else 136 with second := some (.replicate 16 0) } 0 1 1) = ["each level is right"]
-- Nobody sees the brightness that a frame keeps, so these means can also stand for something else.
#guard beside 8 (flat 99 136 128 128) (left := 136) = [] && beside 0 (flat 99 136 128 128) (left := 136) = ["its planes are the reduced ones"]
-- If nobody sees any of it, it can be anything without levels. But what changes can't be hidden.
#guard beside 16 (small fun _ => 128) = ["what stays on the screen doesn't change in the source"]
#guard beside 9 (small fun _ => 136) = ["what stays on the screen doesn't change in the source"]

/-- The right half of a gray screen becomes blue, and a frame keeps the left one. A decoder expects gray everywhere,
    and these squares of colors have the levels for blue. What a frame keeps still has its own color there, so blue
    begins in the same way as if the frame had all pixels. -/
def blueHalf (squares : List Nat) : List String :=
  let half (side : Nat) (left right : UInt8) : Grid UInt8 := .make side side fun x _ => if 2 * x < side then left else right
  let screen (right : Color) : Picture := .make 16 16 fun x _ => if x < 8 then gray 130 else right
  let all := [screen (gray 130), screen ⟨0, 0, 255, 255⟩]
  let light (y u v : UInt8) := [half 16 128 y, half 8 128 u, half 8 128 v]
  let step (m : Macroblock) (p : List (Grid UInt8)) (keeps : Bool) : Step :=
    { frame (screen (gray 130)) with
      front := keeps
      image := .video {
        w := 16, h := 16, y := p[0]!, u := p[1]!, v := p[2]!
        alpha := if keeps then some (half 16 0 255) else none
        macroblocks := .make 1 1 fun _ _ => m, simple := false, sharpness := 0 } }
  let second := squares.foldl (init := small fun i => if i % 4 < 2 then 128 else 41) fun m i => leveled m i 0 (if i < 20 then 224 else -36)
  faults (webp 99) (movie (all.map frame)) (movie [step (flat 99 128 128 128) (light 128 128 128) false, step second (light 41 240 110) true])
    { frames all all with targets := [light 128 128 128, light 41 240 110] }
#guard blueHalf [17, 19, 21, 23] = []
#guard blueHalf (List.range' 16 8) = ["each level is right"] && blueHalf [] = ["each level is right"]

/-- One of two macroblocks becomes blue, and a frame keeps the other one, to the right or below. A decoder expects
    blue there, too, but only these squares of colors have the levels for gray. The picture can be narrower. -/
def besideBlue (below : Bool) (squares : List Nat) (wide : Nat := 16) : List String :=
  let blue : Color := ⟨0, 0, 255, 255⟩
  let (w, h) := if below then (1, 2) else (2, 1)
  let two {α : Type} (side : Nat) (first second : α) : Grid α :=
    .make (side * w) (side * h) fun x y => if (if below then y else x) < side then first else second
  let shown {α : Type} [Inhabited α] (side : Nat) (g : Grid α) : Grid α := .make (if below then wide * side / 16 else side * w) (side * h) g.at
  let screen (first : Color) : Picture := shown 16 (two 16 first (gray 130))
  let light (y u v : UInt8) : List (Grid UInt8) := [two 16 y 128, two 8 u 128, two 8 v 128]
  let all := [screen (gray 130), screen blue]
  let step (first second : Macroblock) (p : List (Grid UInt8)) (keeps : Bool) : Step :=
    { frame (screen blue) with
      front := keeps
      image := .video {
        w := if below then wide else 16 * w, h := 16 * h, y := shown 16 p[0]!, u := shown 8 p[1]!, v := shown 8 p[2]!
        alpha := if keeps then some (shown 16 (two 16 255 0)) else none
        macroblocks := two 1 first second, simple := false, sharpness := 0 } }
  let still := flat 99 128 128 128
  let kept := squares.foldl (init := flat 99 41 240 110) fun m i => leveled m i 0 (if i < 20 then -224 else 36)
  faults (webp 99) (movie (all.map frame)) (movie [step still still (light 128 128 128) false, step (flat 99 41 240 110) kept (light 41 240 110) true])
    { frames all all with targets := [light 128 128 128, light 41 240 110] }
#guard besideBlue false [16, 18, 20, 22] = [] && besideBlue true [16, 17, 20, 21] = []
#guard besideBlue false [] = ["each level is right"] && besideBlue true [] = ["each level is right"]
#guard besideBlue false [16, 17, 20, 21] = ["each level is right"] && besideBlue true [16, 18, 20, 22] = ["each level is right"]
#guard besideBlue false (List.range' 16 8) = ["each level is right"]
-- Squares behind the last sample of a plane have no levels.
#guard besideBlue true [16, 20] (wide := 8) = [] && besideBlue true [16, 17, 20, 21] (wide := 8) = ["each level is right"]

/-- A still picture with a transparent macroblock to the left of a blue one. Its colors are `u` and `v` for those
    squares that are next to blue, and a middle gray for the others. -/
def clearBeside (u v : UInt8) (squares : List Nat) : List String :=
  let p : Picture := .make 32 16 fun x _ => if x < 16 then default else ⟨0, 0, 255, 255⟩
  let plane (gray blue near : UInt8) : Grid UInt8 := .make 16 8 fun x _ => if x < 4 then gray else if x < 8 then near else blue
  let clear := squares.foldl (init := flat 99 128 128 128) fun m i => leveled m i 0 (if i < 20 then 224 else -36)
  coded 99 p [clear, flat 99 41 240 110] [.make 32 16 fun x _ => if x < 16 then 128 else 41, plane 128 240 u, plane 128 110 v]
#guard clearBeside 240 110 [17, 19, 21, 23] = []
#guard clearBeside 240 110 [] = ["each level is right"]
#guard clearBeside 128 128 [] = ["its planes stand for the pixels"]

-- In a still picture, a square that nobody sees can have levels, if they are right.
#guard
  let p : Picture := .make 16 16 fun x y => if x < 4 && y < 4 then default else gray 130
  let y : Grid UInt8 := .make 16 16 fun x j => if x < 4 && j < 4 then (if x % 3 = 0 then 129 else 127) else 128
  coded 99 p [leveled (flat 99 128 128 128) 0 2 2] [y, plain 8 8 128, plain 8 8 128] = []

/-- The planes for which the levels of an example stand -/
def Step.targets (s : Step) : List (Grid UInt8) := match s.image with | .video v => [v.y, v.u, v.v] | _ => []

/-- What is wrong with a frame that stands for planes -/
def fromPlanes (planes : List (Grid UInt8)) (s : Step) : List String :=
  names (stepClaims other (webp 99) false [s] [.planes planes[0]! planes[1]! planes[2]!] [Step.targets s] (.pixels (halves 0 0)))
#guard fromPlanes (brightness 128 136) (lossyFrame 128 136) = []
#guard fromPlanes (brightness 128 137) (lossyFrame 128 136) = ["its planes are the reduced ones"]
-- A frame without losses has the colors of the planes, so it can only be used for few of them.
#guard fromPlanes (brightness 128 136) (frame (halves 130 140)) = []
#guard fromPlanes (brightness 128 136) (frame (halves 130 142)) = ["a lossless result has the colors of the planes"]

/-- An opaque animation that becomes brightness and colors at once. Its second frame should only change
    the right half. -/
def filmed (second : Step) (now : List (Grid UInt8) := brightness 128 136) (source : Picture := halves 130 140) (job : Job := webp 99) : List String :=
  let all := [halves 130 130, source]
  let reduced (planes : List (Grid UInt8)) : Reduced := .planes planes[0]! planes[1]! planes[2]!
  faults job (movie (all.map frame)) (movie [lossyFrame 128 128, second])
    { frames := all, reduced := [reduced (brightness 128 128), reduced now], targets := [brightness 128 128, Step.targets second] }
#guard filmed (lossyFrame 128 136 0) = [] && filmed (lossyFrame 128 136) = []
#guard filmed (lossyFrame 128 136 0) (brightness 129 137) = ["the result has weighted means of the pixels",
  "what stays on the screen doesn't change in the source", "its planes are the reduced ones"]

-- At quality 80, the step is 25. So a pixel can be off by 6, and 16 of them by 8 together.
#guard
  let screen (light : Nat → Nat → Nat) : Reduced := .planes (.make 24 5 fun x y => (light x y).toUInt8) (plain 12 3 128) (plain 12 3 128)
  let looks (light : Nat → Nat → Nat) : Bool := (screen fun _ _ => 100).looks (slackOf 80) (screen light)
  -- One pixel, two of the same block, and noise
  looks (fun x y => if x = 9 && y = 2 then 106 else 100) && !looks (fun x y => if x = 9 && y = 2 then 107 else 100) &&
  looks (fun x y => if x / 2 = 4 && y = 2 then 104 else 100) && !looks (fun x y => if x / 2 = 4 && y = 2 then 105 else 100) &&
  looks (fun x y => if (x + y) % 2 = 0 then 106 else 94) &&
  -- Stripes of two columns can cancel in 8 × 2 pixels, but 2 × 2 of them can only be off by 3.
  looks (fun x _ => if x / 2 % 2 = 0 then 103 else 97) && !looks (fun x _ => if x / 2 % 2 = 0 then 104 else 96) &&
  -- One level more everywhere, and a pale line in a column or a row
  !looks (fun _ _ => 101) && !looks (fun x _ => if x = 9 then 106 else 100) && !looks (fun _ y => if y = 2 then 102 else 100)
-- A color can be off by 3, and four of them in a row by 3 together. There are fewer at the end of a row.
#guard
  let looks (color : Nat → UInt8) : Bool := (Reduced.planes (plain 22 2 100) (plain 11 1 128) (plain 11 1 128)).looks (slackOf 80)
    (.planes (plain 22 2 100) (.make 11 1 fun x _ => color x) (plain 11 1 128))
  looks (fun x => if 4 ≤ x && x < 7 then 129 else 128) && !looks (fun x => if 4 ≤ x && x < 8 then 129 else 128) &&
  looks (fun x => if x % 4 = 1 then 131 else if x % 4 = 2 then 125 else 128) && !looks (fun x => if x % 4 = 1 then 132 else if x % 4 = 2 then 124 else 128) &&
  looks (fun x => if x = 9 then 129 else 128) && !looks (fun x => if 8 ≤ x then 129 else 128)
-- For pixels, each color has the limit of the brightness. One level of blue is a tenth of a level of brightness and 0.44 of its color, one
-- of green is half of a level of brightness.
#guard
  let looks (c : Nat → Nat → Color) : Bool := (Reduced.pixels (plain 8 3 (gray 100))).looks (slackOf 80) (.pixels (.make 8 3 c))
  let one (c : Color) : Bool := looks fun x y => if x = 5 && y = 1 then c else gray 100
  one ⟨100, 112, 100, 255⟩ && !one ⟨100, 113, 100, 255⟩ && one ⟨100, 100, 114, 255⟩ && !one ⟨100, 100, 115, 255⟩ &&
  looks (fun x _ => gray (if x % 2 = 0 then 107 else 93)) && !looks (fun _ _ => gray 101) &&
  looks (fun _ _ => ⟨100, 100, 101, 255⟩) && !looks (fun _ _ => ⟨100, 100, 102, 255⟩)
-- Alpha never changes, and nobody sees the color of a transparent pixel.
#guard
  let looks (now old : Color) : Bool := (Reduced.pixels (plain 8 2 now)).looks (slackOf 80) (.pixels (plain 8 2 old))
  looks (gray 9 255) (gray 9 255) && !looks (gray 9 255) (gray 9 254) && looks (gray 9 0) (gray 99 0) && !looks (gray 9 1) (gray 99 1)
-- Red and green of the same brightness change places. The mean stays the same, but somebody sees each pixel change, also next to a faint
-- one. A pixel that is alone between transparent ones counts like the others.
#guard
  let board (a b : Color) : Picture := .make 16 2 fun x y => if (x + y) % 2 = 0 then a else b
  let looks (now old : Picture) : Bool := (Reduced.pixels now).looks (slackOf 80) (.pixels old)
  let alone (c : Color) : Picture := .make 8 2 fun x y => if (x, y) = (4, 0) then c else gray 200 0
  let swapped := [1, 16, 128, 254, 255].map fun alpha => looks (board ⟨0, 130, 0, 255⟩ ⟨255, 0, 0, alpha⟩) (board ⟨255, 0, 0, 255⟩ ⟨0, 130, 0, alpha⟩)
  -- Blue and yellow that differ less, by 20 and by 10 levels
  let paler := [20, 10].map fun (by_ : UInt8) => looks (board ⟨100, 100, 100 + by_, 255⟩ ⟨100, 100, 100 - by_, 9⟩) (board (gray 100) (gray 100 9))
  swapped = [false, false, false, false, false] && paler = [false, true] &&
  !looks (alone ⟨100, 95, 124, 255⟩) (alone (gray 100)) && looks (alone ⟨100, 100, 110, 255⟩) (alone (gray 100))
-- A color has a limit for its mean, too. Without one, a gray area could keep this tint, whose brightness is the same.
#guard
  let looks (old : Color) : Bool := (Reduced.pixels (plain 9 3 (gray 100))).looks (slackOf 80) (.pixels (plain 9 3 old))
  !looks ⟨98, 100, 105, 255⟩ && looks ⟨100, 100, 101, 255⟩
-- Stripes of four columns can cancel in the mean of 8 × 2 pixels, so each 2 × 2 pixels have a limit. But they can also cancel in there.
#guard
  let looks (size shift : Nat) (red blue : UInt8) : Bool := (Reduced.pixels (plain 24 4 (gray 128))).looks (slackOf 80) (.pixels (.make 24 4 fun x _ =>
    if (x + shift) / size % 2 = 0 then ⟨128 + red, 128, 128 + blue, 255⟩ else ⟨128 - red, 128, 128 - blue, 255⟩))
  [0, 1, 2, 3].map (looks 4 · 16 19) = [false, false, false, false] && looks 4 0 8 9 && !looks 2 0 16 19 && looks 2 1 16 19 && looks 1 0 16 19
-- Better qualities keep more. The brightness has 219 levels.
#guard [50, 75, 80, 90, 95, 99].map (fun q => let s := slackOf q; (s.each.floor, (16 * s.mean).floor, s.color.floor)) =
  [(11, 14, 5), (8, 10, 4), (6, 8, 3), (3, 4, 1), (2, 2, 1), (1, 1, 0)]

/-- The first `count` pixels become this gray, whose brightness is `light`. The second frame leaves this out,
    and says that its screen has this brightness there. Before, it was 128. -/
def leaves (count : Nat) (level light : UInt8) (says : Option UInt8 := some 128) : List String :=
  let source : Picture := .make 32 16 fun x y => gray (if x < count && y = 0 then level else if x < 16 then 130 else 140)
  let screen (first : UInt8) (right : UInt8 := 136) : Reduced :=
    .planes (.make 32 16 fun x y => if x < count && y = 0 then first else if x < 16 then 128 else right) (plain 16 8 128) (plain 16 8 128)
  let first := screen 128 128
  let all := [halves 130 130, source]
  faults (webp 99) (movie (all.map frame)) (movie [lossyFrame 128 128, lossyFrame 128 136 0])
    { frames := all, reduced := [first, screen light], shown := (says.map fun v => [first, screen v]).getD []
      targets := [brightness 128 128, brightness 128 136] }
#guard leaves 1 132 129 = [] && leaves 2 132 129 = ["what an animation leaves out is too small to see"]
#guard leaves 1 134 131 = ["what an animation leaves out is too small to see"]
#guard leaves 1 132 129 none = ["what stays on the screen doesn't change in the source"]
-- This is close enough, but it's another change.
#guard leaves 1 132 129 (some 130) = ["a pixel is the new one or the one before", "what stays on the screen doesn't change in the source"]
-- Every screen has to be opaque.
#guard filmed (lossyFrame 128 136) (source := .make 32 16 fun x _ => if x = 0 then gray 130 254 else gray (if x < 16 then 130 else 140)) =
  ["the result has weighted means of the pixels"]
-- A frame without losses can keep a part, too, and one transparent pixel is enough if nothing changes.
#guard
  let kept (c : Color) := filmed (frame (.make 32 16 fun x _ => if x < 16 then gray 0 0 else c) true)
  kept (gray 140) = [] && kept (gray 142) = ["a lossless result has the colors of the planes"]
#guard
  let nothing := frame (pixel 0 0) true
  filmed nothing (brightness 128 128) (halves 130 130) = [] && filmed nothing = ["what stays on the screen doesn't change in the source"]

-- Gray 3 and gray 4 have the same brightness, 19. A frame could paint one of them, and a later
-- one with every other pixel transparent the other one: a flat screen would get a pattern.
#guard
  let screen := plain 4 2 (gray 3)
  let small := Reduced.planes (plain 4 2 19) (plain 2 1 128) (plain 2 1 128)
  let twice (c : UInt8) :=
    let second := frame (.make 4 2 fun x j => if (x + j) % 2 = 0 then gray 0 0 else gray c) true
    faults (webp 99) (movie [frame screen, frame screen]) (movie [frame screen, second])
      { frames := [screen, screen], reduced := [small, small] }
  twice 3 = [] && twice 4 = ["the same brightness and colors always become the same color"]

-- With Lanczos, the first pixel would be darker than black. It has the brightness of black.
#guard
  let wide := row [gray 0, gray 0, gray 255, gray 0]
  let small := row [gray 0, gray 143, gray 87]
  let reduced (first : UInt8) : Reduced :=
    .planes (.make 3 1 fun x _ => [first, 139, 91][x]!) (plain 2 1 128) (plain 2 1 128)
  let shown (first : UInt8) (black : Color) := faults { webp 99 with width := some 3 } (picture wide)
    (picture (.make 3 1 fun x _ => if x = 0 then black else small.at x 0))
    { frames := [wide], reductions := weights .lanczos wide small, reduced := [reduced first] }
  shown 16 (gray 0) = [] && shown 14 (gray 0) = ["the result has weighted means of the pixels"]

/-- Are these the brightness and the first color of a screen with 4 × 2 pixels? Its other color is 128. -/
def video (screen : Picture) (y u : List UInt8) (r : Option Reduction := none) : Bool :=
  reducesToVideo r (1, 1) 1 screen (.make (y.length / 2) 2 fun x j => y[y.length / 2 * j + x]!) (.make u.length 1 fun x _ => u[x]!) (plain u.length 1 128)
-- This gray has a brightness of 127.65, so it can't become 127.
#guard video (plain 4 2 (gray 130)) (.replicate 8 128) [128, 128] && !video (plain 4 2 (gray 130)) (.replicate 8 127) [128, 128]
-- This one has 147.4. A program with 147.5 for it can have 148, but then for all of its pixels.
#guard [147, 148].all fun y => video (plain 4 2 (gray 153)) (.replicate 8 y) [128, 128]
#guard !video (plain 4 2 (gray 153)) [147, 147, 147, 147, 147, 147, 147, 148] [128, 128]
-- A bit more blue is 129.3 for the first color.
#guard video (plain 4 2 ⟨128, 128, 131, 255⟩) (.replicate 8 126) [129, 129]
#guard [[130, 130], [128, 129]].all fun u => !video (plain 4 2 ⟨128, 128, 131, 255⟩) (.replicate 8 126) u

/-- The first two columns are white and black, so they have a mean of 125.5. The others are gray. -/
def narrowed (y : List UInt8) (kernel : Kernel := .average) : Bool :=
  let p : Picture := .make 4 4 fun x _ => gray (if x = 0 then 255 else if x = 1 then 0 else 130)
  (weights kernel p (plain 2 2 (gray 0))).any fun r => video p y [128] r
#guard narrowed [125, 128, 125, 128] && narrowed [126, 128, 126, 128] && !narrowed [124, 128, 124, 128] && !narrowed [127, 128, 127, 128]
#guard !narrowed [125, 127, 125, 127] && !narrowed [125, 128, 125, 127]

-- Two columns share a color, so a part of the planes starts with the first one of them.
def odd : Reduced := .planes (plain 5 3 128) (plain 3 2 128) (plain 3 2 128)
#guard [⟨0, 0, 5, 3⟩, ⟨2, 0, 3, 3⟩, ⟨0, 2, 1, 1⟩].all odd.aligned && [⟨1, 0, 4, 3⟩, ⟨0, 1, 5, 2⟩].all (!odd.aligned ·)
-- A pixel changes if only its color does.
#guard
  let other : Reduced := .planes (plain 5 3 128) (.make 3 2 fun x y => if x = 1 && y = 1 then 129 else 128) (plain 3 2 128)
  odd.same other 1 2 && odd.same other 2 1 && !odd.same other 2 2 && !odd.same other 3 2 && odd.same other 4 2

/- ---- JPEG ---- -/

/-- A picture that becomes a JPEG file with these levels in the first column of its brightness, and
    only mean colors. `targets` are the planes for which they stand, and `behind` is how far white and
    black go behind these. -/
def printedAs (quality : Nat) (p : Picture) (brightness : Array Int) (colors : Int × Int) (targets : List (Grid UInt8))
    (behind : UInt8 := 0) : List String :=
  let n := if quality < 90 then 2 else 1
  let component (factor : Nat) (color : Bool) (level : Array Int) : Component :=
    { across := factor, down := factor, steps := jpegSteps quality color
      squares := plain 1 1 (.ofFn fun k : Fin 64 => if k.val % 8 = 0 then level.getD (k.val / 8) 0 else 0) }
  let photo : Photo := { w := p.w, h := p.h, space := .ycc, baseline := true, components :=
    [component n false brightness, component 1 true #[colors.1], component 1 true #[colors.2]] }
  faults { webp quality with format := .baseline } (picture p) (still (.photo photo)) { frames [p] [p] with targets := [targets ++ [targets.head!.map fun _ => behind]] }

/-- The nearest levels for the first column of patterns in a square -/
def columnOf (quality : Nat) (color : Bool) (plane : Grid UInt8) : Array Int := .ofFn fun k : Fin 8 =>
  let square : Array Rat := .ofFn fun i : Fin 64 => (plane.at (i.val % 8) (i.val / 8)).toNat - 128
  (strength cosines[8 * k.val]! square / (jpegSteps quality color)[8 * k.val]! + 1 / 2).floor
/-- The nearest level of the mean, if all samples have this value -/
def meanOf (quality : Nat) (color : Bool) (value : UInt8) : Int := (columnOf quality color (plain 8 8 value))[0]!

/-- Red above blue. A plane of colors with half the size has one row of means here. -/
def redBlue (color2 color3 : Nat) : List String :=
  let p : Picture := .make 1 2 fun _ y => if y = 0 then ⟨255, 0, 0, 255⟩ else ⟨0, 0, 255, 255⟩
  let colors (first rest : UInt8) : Grid UInt8 := .make 8 8 fun _ y => if y = 0 then first else rest
  let light : Grid UInt8 := .make 8 8 fun _ y => if y = 0 then 76 else 29
  printedAs 50 p (columnOf 50 false light) (meanOf 50 true 170, meanOf 50 true 181) [light, colors 170 (.ofNat color2), colors 181 (.ofNat color3)]

#guard redBlue 170 181 = []
-- The last row of colors goes on, not the last row of pixels.
#guard redBlue 255 107 = ["its planes stand for the pixels", "each level is right"]

-- The blue of this color is 128.17, so half of it isn't 127, also if a program rounds twice.
def bluish (u : UInt8) : List String :=
  printedAs 89 (pixel 0 |>.map fun _ => ⟨254, 255, 255, 255⟩) #[meanOf 89 false 255] (meanOf 89 true u, 0) [plain 8 8 255, plain 8 8 u, plain 8 8 128]
#guard bluish 128 = [] && bluish 127 = ["its planes stand for the pixels"] && bluish 129 = ["its planes stand for the pixels"]

/-- A gray photo with two squares, which becomes a JPEG file with three planes. In the second
    square, the levels of both colors are the lowest ones, or there are none. -/
def recolored (wrong : Bool) : List String :=
  let gray8 : Grid UInt8 := plain 16 8 128
  let two (wrong : Bool) : Component := { across := 1, down := 1, steps := .replicate 64 1
                                          squares := .make 2 1 fun x _ => (Array.replicate 64 0).set! 0 (if wrong && x = 1 then -1024 else 0) }
  let source : Photo := { w := 16, h := 8, space := .gray, components := [two false] }
  let target : Photo := { w := 16, h := 8, space := .ycc, baseline := true, components := [two false, two wrong, two wrong] }
  let same (n : Nat) : List Weights := (List.range n).map fun i => ⟨i, [2 ^ 14]⟩
  faults { webp 100 with format := .baseline } (still (.photo source) .jpeg) (still (.photo target))
    { parts := [{ samples := plain 16 8 128 }], reductions := [{ kernel := .lanczos, across := same 16, down := same 8 }]
      reduced := [.planes gray8 gray8 gray8], targets := [[gray8, gray8, gray8, plain 16 8 0]] }
#guard recolored false = [] && recolored true = ["each level is right"]

/-- The same photo becomes a file with brightness only. In its second square, both colors are `color`. -/
def grayed (color : UInt8) (job : Job := { webp 100 with format := .jpeg }) (profile : Option File := none) : List String :=
  let gray8 : Grid UInt8 := plain 16 8 128
  let half : Grid UInt8 := .make 16 8 fun x _ => if x < 8 then 128 else color
  let only (steps : Array Nat) : Photo := { w := 16, h := 8, space := .gray, baseline := true
                                            components := [{ across := 1, down := 1, steps, squares := plain 2 1 (.replicate 64 0) }] }
  let same (n : Nat) : List Weights := (List.range n).map fun i => ⟨i, [2 ^ 14]⟩
  faults job { still (.photo (only (.replicate 64 1))) .jpeg with profile } { still (.photo (only (jpegSteps job.quality false))) with profile }
    { parts := [{ samples := plain 16 8 128 }], reductions := [{ kernel := .lanczos, across := same 16, down := same 8 }]
      reduced := [.planes gray8 half half], targets := [[gray8, half, half, plain 16 8 0]] }
#guard grayed 128 = []
-- With a color in half of it, the levels of a color can't be missing, also if nobody sees one that is so weak.
#guard "each level is right" ∈ grayed 130 && "each level is right" ∈ grayed 127
#guard grayed 128 { webp 100 with format := .baseline } = ["only files for new programs have no colors"]

-- Behind a transparent pixel, there is exactly white. A gray one with alpha 128 is 154.75 in
-- front of it, which becomes 155 before anything else.
#guard printedAs 100 (pixel 0 0) #[1016] (0, 0) [plain 8 8 255, plain 8 8 128, plain 8 8 128] = []
#guard printedAs 100 (pixel 0 0) #[1008] (-8, -8) [plain 8 8 254, plain 8 8 127, plain 8 8 127] = ["its planes stand for the pixels"]
#guard printedAs 100 (pixel 55 128) #[216] (0, 0) [plain 8 8 155, plain 8 8 128, plain 8 8 128] = []
#guard printedAs 100 (pixel 55 128) #[208] (0, 0) [plain 8 8 154, plain 8 8 128, plain 8 8 128] = ["its planes stand for the pixels"]
#guard printedAs 89 (pixel 0 0) #[meanOf 89 false 255] (0, 0) [plain 8 8 255, plain 8 8 128, plain 8 8 128] = []
#guard printedAs 89 (pixel 0 0) #[meanOf 89 false 255] (meanOf 89 true 127, meanOf 89 true 127) [plain 8 8 255, plain 8 8 127, plain 8 8 127] = ["its planes stand for the pixels"]

/-- A gray square with wave 4 from top to bottom, which has the strength `eighths` / 8. Each sample changes
    it by 1 / 8. The levels of all other waves are 0, and this one has `level`. -/
def ripple (quality eighths : Nat) (level : Int) : List String :=
  let light : Grid UInt8 := .make 8 8 fun x y =>
    -- Two rows with different signs follow each other, so the mean stays the same.
    let more := eighths / 64 + if 8 * (y / 2) + x < eighths % 64 / 2 then 1 else 0
    .ofNat (if y % 4 = 0 || y % 4 = 3 then 128 + more else 128 - more)
  printedAs quality (light.map (gray ·)) (#[0, 0, 0, 0].push level) (0, 0) [light, plain 8 8 128, plain 8 8 128]
/-- The largest even number of eighths of a strength which is not above this one -/
def eighthsOf (strength : Rat) : Nat := (4 * strength).floor.toNat * 2
-- A level can be left out if the strength is at most 3 / 4 of a step, and 0.3 for the precision of transforms.
#guard
  let step := (jpegSteps 50 false)[32]!
  let most := eighthsOf (3 / 4 * step + 0.3)
  ripple 50 most 0 = [] && ripple 50 (most + 2) 0 = ["each level is right"] &&
  -- All others are the nearest ones: from half of a step on, and up to one and a half.
  ripple 50 (eighthsOf (step / 2 - 0.3) + 2) 1 = [] && ripple 50 (eighthsOf (step / 2 - 0.3) - 2) 1 = ["each level is right"] &&
  ripple 50 (eighthsOf (3 / 2 * step + 0.3)) 1 = [] && ripple 50 (eighthsOf (3 / 2 * step + 0.3) + 2) 1 = ["each level is right"]
-- With steps of 1 and 2, nothing is left out.
#guard [0, 1].map (fun level => [1, 2, 3].map fun step => jpegPrecision.below { pattern := #[], step, level, waves := 1 }) =
  [[0.8, 1.3, 2.55], [0.8, 1.3, 1.8]]
-- No step gets coarser with a higher quality. Only from 89 to 90 those of colors do, because they stand for
-- 2 × 2 pixels before that, and for single ones afterwards.
#guard [false, true].all fun color => (List.range 99).all fun n =>
  let steps := (jpegSteps (n + 1) color).zip (jpegSteps (n + 2) color)
  (color && n + 1 = 89) || steps.all fun (now, next) => next ≤ now
-- A mean is never left out. This one has a strength between a half and 3 / 4 of its step.
#guard
  let step := (jpegSteps 50 false)[0]!
  let value := 128 + step / 16 + 1
  let strength : Rat := 8 * (value - 128 : Nat)
  step / 2 + 0.3 < strength && strength ≤ 3 / 4 * step + 0.3 &&
  [0, 1].map (fun level => printedAs 50 (pixel (.ofNat value)) #[level] (0, 0) [plain 8 8 (.ofNat value), plain 8 8 128, plain 8 8 128]) =
    [["each level is right"], []]

/-- A square with one gray, whose file stands for samples which are `behind` away from it, and `more` further away -/
def beyond (value behind : UInt8) (more : Int := 0) : List String :=
  -- The strength of the mean is 8 times as large as a sample.
  let away := 8 * (behind.toNat + more)
  let strength : Int := 8 * (value.toNat - 128) + if value < 128 then -away else away
  let step : Int := (jpegSteps 50 false)[0]!
  printedAs 50 (pixel value) #[(2 * strength + step) / (2 * step)] (0, 0) [plain 8 8 value, plain 8 8 128, plain 8 8 128] behind
-- White can be whiter, and black blacker, but only up to this distance.
#guard [0, 255].all fun value => beyond value 0 = [] && beyond value (.ofNat mostBehind) = [] &&
  beyond value (.ofNat (mostBehind + 1)) = ["samples are only a bit behind white and black"] &&
  -- The levels have to stand for exactly these samples.
  beyond value 0 4 = ["each level is right"] && beyond value (.ofNat mostBehind) (-4) = ["each level is right"]
-- All other samples stay as they are.
#guard [1, 128, 254].all fun value => beyond value 8 (-8) = [] && beyond value 8 = ["each level is right"]

-- The brightness of this color is 127.499, but a wave between 127 and 128 comes from nowhere.
def solid : Picture := plain 8 8 ⟨111, 136, 127, 255⟩
def waving : Grid UInt8 := .make 8 8 fun _ y => if y % 4 = 0 || y % 4 = 3 then 127 else 128
#guard printedAs 100 solid #[-8] (0, -96) [plain 8 8 127, plain 8 8 128, plain 8 8 116] = []
#guard printedAs 100 solid #[-4, 0, 0, 0, -4] (0, -96) [waving, plain 8 8 128, plain 8 8 116] = ["its planes stand for the pixels"]

/- ---- AVIF ---- -/

/-- An AVIF file for one pixel. What is in it comes from another program. -/
def avif (quality : Nat) (p q : Picture) : List String :=
  faults { png with format := .avif, quality } (picture p) (picture q) (frames [p] [p])

#guard avif 100 (pixel 7) (pixel 7) = []
#guard avif 100 (pixel 0) (pixel 255) = ["a lossless result has exactly the reduced pixels"]
#guard avif 100 (pixel 0) (pixel 0 0) = ["a lossless result has exactly the reduced pixels"]
#guard avif 80 (pixel 7) (pixel 9) = []
#guard avif 80 (pixel 0) (pixel 255) = ["the loss is fine for this quality"]
#guard avif 80 (pixel 7) (pixel 7 254) = ["a lossy result keeps alpha"]
-- Its pictures are pixels, and not those of other formats.
#guard "the format is the one that was asked for" ∈
  faults { png with format := .avif } (picture (plain 8 8 (gray 128))) (still (.photo smooth)) (frames [plain 8 8 (gray 128)] [plain 8 8 (gray 128)])

end Kotsubu.Spec.Examples
