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
  { frames := all, reduced }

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
  [{ kernel := k, across := rounded k.columns (axis p.w q.w x) (2 ^ 14), down := rounded k (axis p.h q.h y) rows }]

/- ---- Pictures without losses ---- -/

def copied (p q : Picture) : List String := faults png (picture p) (picture q) (frames [p] [p])

#guard copied (pixel 7) (pixel 7) = []
#guard copied (pixel 7) (pixel 8) = ["a lossless result has exactly the reduced pixels"]
#guard copied (pixel 7) (pixel 7 254) = ["a lossless result has exactly the reduced pixels"]
-- Nobody sees the color of a transparent pixel.
#guard copied (pixel 7 0) (pixel 99 0) = []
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
-- An average has up to 64 rows. If there are more, 64 of them stand for all.
#guard smaller .average (fence 66) (pixel 0 128) = ["the kernel fits to the file"]
#guard smaller .sparse (fence 66) (pixel 0 128) = [] && smaller .sparse (fence 64) (pixel 0 128) = ["the kernel fits to the file"]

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
#guard Weights.right ⟨49, [98, 129, 27]⟩ .average tall 25 128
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

-- A GIF file has the same averages, also if most of its first frame has one color.
def calm : Picture := .make 101 1 fun _ _ => gray 0
def dots : Picture := .make 101 1 fun x _ => gray (if x = 25 || x = 75 then 255 else 0)
#guard [Kind.png, .gif].all fun kind => reduced kind .average calm dots (gray 0) (gray 5) = []
#guard reduced .gif .average calm dots (gray 0) (gray 255) = ["the result has weighted means of the pixels"]

-- Animations with more than 64 rows for a new one take 64 of them, and Lanczos never is for them.
-- Of 65 rows, the one in the middle doesn't count.
def band (h : Nat) : Picture := .make 1 h fun _ y => gray (if 20 ≤ y && y < 45 then 255 else 0)
#guard reduced .png .sparse (band 65) (band 65) (gray 96) (gray 96) = []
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

/-- One of its frames can also stay for several frames of the source, if nothing changes in between. -/
def stays (shades : List UInt8) (before after : List Rat) (kept : List UInt8) : List String :=
  let made (shades : List UInt8) (times : List Rat) := movie ((shades.zip times).map fun (v, t) => frame (pixel v) false t)
  let all := shades.map fun v => pixel v
  faults (webp 100) (made shades before) (made kept after) (frames all all)
#guard stays [1, 5, 5, 5] [20, 50, 40, 30] [20, 120] [1, 5] = []
#guard stays [1, 5, 5, 1] [20, 50, 40, 30] [20, 90, 30] [1, 5, 1] = []
#guard stays [1, 5, 6, 5] [20, 50, 40, 30] [20, 120] [1, 5] = ["what stays on the screen doesn't change in the source", "what stays on the screen doesn't change in the source"]
-- Not even a millisecond gets lost.
#guard stays [1, 5, 5, 5] [20, 50, 40, 30] [20, 119] [1, 5] = ["each frame has its time"]
#guard stays [1, 5, 5, 5] [20, 50, 40, 30] [20, 90] [1, 5] ≠ []
-- A browser would show the second or the third of these pictures for 100 ms.
#guard stays [1, 5, 5] [20, 10, 40] [20, 50] [1, 5] ≠ []
#guard stays [1, 5, 5] [20, 40, 10] [20, 50] [1, 5] ≠ []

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
#guard timed .png [65535000, 1] [16776500, 1] = ["each frame has a time for such a file", "each frame has its time"]
#guard timed .png [16000000, 1] [16000000, 1] = []
#guard timed .png [16000000, 1] [15999500, 1] = ["each frame has a time for such a file", "each frame has its time"]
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
#guard white png id (size := (8193, 1)) = ["the result isn't too large"]
#guard white png id (size := (16385, 1)) = ["the result isn't too large", "the source isn't too large"]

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
  let video : Video := {
    w := 2, h := 2, y := plain 2 2 126, u := plain 1 1 128, v := plain 1 1 128, alpha := none, simple := false, sharpness := 0
    macroblocks := plain 1 1 {
      steps := stepsOf 80, smoothing := filterOf 80, second := some (.replicate 16 0)
      predictions := .replicate 16 (.replicate 16 126) ++ .replicate 8 (.replicate 16 128), levels := .replicate 24 (.replicate 16 0) } }
  faults { webp 80 with width := some 2 } (still (.photo (grayPhoto c)) .jpeg) (still (.video video))
    { frames [q] [q] with n := 2, parts := [{ n := 2, coarse := true, samples := plain 2 2 128 }], losses := [{ ways := plain 1 1 .own }] }
#guard withoutBit 11 true = []
#guard withoutBit 12 true ≠ []
#guard withoutBit 11 false ≠ []

/- ---- Scans ---- -/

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

/- ---- The levels of our own writers ---- -/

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

-- In a JPEG file with steps of 1 and 2, nothing is left out.
#guard [0, 1].map (fun level => [1, 2, 3].map fun step => jpegPrecision.below { pattern := #[], step, level, waves := 1 }) =
  [[0.8, 1.3, 2.55], [0.8, 1.3, 1.8]]
-- No step gets coarser with a higher quality. Only from 89 to 90 those of colors do, because they stand for
-- 2 × 2 pixels before that, and for single ones afterwards.
#guard [false, true].all fun color => (List.range 99).all fun n =>
  let steps := (jpegSteps (n + 1) color).zip (jpegSteps (n + 2) color)
  (color && n + 1 = 89) || steps.all fun (now, next) => next ≤ now

/- ---- Still pictures with losses ---- -/

-- LossExamples.lean has the rules for the errors. These are about the files.

/-- A picture that becomes this one, if each pixel is compared on its own -/
def lossy (job : Job) (p : Picture) (image : Image) (way : Loss.Way := .own) : List String :=
  faults job (picture p) (still image) { frames [p] [p] with losses := [{ ways := plain ((p.w + 15) / 16) ((p.h + 15) / 16) way }] }

/-- A JPEG file whose squares of 8 × 8 samples have a single value: brightness, and two colors if there are any. A color
    can belong to `across` × `down` pixels. -/
def jpeg (w h : Nat) (planes : List (List Nat)) (across down : Nat := 1) : Image :=
  let component (i : Nat) (means : List Nat) : Component :=
    { across := if i = 0 then across else 1, down := if i = 0 then down else 1, steps := .replicate 64 1
      squares := .make means.length 1 fun x _ => (Array.replicate 64 0).set! 0 (8 * ((means[x]! : Int) - 128)) }
  .photo { w, h, space := if planes.length = 1 then .gray else .ycc, baseline := true, components := planes.zipIdx.map fun (means, i) => component i means }

def tooFar := "the errors are small enough for this quality"
-- At quality 90, each square can be 2 levels brighter or darker.
#guard [128, 130].all fun y => lossy { webp 90 with format := .baseline } (plain 16 8 (gray 128)) (jpeg 16 8 [[128, y], [128, 128], [128, 128]]) = []
#guard [125, 131].all fun y => lossy { webp 90 with format := .baseline } (plain 16 8 (gray 128)) (jpeg 16 8 [[128, y], [128, 128], [128, 128]]) = [tooFar]
-- It doesn't matter which steps a file has.
#guard lossy { webp 1 with format := .baseline } (plain 8 8 (gray 128)) (jpeg 8 8 [[128], [128], [128]]) = []
-- A gray file is like one whose colors are 128. Only new programs have to read it.
#guard lossy { webp 90 with format := .jpeg } (plain 8 8 (gray 128)) (jpeg 8 8 [[128]]) = []
#guard lossy { webp 90 with format := .jpeg } (plain 8 8 ⟨148, 118, 128, 255⟩) (jpeg 8 8 [[128]]) = [tooFar]
#guard lossy { webp 90 with format := .baseline } (plain 8 8 (gray 128)) (jpeg 8 8 [[128]]) = ["only files for new programs have no colors"]
-- 2 × 2 pixels can share a color. For all other shapes, nothing says how to compare it.
#guard lossy { webp 90 with format := .baseline } (plain 8 8 (gray 128)) (jpeg 8 8 [[128], [128], [128]] 2 1) = [tooFar]
#guard lossy { webp 90 with format := .baseline } (plain 8 8 (gray 128)) (jpeg 8 8 [[128], [128], [128]] 1 1) .mean = [tooFar]
-- Behind a transparent pixel, there is exactly white. A gray one with alpha 128 is 154.75 in front of it, which becomes 155 before anything else.
#guard [(gray 0 0, 255), (gray 0 0, 253), (gray 55 128, 155)].all fun (c, y) => lossy { webp 90 with format := .baseline } (plain 8 8 c) (jpeg 8 8 [[y], [128], [128]]) = []
#guard [(gray 0 0, 252), (gray 55 128, 152), (gray 55 128, 158)].all fun (c, y) => lossy { webp 90 with format := .baseline } (plain 8 8 c) (jpeg 8 8 [[y], [128], [128]]) = [tooFar]

/-- A macroblock without any pattern -/
def flat : Macroblock :=
  { steps := stepsOf 1, smoothing := 0, second := some (.replicate 16 0)
    predictions := .replicate 24 (.replicate 16 128), levels := .replicate 24 (.replicate 16 0) }

/-- A WebP file with losses, whose samples are the same everywhere -/
def samples (w h : Nat) (y : UInt8) (alpha : Option UInt8 := none) : Image :=
  .video { w, h, y := plain w h y, u := plain ((w + 1) / 2) ((h + 1) / 2) 128, v := plain ((w + 1) / 2) ((h + 1) / 2) 128, alpha := alpha.map (plain w h)
           macroblocks := plain ((w + 15) / 16) ((h + 15) / 16) flat, simple := true, sharpness := 7 }
-- Gray 128 is 125.9 in the range of video. At quality 80, it can be 3 levels off, or 2.6 of these. The rest of the file is free.
#guard [124, 126, 128].all fun y => lossy (webp 80) (plain 9 9 (gray 128)) (samples 9 9 y) = [] && lossy (webp 80) (plain 9 9 (gray 128)) (samples 9 9 y) .mean = []
#guard [123, 129].all fun y => lossy (webp 80) (plain 16 16 (gray 128)) (samples 16 16 y) = [tooFar]
-- Alpha can move by 8 levels, but never from or to one of its ends.
def moved := "alpha moves by 8 levels at most, and never from or to an end"
#guard [127, 128, 129].all fun a => lossy (webp 80) (plain 16 16 (gray 128 128)) (samples 16 16 126 (some a)) = []
#guard [120, 136].all fun a => lossy (webp 1) (plain 16 16 (gray 128 128)) (samples 16 16 126 (some a)) = []
#guard [119, 137].all fun a => lossy (webp 1) (plain 16 16 (gray 128 128)) (samples 16 16 126 (some a)) = [moved]
#guard [(254, 255), (255, 254), (0, 1)].all fun (before, now) => lossy (webp 80) (plain 16 16 (gray 128 before)) (samples 16 16 126 (some now)) = [moved]
#guard lossy (webp 80) (plain 16 16 (gray 128 1)) (samples 16 16 126 (some 0)) = [moved, tooFar]
-- On white, a gray picture is then up to 4 levels darker.
#guard lossy (webp 80) (plain 16 16 (gray 128 128)) (samples 16 16 126 (some 136)) = [tooFar]
-- It's the same without losses in the file, but only below quality 100.
#guard lossy (webp 80) (plain 16 16 (gray 128 128)) (.pixels ((plain 16 16 (gray 128 130)).map Color.light)) = []
#guard faults (webp 100) (picture (pixel 128 128)) (picture (pixel 128 129)) (frames [pixel 128 128] [pixel 128 128]) = ["a lossless result has exactly the reduced pixels"]
-- A file without losses has to keep the same rules below quality 100, and is exact from there on.
#guard [128, 131].all fun v => lossy (webp 80) (plain 16 16 (gray 128)) (.pixels ((plain 16 16 (gray v)).map Color.light)) = []
#guard lossy (webp 80) (plain 16 16 (gray 128)) (.pixels ((plain 16 16 (gray 132)).map Color.light)) = [tooFar]
#guard faults (webp 100) (picture (pixel 128)) (picture (pixel 129)) (frames [pixel 128] [pixel 128]) = ["a lossless result has exactly the reduced pixels"]
#guard lossy (webp 100) (pixel 128) (samples 1 1 126) ≠ []
-- Somebody has to say how to compare them.
#guard faults (webp 80) (picture (pixel 128)) (picture (pixel 128)) (frames [pixel 128] [pixel 128]) = ["a lossy picture has a smaller one, and a way to compare both"]

/- ---- Animations with losses ---- -/

/-- An animation with these screens of 16 × 8 pixels becomes this one. Each pixel is compared on its own. -/
def moving (quality : Nat) (all : List Picture) (steps : List Step) (choices : Nat := all.length) : List String :=
  faults (webp quality) (movie (all.map frame)) (movie steps)
    { frames all all with screens := .replicate choices (.shown { ways := plain 1 1 .own }) }

/-- Two halves with these amounts of gray -/
def halves (left right : UInt8) (alpha : UInt8 := 255) : Picture := .make 16 8 fun x _ => gray (if x < 8 then left else right) alpha

/-- A frame with losses for that. `left` and `right` are its samples: gray 128 is 126, and gray 138 is 134.5. Its left half has this alpha. -/
def lossyFrame (left right : UInt8) (alpha : UInt8 := 255) (front : Bool := alpha ≠ 255) : Step :=
  { frame (halves 0 0) with
    front, image := .video {
      w := 16, h := 8, y := .make 16 8 fun x _ => if x < 8 then left else right, u := plain 8 4 128, v := plain 8 4 128
      alpha := if alpha = 255 then none else some (.make 16 8 fun x _ => if x < 8 then alpha else 255)
      macroblocks := plain 1 1 flat, simple := true, sharpness := 0 } }

-- The second frame only changes the right half, with transparent pixels in the left one, or it has all of them once more.
#guard moving 90 [halves 128 128, halves 128 138] [lossyFrame 126 126, lossyFrame 99 134 0] = []
#guard moving 90 [halves 128 128, halves 128 138] [lossyFrame 126 126, lossyFrame 126 134] = []
-- A mistake in the first screen stays wrong, as long as somebody sees it.
#guard moving 90 [halves 128 128, halves 128 138] [lossyFrame 130 126, lossyFrame 99 134 0] = [tooFar, tooFar]
#guard moving 90 [halves 128 128, halves 128 138] [lossyFrame 130 126, lossyFrame 126 134] = [tooFar]
-- It can't keep what changes, except if that is too small to see.
#guard moving 90 [halves 128 128, halves 138 138] [lossyFrame 126 126, lossyFrame 99 134 0] = [tooFar]
#guard moving 90 [halves 128 128, halves 129 138] [lossyFrame 126 126, lossyFrame 99 134 0] = []
-- Where two frames are mixed, nothing says what is right. If a frame replaces what is there, its alpha is that of the screen.
#guard moving 90 [halves 128 128, halves 128 138] [lossyFrame 126 126, lossyFrame 126 134 9] =
  ["each pixel shows a single frame", "a lossy result keeps alpha", tooFar]
#guard moving 90 [halves 128 128, halves 128 128] [lossyFrame 126 126, lossyFrame 126 126 9 false] = ["a lossy result keeps alpha"]
-- Frames without losses keep the same rules, also in the same animation. So a file can leave out what nobody sees.
#guard moving 90 [halves 128 128, halves 128 138] [lossyFrame 126 126, frame (.make 16 8 fun x _ => if x < 8 then gray 0 0 else gray 138) true] = []
#guard moving 90 [halves 128 128, halves 130 130] [frame (halves 128 128), frame (pixel 0 0) true] = []
#guard moving 90 [halves 128 128, halves 131 131] [frame (halves 128 128), frame (pixel 0 0) true] = [tooFar]
-- Alpha is exact, and faint pixels in front of nothing are only one frame.
#guard
  let faint (level alpha : UInt8) : List String := moving 90 [halves 128 128 99, halves 128 128 99] [frame (halves level level alpha) true, frame (pixel 0 0) true]
  faint 130 99 = [] && faint 128 98 = ["a lossy result keeps alpha", "a lossy result keeps alpha"]
-- At quality 100, nothing may be left out.
#guard moving 100 [halves 128 128, halves 128 128] [frame (halves 128 128), frame (pixel 0 0) true] (choices := 0) = []
#guard moving 100 [halves 128 128, halves 129 129] [frame (halves 128 128), frame (pixel 0 0) true] (choices := 0) = ["what stays on the screen doesn't change in the source"]
#guard moving 100 [halves 128 128, halves 128 128] [frame (halves 128 128), lossyFrame 126 126] (choices := 0) =
  ["only lower qualities have losses", "only a lossy result has frames with losses"]
-- Somebody has to say how to compare each screen.
#guard moving 90 [halves 128 128, halves 128 128] [frame (halves 128 128), frame (halves 128 128)] (choices := 1) =
  ["a lossy animation has a picture for each screen, and a way to compare both"]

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
