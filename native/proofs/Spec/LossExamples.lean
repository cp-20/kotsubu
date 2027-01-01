import Spec.LossPlanes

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

/-- The same for a file with another opacity -/
def withAlpha (alpha : Nat → Nat → Rat) (source : Picture) (quality : Nat) (file : Values) (way : Way) : Bool :=
  right source quality file false { ways := .make ((source.w + 15) / 16) ((source.h + 15) / 16) fun _ _ => way }
    (some (.make source.w source.h fun x y => alpha x y / 255))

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

/- ---- Another opacity ---- -/

#guard grounds.length = 8 && (grounds.map (·.light)).map (fun c => (c.r, c.g, c.b)) =
  [(0, 0, 0), (255, 0, 0), (0, 255, 0), (255, 255, 0), (0, 0, 255), (255, 0, 255), (0, 255, 255), (255, 255, 255)]

-- A black shadow with 2 levels more opacity is the same on black, and 2 levels darker on white. A white one is the other way around. So no ground alone is enough.
-- One sees less than half of it, so it may be off by less than half of 3 levels.
def shadow (level : UInt8) := picture 16 16 (fun _ _ => gray level) fun _ _ => 100
def same (level : UInt8) : Values := made (shadow level) .mean
#guard [0, 255].all fun level => withAlpha (fun _ _ => 101) (shadow level) 80 (same level) .mean && !withAlpha (fun _ _ => 102) (shadow level) 80 (same level) .mean
-- A few pixels can move further.
#guard withAlpha (fun x y => if isDot x y then 108 else 100) (shadow 0) 80 (same 0) .mean
#guard !withAlpha (fun x y => if x % 4 = 0 && y % 4 = 0 then 108 else 100) (shadow 0) 80 (same 0) .mean
-- Two mistakes add up, or one makes up for the other one. But it has to be right on all grounds.
def brighter : Values := made (shadow 0) .mean fun _ _ => 2
#guard withAlpha (fun _ _ => 100) (shadow 0) 80 brighter .mean && withAlpha (fun _ _ => 101) (shadow 0) 80 brighter .mean
#guard !withAlpha (fun _ _ => 99) (shadow 0) 80 brighter .mean
-- Pixels that share a color and move apart don't hide each other. Here, brightness alone is fine, because blue is darker than yellow, but not as far from it as
-- it is in its color.
def blueShadow := picture 16 16 (fun _ _ => (0, 0, 255)) fun _ _ => 100
#guard withAlpha (fun x _ => if x % 2 = 0 then 101 else 99) blueShadow 80 (made blueShadow .mean) .mean
#guard !withAlpha (fun x _ => if x % 2 = 0 then 101.25 else 98.75) blueShadow 80 (made blueShadow .mean) .mean
-- The same opacity is no change.
#guard withAlpha (fun _ _ => 100) (shadow 0) 90 (same 0) .mean && withAlpha (fun _ _ => 255) pattern 90 (made pattern .mean) .mean

/- ---- Screens of animations ---- -/

/-- Is this screen right, if all of its parts follow this way? -/
def showsRight (source : Picture) (quality : Nat) (screen : Grid Light) (way : Way) (tie : Tie := .stronger) : Bool :=
  rightScreen source quality screen (.shown { ways := .make ((source.w + 15) / 16) ((source.h + 15) / 16) fun _ _ => way, tie })

def hides (source : Picture) (quality : Nat) (screen : Grid Light) : Bool :=
  [Way.own, .mean, .strong].all fun way => [Tie.stronger, .mean, .light].all fun tie => !showsRight source quality screen way tie

def solid (c : Rgb) : Light := .solid c.1.toNat c.2.1.toNat c.2.2.toNat

/-- A screen where some pixels are equal to the source, and the others show what this file does -/
def painted (source : Picture) (file : Values) (exact : Nat → Nat → Bool) : Grid Light :=
  let shown := file.screen
  .make source.w source.h fun x y => if exact x y then let c := source.at x y; solid (c.r, c.g, c.b) else shown.at x y

-- What a still picture may show is right for a screen, too, and pixels that are exactly right don't spoil it.
#guard showsRight columns 95 (made columns .mean).screen .mean && !showsRight columns 95 (made columns .mean).screen .own
#guard showsRight four 95 (made four .strong).screen .strong && !showsRight four 95 (made four .strong).screen .mean
#guard showsRight columns 95 (painted columns (made columns .mean) fun _ _ => true) .mean
#guard showsRight columns 90 (painted columns (made columns .mean) fun x y => x < 8 && y < 2) .mean
#guard rightScreen columns 95 (made columns .mean).screen (.still (made columns .mean) { ways := .make 1 1 fun _ _ => .mean })
-- The still picture has to show the same, but only where somebody sees it.
#guard !rightScreen flat 95 (made flat .mean fun _ _ => 1).screen (.still (made flat .mean) { ways := .make 1 1 fun _ _ => .mean })
#guard
  let source := picture 16 16 (fun _ _ => gray 128) fun x _ => if x < 8 then 0 else 255
  let screen : Grid Light := .make 16 16 fun x _ => .solid (if x < 8 then 9 else 128) 128 128
  rightScreen source 95 screen (.still (made source .mean) { ways := .make 1 1 fun _ _ => .mean }) && showsRight source 95 screen .mean

-- A pixel doesn't have to be equal to the source for that. It is compared with the nearer color, so one that is 2 levels off has a small error.
def nearly (source : Picture) (file : Values) (own : Nat → Nat → Bool) : Grid Light :=
  let shown := file.screen
  .make source.w source.h fun x y => if own x y then let c := source.at x y; solid (c.r - 2, c.g - 2, c.b - 2) else shown.at x y
#guard showsRight columns 90 (nearly columns (made columns .mean) fun x y => x < 8 && y < 2) .mean
-- If only a part of a group gets its own colors, the others don't have the right mean anymore, with exact pixels as well as with these.
#guard !showsRight columns 90 (nearly columns (made columns .mean) fun x y => x < 7 && y < 2) .mean
#guard !showsRight columns 90 (painted columns (made columns .mean) fun x y => x < 7 && y < 2) .mean
-- Halfway between both, or beyond them, is far from each, so it stays wrong.
def between (share : Rat) : Grid Light :=
  let shown := (made columns .mean).screen
  .make 16 16 fun x y =>
    let (c, m) := (columns.at x y, shown.at x y)
    let mix (own : UInt8) (all : Rat) : Rat := own.toNat + share * (all - own.toNat)
    .solid (mix c.r m.r) (mix c.g m.g) (mix c.b m.b)
#guard showsRight columns 90 (between 0) .own && showsRight columns 90 (between 1) .mean
#guard hides columns 90 (between (1 / 2)) && hides columns 90 (between (-1 / 2)) && hides columns 90 (between (3 / 2))

-- Gray and blue columns share a color, which is too blue for the gray ones. If the blue ones become exact, nothing makes up for that.
def bluish := picture 16 16 fun x _ => if x % 2 = 0 then gray 128 else (128, 128, 240)
#guard showsRight bluish 80 (made bluish .mean).screen .mean
#guard hides bluish 80 (painted bluish (made bluish .mean) fun x _ => x % 2 = 1)

-- Blue is too strong in every other pixel, and too weak in those between. The mean of 2 × 2 pixels is right, but one can see it.
def board (much : Rat) : Grid Light := .make 16 16 fun x y => .solid 128 128 (if (x + y) % 2 = 0 then 128 + much else 128 - much)
#guard hides flat 80 (board 40) && showsRight flat 80 (board 5) .mean

-- The source has squares of violet and green. One pixel of each violet one is green, and the other three are exact. They are as far on the other side of
-- the reference, so the mean of the group is right. It still counts that one pixel is wrong (astra).
def violet : Rgb := (245, 46, 245)
def squares := picture 16 16 fun x y => if (x / 2 + y / 2) % 2 = 0 then violet else (85, 159, 85)
def hidden : Grid Light := .make 16 16 fun x y =>
  if (x / 2 + y / 2) % 2 = 0 then (if x % 2 = 1 && y % 2 = 1 then .solid 5 215.5 5 else solid violet) else solid (85, 159, 85)
#guard hides squares 80 hidden

-- Something red stays in a flat picture whose sides are odd. The groups at the edge have fewer pixels, but they count like the others.
def small := picture 6 3 fun _ _ => gray 128
def rest (much : Rat) : Grid Light := .make 6 3 fun x y => .solid (if x = 2 && y = 1 then 128 else 128 + much) 128 128
#guard hides small 95 (rest 20) && showsRight small 95 (rest 3) .mean

-- Rule 1 holds for the brightness of a screen, too.
#guard hides flat 90 (.make 16 16 fun _ _ => .solid 131 131 131) && showsRight flat 90 (.make 16 16 fun _ _ => .solid 130 130 130) .own

-- A screen of another size is wrong.
#guard !showsRight flat 90 (.make 16 8 fun _ _ => .solid 128 128 128) .own

/- ---- Made from planes ---- -/

/-- A file with this picture -/
def fileOf (image : Image) (orientation : Nat := 1) : Movie :=
  { kind := .webp, w := 4, h := 4, steps := [{ place := ⟨0, 0, 4, 4⟩, image }], orientation }

/-- A lossy WebP picture of 4 × 4 pixels with these planes -/
def stored (light blue red : Nat → Nat → UInt8) : Image :=
  let v : Video := {
    w := 4, h := 4, y := .make 4 4 light, u := .make 2 2 blue, v := .make 2 2 red, alpha := none
    macroblocks := .make 1 1 fun _ _ => default, simple := false, sharpness := 0 }
  .video v

/-- Red, green and blue in the smaller picture of 2 × 2 pixels, as whole numbers -/
def reduced (light red : UInt8) : Option (List (Int × Int × Int)) :=
  let near (x : Rat) := (x + 1 / 2).floor
  ((fileOf (stored (fun _ _ => light) (fun _ _ => 128) fun _ _ => red)).fromPlanes 2 2 true).map fun s =>
    s.levels.values.toList.map fun (r, g, b) => (near r, near g, near b)

-- White stays white. The plane of red ends at 255 (240 in the file means 255.5), but red itself can be brighter than any screen.
#guard reduced 235 128 = some (List.replicate 4 (255, 255, 255))
#guard reduced 235 240 = some (List.replicate 4 (433, 164, 255))
-- Brightness ends at white and black, also if a WebP file stores more.
#guard reduced 255 128 = some (List.replicate 4 (255, 255, 255)) && reduced 0 128 = some (List.replicate 4 (0, 0, 0))

-- A picture that is stored the other way round and gets turned is the same one, also with an odd number of columns.
#guard
  let light (x y : Nat) : UInt8 := .ofNat (40 + 30 * x + 11 * y)
  let tint (x y : Nat) : UInt8 := .ofNat (90 + 50 * x + 9 * y)
  let of (image : Image) (orientation : Nat) := ((fileOf image orientation).fromPlanes 3 3 true).map fun s => (s.levels.values, s.shared.map (·.values))
  let upright := of (stored light tint tint) 1
  upright.isSome && upright == of (stored (fun x y => light (3 - x) y) (fun x y => tint (1 - x) y) fun x y => tint (1 - x) y) 2 &&
  upright == of (stored (fun x y => light (3 - x) (3 - y)) (fun x y => tint (1 - x) (1 - y)) fun x y => tint (1 - x) (1 - y)) 3

-- Planes also count if the picture keeps its size: then they are those of the file. Pixels have none.
#guard ((fileOf (stored (fun x _ => .ofNat (16 + 73 * x)) (fun _ _ => 128) fun x _ => .ofNat (16 + 112 * x))).fromPlanes 4 4 true).map
    (fun s => ((List.range 4).map fun x => (s.levels.at x 0).2.2, s.shared.map fun c => (List.range 2).map fun x => (c.at x 0).2)) =
  some ([0, 85, 170, 255], some [1 / 2, 128])
#guard ((fileOf (.pixels (.make 4 4 fun _ _ => .solid 128 128 128))).fromPlanes 2 2 true).isNone

end Kotsubu.Spec.Loss.Examples
