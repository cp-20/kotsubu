import Spec.Colors
import Spec.Lossy

/-! # When is a lossy picture right?

**Version 4, January 2027.** When this changes, the version gets a new number, and a line here says what has
changed and why.

- Version 4: the opacity of a still picture may move by up to 8 of 255 levels, between both ends (`mayBecome`). Then all rules have to hold for what one
  sees in front of every color (`grounds`). Before, each pixel had to keep its opacity. Soft shadows and smooth edges have many levels of it that nobody
  can tell apart, and they took up to half of a file. A result that keeps its opacity is right exactly if version 3.1 says so
  (`Image.same_alpha` in Results.lean).
- Version 3.1: on a screen of an animation, each pixel is compared with its own color or with the one that it shares, whichever is nearer
  (`shownPlanes`). Before, only a pixel that was equal to its source could count with its own color. So one that was 2 levels off could be
  refused at 5 times the limit, next to pixels that share a color, although nobody sees a difference. This is for no optimization: it removes such false
  alarms, and all limits stay the same. Some screens with a half-painted group change sides, in both directions.
- Version 3: the smaller planes of a source end at 0 and 255, because brightness beyond black and white is no part of the picture. And planes also
  count if the picture keeps its size. Mistakes that were planted are refused as often as before, only a picture that is 2 levels too bright, about
  as much as the limit, passes a little more often (43 instead of 44 of 58 WebP files are refused).
- Version 2: if the source is a JPEG file or a lossy WebP file and gets smaller, its planes may get smaller instead of its pixels
  (LossPlanes.lean). Version 1 only knew pixels. Our reader uses planes, so of 120 usual photos from JPEG files, 5 were wrong as WebP files of
  quality 90, and 12 as JPEG files, without a difference that we could see.

A lossy picture has errors. This file says how large they may be. It compares what a file shows with its
source at the same size, and knows nothing about the program that made the file. The brightness and the two
colors are compared in squares of 8 × 8 values:

1. The mean of a square stays right, up to the `allowance`: 3 levels at quality 80, and 2 at 90.
2. Its detail stays, except for what the usual rounding of JPEG files can lose, and 1.75 allowances.
3. The whole picture has a limit for the sum of all squared errors.

Often, 2 × 2 pixels share a color. There are two ways to choose it (`Way`), and each part of 16 × 16 pixels
may follow another one. A file is right if somebody can name a choice for which all rules hold. So `Choice`
is what a program has to find, and this file only checks it. Whoever finds it doesn't have to be trusted.

Each screen of an animation has to be right like a still picture (`rightScreen`). Only what one sees counts there, and not how it was cut
into frames.

Square roots are irrational. `root` rounds them down to 60 bits behind the point, like the cosines in Lossy.lean. -/

namespace Kotsubu.Spec.Loss

/- ---- Numbers ---- -/

/-- The largest whole number whose square is at most n -/
def natRoot (n : Nat) : Nat :=
  (List.range (n.log2 / 2 + 1)).foldr (init := 0) fun bit root =>
    if (root + 2 ^ bit) ^ 2 ≤ n then root + 2 ^ bit else root

/-- The largest multiple of 2^-60 whose square is at most x, and 0 if x is less than that -/
def root (x : Rat) : Rat := mkRat (natRoot (x * 2 ^ 120).floor.toNat) (2 ^ 60)

#guard [0, 1, 2, 3, 4, 99, 100, 101].map natRoot = [0, 1, 1, 1, 2, 9, 10, 10]
#guard root (9 / 4) = 3 / 2 && root (-1) = 0 && root 2 ^ 2 ≤ 2 && 2 < (root 2 + 1 / 2 ^ 60) ^ 2

/-- The sum of these values -/
def sum (values : Array Rat) : Rat := values.foldl (· + ·) 0

/-- How much of the light each color has (ITU-R BT.709) -/
def lightOf (r g b : Rat) : Rat := 0.2126 * r + 0.7152 * g + 0.0722 * b

/- ---- What a file shows ---- -/

/-- Blue and red compared to the brightness, as numbers around 128 -/
abbrev Tint := Rat × Rat

/-- The values for which a file stands: brightness for each pixel, and a color either for each pixel or for each
    2 × 2 of them. At the right and at the bottom, a group can have fewer pixels. -/
structure Values where
  y : Grid Rat
  shared : Bool
  tints : Grid Tint

/-- The mixture of colors that each pixel shows. If 2 × 2 pixels share one, a pixel takes 3 / 4 of the nearest color
    and 1 / 4 of the next one, in both directions. Behind the edge, the last one is repeated. -/
def mixed (w h : Nat) (tints : Grid Tint) : Grid Tint :=
  let blue := tints.map (·.1)
  let red := tints.map (·.2)
  .make w h fun x y => (blue.sample 2 2 true x y, red.sample 2 2 true x y)

def Values.each (v : Values) : Grid Tint := if v.shared then mixed v.y.w v.y.h v.tints else v.tints

/-- The exact color of each pixel on the screen. It's only cut off below 0 and above 255, and not rounded. -/
def Values.screen (v : Values) : Grid Light :=
  let each := v.each
  .make v.y.w v.y.h fun x y => let (cb, cr) := each.at x y; Ycc.light ⟨v.y.at x y, cb, cr⟩

/-- A sample of a JPEG file was cut off below 0 and above 255. So 255 may stand for each larger value, and 0 for each
    smaller one: the file can't tell. -/
def meant (jpeg : Bool) (sample value : Rat) : Bool :=
  sample = value || jpeg && (sample = 255 && 255 ≤ value || sample = 0 && value ≤ 0)

/-- May the samples of a file stand for these values? -/
def Values.means (file values : Values) (jpeg : Bool) : Bool :=
  file.shared = values.shared && file.y.both (meant jpeg) values.y &&
  file.tints.both (fun a b => meant jpeg a.1 b.1 && meant jpeg a.2 b.2) values.tints

/- ---- The source ---- -/

/-- One of the 16 parts of its color that a pixel gets from a group of 2 × 2, for each of them (`mixed`) -/
def partsAt (across down x y : Nat) : List (Nat × Nat) :=
  let near (n i : Nat) := (enlarged n 2 true i).map (·.1)
  match near across x, near down y with
  | [i, i'], [j, j'] => List.replicate 9 (i, j) ++ List.replicate 3 (i', j) ++ List.replicate 3 (i, j') ++ [(i', j')]
  | _, _ => []

/-- How to compare the colors of a part of the picture -/
inductive Way where
  /-- Each pixel with its own color -/
  | own
  /-- A shared color with the mean of its pixels -/
  | mean
  /-- A shared color with the stronger one of two means: that of the pixels, and that of their light. Then the
      brightness of each pixel makes up for it, so that the light of the source stays. -/
  | strong
  deriving Repr, DecidableEq, Inhabited

/-- Both means can be about as strong. Then one of these rules decides, for the whole picture. -/
inductive Tie where
  | stronger | mean | light
  deriving Repr, DecidableEq, Inhabited

/-- The square of the distance from gray -/
def strengthOf (t : Tint) : Rat := (t.1 - 128) ^ 2 + (t.2 - 128) ^ 2

/-- Do two distances differ by at most 2 levels? These are their squares. -/
def about (a b : Rat) : Bool :=
  let (low, high) := (min a b, max a b)
  let more := high - low - 4
  more ≤ 0 || more ^ 2 ≤ 16 * low

#guard about (10 ^ 2) (12 ^ 2) && about (12 ^ 2) (10 ^ 2) && !about (10 ^ 2) (12.1 ^ 2) && about 0 4 && !about 0 4.1

def Tie.choose (tie : Tie) (mean light : Tint) : Tint :=
  let stronger := if strengthOf light < strengthOf mean then mean else light
  if about (strengthOf mean) (strengthOf light) then
    match tie with | .stronger => stronger | .mean => mean | .light => light
  else stronger

/-- All that the source says about the values of a file -/
structure Reference where
  y : Grid Rat
  own : Grid Tint
  /-- How much one sees of each pixel, from 0 to 1 -/
  seen : Grid Rat
  mean : Grid Tint
  strong : Grid Tint
  /-- The brightness for `strong` -/
  lit : Grid Rat
  /-- The most that one sees of a shared color in any pixel. A pixel shows 9 / 16 of its own one, and that counts as all of it. -/
  part : Grid Rat

/-- A WebP file has brightness from 0 to 255 for 16 to 235, so it can go beyond black and white up to here. -/
def darkest : Rat := -16 * 255 / 219
def brightest : Rat := 239 * 255 / 219

/-- A source: red, green and blue of each pixel, and how much one sees of it, from 0 to 1. Pixels of a file have whole numbers from 0 to 255. If
    the planes of a file got smaller, these are fractions, and can go beyond both ends (LossPlanes.lean). -/
structure Source where
  levels : Grid (Rat × Rat × Rat)
  seen : Grid Rat
  /-- The mean color of each group of 2 × 2, if it isn't that of its pixels: planes of colors get smaller by themselves -/
  shared : Option (Grid Tint) := none

def sourceOf (p : Picture) : Source :=
  { levels := p.map fun c => (c.r.toNat, c.g.toNat, c.b.toNat), seen := p.map fun c => (c.a.toNat : Rat) / 255 }

def Source.reference (source : Source) (tie : Tie) : Reference :=
  let (w, h) := (source.levels.w, source.levels.h)
  let (across, down) := ((w + 1) / 2, (h + 1) / 2)
  let levels := source.levels
  let ycc : Grid Ycc := levels.map fun (r, g, b) => (Light.solid r g b).ycc
  let own := ycc.map fun c => (c.cb, c.cr)
  let seen := source.seen
  -- What each pixel shows of its groups
  let shares : Array ((Nat × Nat) × Rat) := (Array.range (w * h)).flatMap fun i =>
    let o := seen.at (i % w) (i / w)
    if o = 0 then #[] else
      let parts := partsAt across down (i % w) (i / w)
      (parts.eraseDups.map fun group => (group, o * min 1 ((parts.count group : Rat) / 9))).toArray
  let part : Grid Rat :=
    let most := shares.foldl (init := Array.replicate (across * down) (0 : Rat)) fun all ((i, j), share) =>
      all.modify (j * across + i) (max share)
    .make across down fun i j => most.getD (j * across + i) 0
  let means : Grid (Tint × Tint) := .make across down fun i j =>
    -- The pixels of the group, or all in the 4 × 4 around it, if some of these show more of its color
    let around (far : Nat) := (List.range' (2 * j - far) (2 * j + 2 + far - (2 * j - far))).flatMap fun y =>
      (List.range' (2 * i - far) (2 * i + 2 + far - (2 * i - far))).filterMap fun x =>
        if x < w && y < h && seen.at x y ≠ 0 then some (levels.at x y, seen.at x y) else none
    let group := around 0
    let most := group.foldl (fun m p => max m p.2) 0
    let pixels := if group.isEmpty || most < part.at i j then around 1 else group
    let all := total (pixels.map (·.2))
    if all = 0 then ((128, 128), (128, 128)) else
      let mean (f : Rat → Rat) (g : Rat → Rat) : Tint :=
        let of (channel : Rat × Rat × Rat → Rat) := g (total (pixels.map fun (p, o) => o * f (channel p)) / all)
        let c := (Light.solid (of (·.1)) (of (·.2.1)) (of (·.2.2))).ycc
        (c.cb, c.cr)
      (match source.shared with | some shared => shared.at i j | none => mean id id, mean (· ^ 2) root)
  let strong := means.map fun (mean, light) => tie.choose mean light
  let each := mixed w h strong
  let lit : Grid Rat := .make w h fun x y =>
    let (R, G, B) := levels.at x y
    let (cb, cr) := each.at x y
    let r := 1.402 * (cr - 128)
    let b := 1.772 * (cb - 128)
    let g := -(0.299 * r + 0.114 * b) / 0.587
    let m := lightOf r g b
    clamp darkest brightest (root (lightOf (R ^ 2) (G ^ 2) (B ^ 2) + m ^ 2 - lightOf (r ^ 2) (g ^ 2) (b ^ 2)) - m)
  { y := ycc.map (·.y), own, seen, mean := means.map (·.1), strong, lit, part }

def referenceOf (source : Picture) (tie : Tie) : Reference := (sourceOf source).reference tie

/- ---- Squares ---- -/

/-- Both sides of a plane: what the source wants there, what the file has, and how much each value counts -/
structure Plane where
  color : Bool
  want : Grid Rat
  got : Grid Rat
  seen : Grid Rat
  /-- Squared errors that a value has besides its own one (`shownPlanes`) -/
  uneven : Grid Rat := .make 0 0 fun _ _ => 0

/-- What the errors of a square say: do rules 1 and 2 hold? And both sides of rule 3 for this square. -/
structure Verdict where
  mean : Bool
  detail : Bool
  lost : Rat
  allowed : Rat

/-- How strong the 64 waves are in a square of 8 × 8 values (T.81, A.3.3) -/
def wavesOf (values : Array Rat) : Array Rat := cosines.map fun pattern => sum (pattern.zipWith (· * ·) values)

/-- The square whose first value is in column x and row y. Behind the edge of the picture, an error may be anything that
    makes the square right: `behind` says what. There, the last row and column of the source go on.

    Rounding to a multiple of a step moves a wave by half a step at most, and never by more than its strength if it
    vanishes. This is free (`rounding`), but not for the mean.

    Rule 2 is about lost ≤ (8 + k √m)², where m values are in the picture and k is 1.75 allowances - 1. For a whole
    square, these are 1.75 allowances for each value. Without the root, it's the same as below. -/
def Plane.square (p : Plane) (quality x y : Nat) (behind : Array Rat) : Verdict :=
  let inside (i : Nat) : Bool := x + i % 8 < p.want.w && y + i / 8 < p.want.h
  let place := Array.range 64
  let seen := place.map fun i => p.seen.nearest (x + i % 8) (y + i / 8)
  let errors := place.map fun i =>
    if inside i then seen[i]! * (p.got.at (x + i % 8) (y + i / 8) - p.want.at (x + i % 8) (y + i / 8)) else behind.getD i 0
  let a := allowance quality
  let wanted := wavesOf (place.map fun i => seen[i]! * (p.want.nearest (x + i % 8) (y + i / 8) - 128))
  let steps := standardSteps quality p.color
  let rounding := place.map fun k => if k = 0 then 0 else min (distance wanted[k]! 0) (steps[k]! / 2)
  let values := place.filter inside
  let uneven := sum (values.map fun i => p.uneven.at (x + i % 8) (y + i / 8))
  let lost := sum ((wavesOf errors).zipWith (fun d l => max 0 (distance d 0 - l) ^ 2) rounding) + uneven
  let m : Rat := values.size
  let k := 7 / 4 * a - 1
  let more := lost - 64 - k ^ 2 * m
  let n := sum (values.map fun i => seen[i]! ^ 2)
  let v := sum (rounding.map (· ^ 2))
  { mean := distance (sum errors) 0 ≤ 64 * a
    detail := more ≤ 0 || more ^ 2 ≤ 256 * k ^ 2 * m
    lost := sum (values.map fun i => errors[i]! ^ 2) + uneven
    allowed := v + 2 * a * root (v * n) + a ^ 2 * n }

/- ---- The whole picture ---- -/

/-- What somebody has to find, so that one sees that a file is right -/
structure Choice where
  /-- For each part of 16 × 16 pixels -/
  ways : Grid Way
  tie : Tie := .stronger
  /-- What the samples of a JPEG file stand for, if some of them were cut off. Otherwise, these are its own values. -/
  meant : Option Values := none
  /-- Other values that show the same screen -/
  taken : Option Values := none
  /-- The errors behind the edge of the picture, for the square of plane 0, 1 or 2 which begins in this column and row. `rightFor` says what
      the planes after these are. -/
  behind : Nat → Nat → Nat → Array Rat := fun _ _ _ => #[]

/-- What all white pixels of the source have in common, if they are stored brighter than 255. Nobody sees it, so it's no error.
    `low` is the same for black ones below 0. -/
def common (r : Reference) (y : Grid Rat) (low : Bool) : Rat :=
  let beyond := (r.y.values.zip (y.values.zip r.seen.values)).filterMap fun (want, got, seen) =>
    if seen = 0 then none else if low then (if want = 0 then some (max 0 (-got)) else none)
    else if want = 255 then some (max 0 (got - 255)) else none
  beyond.foldl min (beyond.getD 0 0)

/-- The three planes for a way: brightness, blue and red -/
def planesFor (r : Reference) (v : Values) (way : Way) : List Plane :=
  let (white, black) := (common r v.y false, common r v.y true)
  let bright := match way with | .strong => r.lit | _ => r.y
  let want : Grid Rat := .make bright.w bright.h fun i j =>
    let (value, first) := (bright.at i j, r.y.at i j)
    if first = 255 && 255 ≤ value then max value (255 + white) else if first = 0 && value ≤ 0 then min value (-black) else value
  let (wanted, got, seen) := match way with
    | .own => (r.own, v.each, r.seen)
    | .mean => (r.mean, v.tints, r.part)
    | .strong => (r.strong, v.tints, r.part)
  [{ color := false, want, got := v.y, seen := r.seen }, { color := true, want := wanted.map (·.1), got := got.map (·.1), seen },
   { color := true, want := wanted.map (·.2), got := got.map (·.2), seen }]

/-- Do all rules hold for a picture of this size, if each part of it follows its way? -/
def holds (w h quality : Nat) (planes : Way → List Plane) (choice : Choice) : Bool :=
  let across := (w + 15) / 16
  let parts := List.range (across * ((h + 15) / 16))
  let wayOf (part : Nat) : Way := choice.ways.at (part % across) (part / across)
  let all := (parts.map wayOf).eraseDups.map fun way => (way, planes way)
  let verdicts : List (Nat × Verdict) := parts.flatMap fun part =>
    let (column, row) := (part % across, part / across)
    ((all.lookup (wayOf part)).getD []).zipIdx.flatMap fun (plane, i) =>
      -- A shared color has one square for the 16 × 16 pixels, and all others have four.
      let side := if plane.want.w = w && plane.want.h = h then 2 else 1
      (List.range (side * side)).filterMap fun k =>
        let (x, y) := (8 * (side * column + k % side), 8 * (side * row + k / side))
        if x < plane.want.w && y < plane.want.h then some (i, plane.square quality x y (choice.behind i x y)) else none
  verdicts.all (fun (_, v) => v.mean && v.detail) &&
  (List.range 3).all fun i =>
    let plane := verdicts.filter (·.1 = i)
    total (plane.map (·.2.lost)) ≤ total (plane.map (·.2.allowed))

/- ---- Another opacity ---- -/

/-- May a pixel with this opacity get another one? Nothing and everything stay as they are. -/
def mayBecome (before now : Rat) : Bool :=
  now = before || 0 < before && before < 255 && 0 < now && now < 255 && distance now before ≤ 8

/-- What can be behind a picture: the eight colors whose red, green and blue are 0 or 255.

    These are enough for every color. In front of g, one sees o · c + (1 - o) · g of a pixel, with c for its color and o for its opacity.
    So each error is a constant and a multiple of g, and for a mean of some grounds, it's the same mean of their errors. The
    limits don't depend on the ground. All three rules say that something convex isn't more than such a limit: the distance of a sum from 0, the squares
    of what is left of each wave, and the sum of all squares. For a mean, something convex is at most the largest one of its
    parts. And each color is a mean of these eight. -/
def grounds : List Ycc := (List.range 8).map fun i =>
  (Light.solid (255 * (i % 2 : Nat)) (255 * (i / 2 % 2 : Nat)) (255 * (i / 4 : Nat))).ycc

/-- How much more one sees of a picture than of its source, from -1 to 1 -/
structure Change where
  /-- For each pixel -/
  each : Grid Rat
  /-- The mean for each 2 × 2 pixels, for a color that they share -/
  shared : Grid Rat
  /-- How different these pixels are: the mean square of the distance from their mean. So two that move apart can't hide each other. -/
  uneven : Grid Rat

def changeOf (before now : Grid Rat) : Change :=
  let (w, h) := (before.w, before.h)
  let each : Grid Rat := .make w h fun x y => now.at x y - before.at x y
  let groups : Grid (Rat × Rat) := .make ((w + 1) / 2) ((h + 1) / 2) fun i j =>
    let pixels := (List.range 4).filterMap fun k =>
      let (x, y) := (2 * i + k % 2, 2 * j + k / 2)
      if x < w && y < h then some (each.at x y) else none
    let mean := total pixels / pixels.length
    (mean, total (pixels.map fun d => (d - mean) ^ 2) / pixels.length)
  { each, shared := groups.map (·.1), uneven := groups.map (·.2) }

/-- The same plane in front of this ground. What one sees there is off by o · (got - want) + (o' - o) · (got - ground), if the opacity o becomes o'.
    The errors of a plane count with o. So this is the same as a value that is farther off by the second part, divided by o. -/
def Plane.on (p : Plane) (change uneven : Grid Rat) (ground : Rat) : Plane :=
  { p with
    got := .make p.got.w p.got.h fun x y =>
      let (v, o) := (p.got.at x y, p.seen.at x y)
      if o = 0 then v else v + change.at x y / o * (v - ground)
    uneven := .make p.got.w p.got.h fun x y => p.uneven.at x y + uneven.at x y * (p.got.at x y - ground) ^ 2 }

/-- The planes for this way in front of this ground -/
def Change.on (c : Change) (ground : Ycc) (way : Way) (planes : List Plane) : List Plane :=
  (planes.zip [ground.y, ground.cb, ground.cr]).map fun (p, g) =>
    if p.color && way ≠ .own then p.on c.shared c.uneven g else p.on c.each (.make 0 0 fun _ _ => 0) g

/-- **Is a file with these values right for this source?** It is, if there is a choice for which this is true. `now` is the opacity of
    each pixel in the file, from 0 to 1, if that isn't the one of the source. Then the rules have to hold in front of each ground, with the same ways.
    Behind the edge of the picture, each ground has its own errors: `behind` has those of ground n for the planes 3 n, 3 n + 1 and 3 n + 2. -/
def rightFor (source : Source) (quality : Nat) (file : Values) (jpeg : Bool) (choice : Choice) (now : Option (Grid Rat) := none) : Bool :=
  let (w, h) := (source.levels.w, source.levels.h)
  let r := source.reference choice.tie
  let meant := choice.meant.getD file
  let taken := choice.taken.getD meant
  let sizes (v : Values) : Bool := (v.y.w, v.y.h) = (w, h) &&
    (v.tints.w, v.tints.h) = if v.shared then ((w + 1) / 2, (h + 1) / 2) else (w, h)
  sizes file && sizes meant && sizes taken && file.means meant jpeg &&
  taken.screen.both (fun a b => a = b) meant.screen &&
  (taken.shared || choice.ways.values.all (· = .own)) &&
  match now with
  | none => holds w h quality (planesFor r taken) choice
  | some now =>
    let change := changeOf source.seen now
    grounds.zipIdx.all fun (ground, n) =>
      holds w h quality (fun way => change.on ground way (planesFor r taken way)) { choice with behind := fun plane => choice.behind (3 * n + plane) }

def right (source : Picture) (quality : Nat) (file : Values) (jpeg : Bool) (choice : Choice) (now : Option (Grid Rat) := none) : Bool :=
  rightFor (sourceOf source) quality file jpeg choice now

/- ---- A screen of an animation ---- -/

/-- The three planes for a screen whose pixels have these colors. The reference is what a still picture shows that is made in
    this way. But some frames have losses and others don't, so a pixel can also show its own color. Each one is compared with the
    nearer of both, by the sum of the three squared differences. A pixel that is equal to its source has no error.

    So own and shared colors may take turns from place to place, because a frame can paint only a part of the screen again. **On fine stripes of
    different colors, one can sometimes see the rectangle that was painted again**, and this definition doesn't refuse it. That was already so for
    pixels that are equal to the source. Still pictures don't get this freedom: `right` compares all of a part with a single way.

    If 2 × 2 pixels share a color, they have one error together, as in a still picture: the mean of their errors, weighted by opacity. For this mean, all
    four count with the same kind of color: their own ones or the shared one, whichever is nearer for the whole group. If each pixel chose
    alone here, nobody would notice that only a half of a group was painted again: one half is exactly right, and the other half still shows
    a shared color, which was only right for both together. A still picture has the same error in all pixels of a group. Here, they can differ. So in
    rules 2 and 3, a group counts with the root mean square of the errors of its pixels, each from the nearer color, if that is more than its
    own error. `uneven` is the difference of both squares. So exact pixels can't hide the error of another one. -/
def shownPlanes (r : Reference) (source : Picture) (screen : Grid Light) (way : Way) : List Plane :=
  let (w, h) := (source.w, source.h)
  let shown := screen.map Light.ycc
  let bright (want got : Grid Rat) : Plane := { color := false, want, got, seen := r.seen }
  let colors (one : (Tint → Rat) → Plane) : List Plane := [one (·.1), one (·.2)]
  let shared (light : Grid Rat) (tints : Grid Tint) : List Plane :=
    let still := (Values.screen { y := light, shared := true, tints }).map Light.ycc
    -- How far each pixel is from its own color, and from the shared one
    let far : Grid (Rat × Rat) := .make w h fun x y =>
      let (now, want, tint) := (shown.at x y, still.at x y, r.own.at x y)
      ((now.y - r.y.at x y) ^ 2 + (now.cb - tint.1) ^ 2 + (now.cr - tint.2) ^ 2, (now.y - want.y) ^ 2 + (now.cb - want.cb) ^ 2 + (now.cr - want.cr) ^ 2)
    let nearer (far : Rat × Rat) : Bool := far.1 ≤ far.2
    bright (still.map (·.y)) (.make w h fun x y =>
      if nearer (far.at x y) then (still.at x y).y + ((shown.at x y).y - r.y.at x y) else (shown.at x y).y) ::
    colors fun channel =>
      let value (c : Ycc) : Rat := channel (c.cb, c.cr)
      -- For each group: its reference, its error, and what its pixels have besides
      let groups : Grid (Rat × Rat × Rat) := .make tints.w tints.h fun i j =>
        let pixels := (List.range 4).filterMap fun k =>
          let (x, y) := (2 * i + k % 2, 2 * j + k / 2)
          if x < w && y < h && r.seen.at x y ≠ 0 then some (r.seen.at x y, value (still.at x y), value (shown.at x y), channel (r.own.at x y), far.at x y) else none
        let all := total (pixels.map (·.1))
        if all = 0 then (128, 0, 0) else
        let want := total (pixels.map fun (o, want, _) => o * want) / all
        let together := nearer (total (pixels.map fun (o, _, _, _, far) => o * far.1), total (pixels.map fun (o, _, _, _, far) => o * far.2))
        let error := total (pixels.map fun (o, want, got, own, _) => o * (got - if together then own else want)) / all
        let squares := total (pixels.map fun (o, want, got, own, far) => o * (got - if nearer far then own else want) ^ 2) / all
        (want, error, (r.part.at i j) ^ 2 * max 0 (squares - error ^ 2))
      { color := true, want := groups.map (·.1), got := groups.map fun (want, error, _) => want + error, seen := r.part
        uneven := groups.map (·.2.2) }
  match way with
  | .own => bright r.y (shown.map (·.y)) :: colors fun channel =>
      { color := true, want := r.own.map channel, got := shown.map fun c => channel (c.cb, c.cr), seen := r.seen }
  | .mean => shared r.y r.mean
  | .strong => shared r.lit r.strong

/-- What somebody has to find, so that one sees that a screen of an animation is right -/
inductive ScreenChoice where
  /-- A still picture that shows exactly the same, and is right -/
  | still (values : Values) (choice : Choice)
  /-- A way to compare what each pixel shows. Only its ways, its tie and the errors behind the edge count. -/
  | shown (choice : Choice)

/-- **Is a screen with these colors right for this source?** It is, if there is a choice for which this is true. The colors go
    from 0 to 255, whatever the opacity is. How the file was cut into frames doesn't matter. -/
def rightScreen (source : Picture) (quality : Nat) (screen : Grid Light) : ScreenChoice → Bool
  | .still values choice => (screen.w, screen.h) = (source.w, source.h) && right source quality values false choice &&
    let still := values.screen
    everywhere screen.w screen.h fun x y => (source.at x y).a = 0 || still.at x y = screen.at x y
  | .shown choice => (screen.w, screen.h) = (source.w, source.h) &&
    holds source.w source.h quality (shownPlanes (referenceOf source choice.tie) source screen) choice

end Kotsubu.Spec.Loss
