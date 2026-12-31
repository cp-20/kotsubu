import Spec.Lossy

/-! # What is in a file

Every format has a reader. It turns the bytes of a valid file into a `Movie`, or
says what is wrong with them. A still picture is a movie with a single frame.

`Movie.sound` at the end says when a description is complete and fits together.
It's true for all files, or the definition of a format has a fault. The promise
in Contract.lean includes it, so such a fault can't make the promise weaker. -/

namespace Kotsubu.Spec

/- ---- JPEG ---- -/

/-- One of the planes of a JPEG picture -/
structure Component where
  /-- Its sampling factors. A component whose factors are half of the largest
      ones has half as many samples in each direction. -/
  across : Nat
  down : Nat
  /-- The steps of the 64 patterns, row by row -/
  steps : Array Nat
  /-- The 64 levels of each square with a part of the picture (T.81, A.2.2),
      row by row -/
  squares : Grid (Array Int)
  /-- In the same order as the steps: does the level of this pattern get its last
      bit from a scan of its own? Progressive files have such scans at the end
      (G.1.2.3, with Ss > 0, Ah = 1 and Al = 0). -/
  refined : Array Bool := .replicate 64 false

/-- What the planes of a JPEG picture mean -/
inductive Space where
  | gray | ycc | rgb
  /-- Four inks, or the amounts of light that they leave -/
  | cmyk (inverted : Bool)
  /-- The same, but the first three are stored like a color picture -/
  | ycck (inverted : Bool)
  deriving Repr, DecidableEq

structure Photo where
  w : Nat
  h : Nat
  /-- 8 or 12 for each sample -/
  bits : Nat := 8
  space : Space
  components : List Component
  /-- Is it a baseline file (SOF0), which every program can read? -/
  baseline : Bool := false
  progressive : Bool := false
  /-- All parts of the file with levels -/
  scans : Nat := 1

/-- Does a JPEG result have a single scan? Baseline files always do, and also others with few pixels: several scans would
    take more room than they save. A progressive file shows a coarse picture early, but a small one is there at once. -/
def oneScan (baseline : Bool) (quality w h : Nat) : Bool :=
  baseline || w * h ≤ if quality ≤ 80 then 128 * 128 else 100 * 100

/-- The distance between two whole samples, on a scale up to 255 -/
def Photo.unit (p : Photo) : Rat := 255 / (2 ^ p.bits - 1 : Nat)

def Photo.across (p : Photo) : Nat := (p.components.map (·.across)).foldl max 1
def Photo.down (p : Photo) : Nat := (p.components.map (·.down)).foldl max 1

/-- A lossy result may leave out the scans of a component which only add last
    bits, if its steps are small enough: the sum of their squares is at most 128.

    Without this bit, a level is one closer to zero, or the same. So the strength of a
    wave changes by at most a step. The patterns of T.81, A.3.3, are at right angles to each
    other, and the sum of the squares of each one is 1. So the squared changes of all 64
    samples have a sum of up to 128, too, and a mean of up to 2. That is before a decoder rounds
    them. A single sample can change by more, and so can the part of a square that is in the
    picture. With n × n samples for a square, only the n longest waves in each direction count. -/
def Component.fine (c : Component) (n : Nat) : Bool :=
  let waves := (List.range 64).filter fun k => k % 8 < n && k / 8 < n && c.refined[k]!
  (waves.map fun k => c.steps[k]! ^ 2).sum ≤ 2 * 64

def withoutLastBit (level : Int) : Int := 2 * level.tdiv 2

/-- The strengths of the 64 patterns in a square: levels times steps (T.81, A.3.4) -/
def Component.strengths (c : Component) (coarse : Bool) (levels : Array Int) : Array Int :=
  Array.ofFn fun k : Fin 64 =>
    (if coarse && c.refined[k.val]! then withoutLastBit levels[k.val]! else levels[k.val]!) * c.steps[k.val]!

/-- The samples of a component, from 0 to 255, with n × n for each square: 1, 2, 4
    or 8. For 8, this is T.81, A.3.3 and A.3.1: the sum of all patterns, shifted
    to the middle. What is outside of the range of samples becomes the nearest
    number in it. A decoder that needs fewer samples only uses the n longest waves
    in each direction, and takes their values in the middle of each sample. -/
def Photo.samples (p : Photo) (c : Component) (n : Nat) (coarse : Bool) : Grid Rat :=
  let most := 2 ^ p.bits - 1
  let middle : Rat := 2 ^ (p.bits - 1)
  let waves := Array.ofFn fun k : Fin n => Array.ofFn fun i : Fin n => wave k ((2 * i.val + 1) * (8 / n))
  let squares := c.squares.map fun levels =>
    let strengths := c.strengths coarse levels
    let rows := Array.ofFn fun v : Fin n => Array.ofFn fun x : Fin n =>
      total ((List.range n).map fun u => strengths[8 * v.val + u]! * waves[u]![x.val]!)
    Array.ofFn fun i : Fin (n * n) =>
      middle + total ((List.range n).map fun v => rows[v]![i % n]! * waves[v]![i / n]!)
  -- Only samples with a part of the picture count (A.1.1).
  let w := (p.w * c.across * n + 8 * p.across - 1) / (8 * p.across)
  let h := (p.h * c.down * n + 8 * p.down - 1) / (8 * p.down)
  .make w h fun x y => clamp 0 most (squares.at (x / n) (y / n))[n * (y % n) + x % n]! * 255 / most

/-- A sample on a scale up to 255. The difference of a `color` is 0 in the middle, which is
    2048 for 12 bits, and becomes 128. -/
def Photo.level (p : Photo) (sample : Rat) (color : Bool := false) : Rat :=
  if color then 128 + (sample - 2 ^ (p.bits - 1)) * p.unit else sample * p.unit

/-- The color of a pixel, from the sample of each component. If inks have 12 bits, each one
    becomes one of 256 levels before anything else. -/
def Photo.shade (p : Photo) (samples : List Rat) : Shade :=
  let level (sample : Rat) := near (p.level sample)
  let color (y cb cr : Rat) := (Ycc.mk (p.level y) (p.level cb true) (p.level cr true)).shade
  match p.space, samples with
  | .gray, [y] => ⟨level y, level y, level y⟩
  | .ycc, [y, cb, cr] => color y cb cr
  | .rgb, [r, g, b] => ⟨level r, level g, level b⟩
  | .cmyk inverted, [c, m, y, k] => printed inverted (level c) (level m) (level y) (level k)
  | .ycck inverted, [y, cb, cr, k] =>
    -- The first three make a color with whole numbers, before the black ink comes.
    let inks (levels : List Int) := levels.map fun level => 255 - level
    printed inverted (inks (color y cb cr).r) (inks (color y cb cr).g) (inks (color y cb cr).b) (level k)
  | _, _ => default

/-- A plane with a value for every pixel. If a component has fewer samples, each
    of them stands for `right` pixels in a row, and `down` in a column. -/
structure Plane where
  samples : Grid Rat
  right : Nat := 1
  down : Nat := 1
  smooth : Bool := false

/-- The numbers for each pixel, one from each plane. Between samples they are mixtures. -/
def sampled (w h : Nat) (planes : List Plane) : Grid (List Rat) :=
  .make w h fun x y => planes.map fun p => p.samples.sample p.right p.down p.smooth x y

/- ---- Lossy WebP ---- -/

/-- 16 × 16 samples of brightness, and 8 × 8 of each color. They have 24 squares of
    4 × 4: first 16 of brightness, then 4 of U, and then 4 of V, always row by row.
    All numbers in a square are row by row, too. -/
structure Macroblock where
  /-- The steps of its segment -/
  steps : Steps
  /-- How strong the filter for its edges is (RFC 6386, 9.6 and 15) -/
  smoothing : Nat
  /-- What the decoder expects for the samples of each square -/
  predictions : Array (Array Nat)
  /-- The 16 levels of each square -/
  levels : Array (Array Int)
  /-- The levels of the second transform. They stand for the first levels of the 16
      squares of brightness, which are 0 then. -/
  second : Option (Array Int)
  deriving Inhabited

/-- A key frame of VP8, with alpha from its own chunk -/
structure Video where
  w : Nat
  h : Nat
  /-- The decoded planes, after smoothing. The planes of colors have half the
      size, rounded up. -/
  y : Grid UInt8
  u : Grid UInt8
  v : Grid UInt8
  alpha : Option (Grid UInt8)
  /-- What the planes are made of. The last ones may be outside in part. -/
  macroblocks : Grid Macroblock
  /-- Does it use the simple filter, and how sharp is the filter (9.6)? -/
  simple : Bool
  sharpness : Nat

/-- The numbers for each pixel from planes whose colors have half the size -/
def videoSamples (y u v : Grid UInt8) (smooth : Bool) : Grid (List Rat) :=
  sampled y.w y.h [{ samples := y.exact }, { samples := u.exact, right := 2, down := 2, smooth },
    { samples := v.exact, right := 2, down := 2, smooth }]

/-- The color of such a pixel, in WebP's range -/
def videoShade : List Rat → Shade
  | [y, u, v] => (Ycc.mk y u v).full.shade
  | _ => default

/-- A pixel with less alpha -/
def Light.fade (p : Light) (a : Rat) : Light := ⟨p.r * a / 255, p.g * a / 255, p.b * a / 255, p.a * a / 255⟩

/- ---- All formats ---- -/

inductive Kind where
  | png | jpeg | gif | bmp | webp | tiff | avif | heic | svg
  deriving Repr, DecidableEq, Inhabited

/-- What Kotsubu calls it -/
def Kind.name : Kind → String
  | .png => "png"
  | .jpeg => "jpeg"
  | .gif => "gif"
  | .bmp => "bmp"
  | .webp => "webp"
  | .tiff => "tiff"
  | .avif => "avif"
  | .heic => "heic"
  | .svg => "svg"

/-- Its media type -/
def Kind.type (k : Kind) : String := "image/" ++ if k = .svg then "svg+xml" else k.name

/-- A picture as its file has it -/
inductive Image where
  /-- What each pixel looks like, exactly. Files can have more than 8 bits for a number. -/
  | pixels (p : Grid Light)
  | video (v : Video)
  | photo (p : Photo)

/-- What happens to the place of a frame when its time is over -/
inductive After where
  | keep
  /-- It becomes transparent. -/
  | clear
  /-- It becomes what it was before this frame. -/
  | restore
  deriving Repr, DecidableEq

/-- A frame, which changes a part of the screen -/
structure Step where
  place : Rect
  image : Image
  /-- Is it in front of what is there, or does it replace that? -/
  front : Bool := false
  after : After := .keep
  /-- In milliseconds -/
  time : Rat := 0

/-- Everything in a file that matters. The screen is transparent at first. -/
structure Movie where
  kind : Kind
  /-- Does the file say that it's an animation? It can have a single frame all the same.
      GIF files don't say anything about it. -/
  animated : Bool := false
  w : Nat
  h : Nat
  steps : List Step
  /-- How often it plays. None is for ever. -/
  plays : Option Nat := some 1
  /-- How to turn it, as in EXIF -/
  orientation : Nat := 1
  /-- An ICC profile -/
  profile : Option File := none
  /-- Does the file also have a picture that isn't in the steps? An animated PNG file
      can have one for programs that only show still pictures. -/
  cover : Bool := false

/-- Is this an ICC profile that a result can have? It describes red, green and blue (ICC.1, 7.2),
    has its table of tags (7.3), and isn't too large for a small picture. Nothing here looks at the
    tags themselves: see `saysSame` for what they mean. -/
def fitsProfile (profile : File) : Bool :=
  132 ≤ profile.size && profile.size ≤ 2 ^ 18 && (big profile 0 4).toOption = some profile.size &&
  hasAt profile 16 (ascii "RGB ") && hasAt profile 36 (ascii "acsp") &&
  (big profile 128 4).toOption.any (132 + 12 * · ≤ profile.size) &&
  -- Since version 4, zeros fill up the last four bytes.
  (profile.size % 4 = 0 || (byte profile 8).toOption.any (· < 4))

/- ---- Profiles that say the same as sRGB, or as a longer one ---- -/

/-- The light of a sample from 0 to 255 in sRGB, from 0 to 1 (IEC 61966-2-1) -/
def srgbLight (v : Nat) : Float :=
  let x := v.toFloat / 255
  if x ≤ 0.04045 then x / 12.92 else ((x + 0.055) / 1.055) ^ (2.4 : Float)

/-- X, Y and Z of red, green and blue in sRGB for the white D50, in 65536ths, and the amounts of red, green and blue
    in X, Y and Z, which is the inverse of it -/
def srgbPrimaries : List (List Float) := [[28578, 14581, 912], [25241, 46981, 6362], [9376, 3972, 46799]]
def srgbAmounts : List (List Float) :=
  [[3.13411215332385, -1.61739245955187, -0.49063340456472], [-0.978787296139183, 1.91627958642662, 0.033454714231382],
   [0.0719830443856949, -0.228985850247545, 1.4053851315845]]

/-- A number with a sign and 16 bits behind the point (s15Fixed16Number; ICC.1, 4.6) -/
def fixedAt (profile : File) (i : Nat) : Option Float := do
  let n ← (big profile i 4).toOption
  return (if n < 2 ^ 31 then n.toFloat else -(2 ^ 32 - n).toFloat) / 65536

/-- The light of all samples with a curve of a profile: a table with at least two numbers (curveType; ICC.1, 10.6), or a power
    with a straight part near black (parametricCurveType, forms 3 and 4; 10.18). No other curve is like the one of sRGB. -/
def curveLights (profile : File) (at' size : Nat) : Option (List Float) := do
  let limited (y : Float) : Float := if y < 0 then 0 else if y > 1 then 1 else y
  if size < 12 then none
  if hasAt profile at' (ascii "curv") then
    let n ← (big profile (at' + 8) 4).toOption
    if n < 2 || size < 12 + 2 * n then none
    (List.range 256).mapM fun v => do
      let place := v * (n - 1)
      let value (i : Nat) : Option Nat := (big profile (at' + 12 + 2 * i) 2).toOption
      let part := place % 255
      let a ← value (place / 255)
      let b ← if part = 0 then some a else value (place / 255 + 1)
      return (a * (255 - part) + b * part).toFloat / (255 * 65535)
  else if hasAt profile at' (ascii "para") then
    let form ← (big profile (at' + 8) 2).toOption
    if form ≠ 3 && form ≠ 4 || size < 12 + 4 * (if form = 3 then 5 else 7) then none
    let number (i : Nat) : Option Float := fixedAt profile (at' + 12 + 4 * i)
    let g ← number 0; let a ← number 1; let b ← number 2; let c ← number 3; let d ← number 4
    let e ← if form = 4 then number 5 else some 0
    let f ← if form = 4 then number 6 else some 0
    return (List.range 256).map fun v =>
      let x := v.toFloat / 255
      limited (if x ≥ d then (a * x + b) ^ g + e else c * x + f)
  else none

/-- Tags that say nothing about colors: texts, and facts about the device and its white -/
def harmlessTags : List String :=
  ["desc", "cprt", "wtpt", "bkpt", "chad", "chrm", "dmnd", "dmdd", "vued", "view", "lumi", "meas", "tech", "dscm", "meta", "ucmI"]

/-- What macOS writes about a screen, for its hardware and not for pictures, such as the table of the graphics card -/
def screenTags : List String := ["vcgt", "vcgp", "ndin", "mmod", "aarg", "aagg", "aabg", "flux"]

/-- The three primary colors of a profile, and the place and the size of the curve for each of them. A profile has these if no other tag could
    change colors, and if each tag is there once and inside of the file. -/
def primariesOf (profile : File) (harmless : List String) : Option (List (List Float) × List (Nat × Nat)) := do
  let version ← (byte profile 8).toOption
  let count ← (big profile 128 4).toOption
  let tags ← (List.range count).mapM fun i => do
    let place := 132 + 12 * i
    return ((← (big profile place 4).toOption), (← (big profile (place + 4) 4).toOption), (← (big profile (place + 8) 4).toOption))
  let name (text : String) : Nat := (ascii text).foldl (256 * · + ·) 0
  let find (text : String) : Option (Nat × Nat) := (tags.find? (·.1 = name text)).map (·.2)
  let channels := ["r", "g", "b"]
  let known := (channels.flatMap fun c => [c ++ "XYZ", c ++ "TRC"]) ++ harmless
  let colors ← channels.mapM fun c => do
    let (at', size) ← find (c ++ "XYZ")
    if size < 20 || !hasAt profile at' (ascii "XYZ ") then none
    [0, 1, 2].mapM fun i => fixedAt profile (at' + 8 + 4 * i)
  let curves ← channels.mapM fun c => find (c ++ "TRC")
  if (version = 2 || version = 4) && hasAt profile 20 (ascii "XYZ ") && ["mntr", "scnr", "spac"].any (hasAt profile 12 <| ascii ·) &&
      tags.all (fun (tag, at', size) => known.any (name · = tag) && at' + size ≤ profile.size) && (tags.map (·.1)).Nodup then
    some (colors, curves)
  else none

/-- Do all colors with 8 bits look the same with this profile as with sRGB? Only what it does counts, not its names: no
    channel of any color differs by more than one step of 255. The other two channels of a color
    add at least `least` and at most `most` to a channel. A result has no such profile, because pictures without one are sRGB. -/
def saysSrgb (profile : File) : Bool := Option.getD (do
  let (colors, curves) ← primariesOf profile harmlessTags
  let lights ← curves.mapM fun (at', size) => curveLights profile at' size
  -- How much more light of a channel each primary color has than in sRGB
  let more := srgbAmounts.map fun amounts => (colors.zip srgbPrimaries).map fun (color, wanted) =>
    (amounts.zip (color.zip wanted)).foldl (fun sum (a, x, y) => sum + a * (x - y / 65536)) 0
  return ((more.zip lights).zipIdx.all fun ((row, light), channel) =>
      let others := row.eraseIdx channel
      let least := others.foldl (fun sum x => sum + min x 0) 0
      let most := others.foldl (fun sum x => sum + max x 0) 0
      light.zipIdx.all fun (y, v) =>
        let y := y * (1 + row.getD channel 0)
        (v = 0 || y + least ≥ srgbLight (v - 1)) && (v = 255 || y + most ≤ srgbLight (v + 1)))) false

/-- Does a short profile say the same as this longer one, which often is full of facts about a screen? It has exactly the same primary colors. Each
    curve has the same bytes, or no sample gets more or less light than a quarter of the way to the next one in sRGB. The
    numbers of a profile are rounded, which adds up to a hundredth. -/
def saysSame (short long : File) : Bool := Option.getD (do
  let (colors, curves) ← primariesOf short harmlessTags
  let (wanted, others) ← primariesOf long (harmlessTags ++ screenTags)
  let same ← (curves.zip others).mapM fun ((at', size), (from', length)) => do
    if short.extract at' (at' + size) = long.extract from' (from' + length) then return true
    let lights := (← curveLights short at' size).zip (← curveLights long from' length)
    return lights.zipIdx.all fun ((x, y), v) =>
      (v = 0 || x - y ≤ 0.26 * (srgbLight v - srgbLight (v - 1))) && (v = 255 || y - x ≤ 0.26 * (srgbLight (v + 1) - srgbLight v))
  return short.size < 400 && colors == wanted && same.all id) false

/-- Has a result the profile that it needs, or a short one that says the same? -/
def keepsProfile : (found wanted : Option File) → Bool
  | none, none => true
  | some found, some wanted => found = wanted || saysSame found wanted
  | _, _ => false

theorem keepsProfile_none {found : Option File} (keeps : keepsProfile found none = true) : found = none := by
  cases found with
  | none => rfl
  | some _ => simp only [keepsProfile, Bool.false_eq_true] at keeps

/- ---- Complete descriptions ---- -/

/-- Is this an amount of light? Colors can't have more than alpha. -/
def Light.sound (p : Light) : Bool :=
  0 ≤ p.a && p.a ≤ 255 && [p.r, p.g, p.b].all fun x => 0 ≤ x && x ≤ p.a

/-- There is exactly one square for each part of the picture, and in every square a
    level for each pattern. A level has 11 bits with its sign, or 15 if samples have 12
    (F.1.1.4 and Table F.1). The steps of baseline files have 8 bits (Table B.4). T.81
    also wants this for other files with 8 bits per sample (B.2.4.1), but libjpeg writes
    larger steps for qualities below 24, and all decoders read them. -/
def Photo.sound (p : Photo) : Bool :=
  let sides (n size factor most : Nat) : Bool := n = (size * factor + 8 * most - 1) / (8 * most)
  1 ≤ p.w && 1 ≤ p.h && (p.bits = 8 || p.bits = 12) &&
  p.components.length = (match p.space with | .gray => 1 | .ycc | .rgb => 3 | .cmyk _ | .ycck _ => 4) &&
  p.components.all fun c =>
    1 ≤ c.across && c.across ≤ 4 && 1 ≤ c.down && c.down ≤ 4 && c.steps.size = 64 && c.refined.size = 64 &&
    c.steps.all (fun step => 1 ≤ step && step < 2 ^ (if p.baseline then 8 else 16)) &&
    sides c.squares.w p.w c.across p.across && sides c.squares.h p.h c.down p.down &&
    c.squares.values.all fun levels => levels.size = 64 && levels.all fun level => -2 ^ (p.bits + 2) ≤ level && level < 2 ^ (p.bits + 2)

/-- There is exactly one macroblock for each part of the picture, with a prediction
    for each sample and a level for each pattern. -/
def Macroblock.sound (m : Macroblock) : Bool :=
  let square (values : Array Int) : Bool := values.size = 16 && values.all fun level => level.natAbs < 2 ^ 12
  let s := m.steps
  [s.mean, s.waves, s.secondMean, s.secondWaves, s.colorMean, s.colorWaves].all (fun step => 1 ≤ step && step < 512) &&
  m.smoothing ≤ 63 &&
  m.predictions.size = 24 && m.predictions.all (fun values => values.size = 16 && values.all (· ≤ 255)) &&
  m.levels.size = 24 && m.levels.all square &&
  match m.second with
  | some levels => square levels && (m.levels.toList.take 16).all (·[0]! = 0)
  | none => true

def Video.sound (v : Video) : Bool :=
  let has (g : Grid UInt8) (w h : Nat) : Bool := g.w = w && g.h = h
  let blocks := v.macroblocks
  1 ≤ v.w && 1 ≤ v.h && has v.y v.w v.h && [v.u, v.v].all (has · ((v.w + 1) / 2) ((v.h + 1) / 2)) &&
  v.alpha.all (has · v.w v.h) && blocks.w = (v.w + 15) / 16 && blocks.h = (v.h + 15) / 16 &&
  blocks.values.all Macroblock.sound && v.sharpness ≤ 7

/-- The size of a picture -/
def Image.size : Image → Nat × Nat
  | .pixels p => (p.w, p.h)
  | .video v => (v.w, v.h)
  | .photo p => (p.w, p.h)

def Image.sound : Image → Bool
  | .pixels p => p.values.all Light.sound
  | .video v => v.sound
  | .photo p => p.sound

/-- Every picture lies inside of the screen, and has the size of its place. -/
def Movie.sound (m : Movie) : Bool :=
  1 ≤ m.w && 1 ≤ m.h && 1 ≤ m.steps.length && m.plays ≠ some 0 && 1 ≤ m.orientation && m.orientation ≤ 8 &&
  m.steps.all fun s =>
    1 ≤ s.place.w && 1 ≤ s.place.h && s.place.x + s.place.w ≤ m.w && s.place.y + s.place.h ≤ m.h &&
    s.image.size = (s.place.w, s.place.h) && 0 ≤ s.time && s.image.sound

end Kotsubu.Spec
