import Spec.Limits

/-! # From a source to smaller pictures

A result is right if there are pictures between both files which fit to each other. All of
them have whole numbers, like those in a program:

1. *frames*: the pixels of every picture in the source, as a decoder shows them. A photo
   has *samples* of its planes before that. The *screens* follow from the frames: what
   somebody sees after each step of an animation.
2. *reduced*: every screen in the size of the result, and the weights for that.
3. *targets*: for lossy results, the brightness and colors of these.

This file says when the first two belong to the source, and Results.lean when the result
belongs to the last two. Each condition is a claim with a name, so a test can say what is
wrong. Nobody has to believe in the pictures between: if any of them make all claims true,
the result is right. -/

namespace Kotsubu.Spec

abbrev Claims := List (String × Bool)

/-- How a program read one of the planes of a photo -/
structure Part where
  /-- It made n × n samples of each square. -/
  n : Nat := 8
  /-- It left out the scans which only add last bits. -/
  coarse : Bool := false
  /-- They are up to 255, or up to 4095 if the file has 12 bits for each of them. -/
  samples : Grid Nat
  /-- Does it change smoothly where the picture has more pixels? -/
  smooth : Bool := true

/-- A picture in the size of the result: pixels, or brightness and colors as the format of
    the result has them -/
inductive Reduced where
  | pixels (p : Picture)
  | planes (y u v : Grid UInt8)

structure Between where
  /-- Of a photo: a picture with n × n samples for each square, and its planes -/
  n : Nat := 8
  parts : List Part := []
  /-- Of lossy WebP pictures: do their colors change smoothly? -/
  smooth : Bool := true
  /-- The pixels of each picture in the file. There are none if the planes of a photo are
      reduced directly. -/
  frames : List Picture := []
  /-- The weights for smaller pictures. All screens have the same. There are none if the
      size stays the same, and one for each plane of a photo that is reduced directly. -/
  reductions : List Reduction := []
  reduced : List Reduced := []
  /-- Of a lossy animation that leaves small changes out: the pictures for which its screens stand.
      Without them, these are the reduced ones. -/
  shown : List Reduced := []
  /-- For each frame of a lossy result, the planes for which its levels stand -/
  targets : List (List (Grid UInt8)) := []

/- ---- What the file shows ---- -/

/-- The screen with a step that has these pixels -/
def Step.show (s : Step) (frame before : Picture) : Picture :=
  .make before.w before.h fun x y =>
    let behind := before.at x y
    if s.place.has x y then
      let pixel := frame.at (x - s.place.x) (y - s.place.y)
      if s.front then pixel.over behind else pixel
    else behind

/-- The screen when the time of a step is over -/
def Step.leave (s : Step) (before shown : Picture) : Picture :=
  match s.after with
  | .keep => shown
  | .clear => .make shown.w shown.h fun x y => if s.place.has x y then default else shown.at x y
  | .restore => before

/-- What somebody sees after each step -/
def screens : List Step → List Picture → (before : Picture) → List Picture
  | s :: steps, frame :: frames, before =>
    let shown := s.show frame before
    shown :: screens steps frames (s.leave before shown)
  | _, _, _ => []

/-- How many samples in a row, and how many rows, belong to the picture of a photo with
    n × n samples for each square. The last ones may only have a part of it. -/
def Photo.extent (p : Photo) (across down n : Nat) : Rat × Rat :=
  (p.w * across * n / (8 * p.across : Nat), p.h * down * n / (8 * p.down : Nat))

/-- The strength of the mean in each square that has nothing else. All samples of such a
    square are the same. -/
def Component.flat (c : Component) (n : Nat) (coarse : Bool) : Grid (Option Int) :=
  c.squares.map fun levels =>
    let strengths := c.strengths coarse levels
    if (List.range 64).all fun k => k = 0 || n ≤ k % 8 || n ≤ k / 8 || strengths[k]! = 0 then some strengths[0]! else none

/-- Did a decoder make these samples as T.81 says? Each one is a whole number next to the exact
    one, and the nearest one in a flat square. So where the exact one is whole, like that of
    everything that is as bright as possible, there is no other choice. Two flat squares side by side
    only have different samples if they have different levels. -/
def Photo.reads (p : Photo) (c : Component) (part : Part) : Bool :=
  let exact := p.samples c part.n part.coarse
  let squares := c.flat part.n part.coarse
  let flat : Grid (Option Int) := .make exact.w exact.h fun x y => squares.at (x / part.n) (y / part.n)
  part.samples.w = exact.w && part.samples.h = exact.h && part.samples.values.all (· < 2 ^ p.bits) &&
  everywhere exact.w exact.h (fun x y =>
    let error := distance (part.samples.at x y) (exact.at x y / p.unit)
    if (flat.at x y).isSome then error ≤ 0.501 else error < 1) &&
  part.samples.calm flat

/-- Did it read all planes of a photo? -/
def Photo.claims (p : Photo) (lossy : Bool) (b : Between) : Claims :=
  let parts := p.components.zip b.parts
  let sizes := [1, 2, 4, 8]
  [("a photo has samples for all of its planes", b.parts.length = p.components.length),
   ("a square has 1, 2, 4 or 8 samples in each direction",
    sizes.contains b.n && b.parts.all fun part => sizes.contains part.n),
   ("only lossy results leave out last bits, and only small ones",
    parts.all fun (c, part) => !part.coarse || (lossy && c.fine part.n)),
   ("each sample is right", parts.all fun (c, part) => p.reads c part),
   ("each sample stands for whole pixels",
    parts.all fun (c, part) =>
      p.across * b.n % (c.across * part.n) = 0 && c.across * part.n ≤ p.across * b.n &&
      p.down * b.n % (c.down * part.n) = 0 && c.down * part.n ≤ p.down * b.n)]

/-- The numbers for each pixel of a photo, one from each plane -/
def Photo.numbers (p : Photo) (b : Between) : Grid (List Rat) :=
  sampled ((p.w * b.n + 7) / 8) ((p.h * b.n + 7) / 8) <| (p.components.zip b.parts).map fun (c, part) =>
    { samples := part.samples.map fun (sample : Nat) => (sample : Rat), smooth := part.smooth
      right := p.across * b.n / (c.across * part.n), down := p.down * b.n / (c.down * part.n) }

/-- A decoder can use the mixtures as they are or round them to whole numbers. Equal inputs
    side by side give the same color unless there is a tie and both colors can come from
    whole numbers. Alpha is exact. -/
def Picture.develops (frame : Picture) (numbers : Grid (List Rat)) (alpha : Option (Grid UInt8)) (shade : List Rat → Shade) : Bool :=
  let alphaAt (x y : Nat) : UInt8 := match alpha with | some alpha => alpha.at x y | none => 255
  let whole (x : Rat) : List Rat := (near x).map fun (n : Int) => (n : Rat)
  let flat : Grid (Option (List Rat)) := .make frame.w frame.h fun x y =>
    if alphaAt x y = 0 then none else some (numbers.at x y)
  let checked : Grid (Bool × Option (UInt8 × UInt8 × UInt8)) := .make frame.w frame.h fun x y =>
    let (c, exact) := (frame.at x y, numbers.at x y)
    let options := choices (exact.map whole)
    let rounded := options.any fun taken => c.shows (shade taken)
    let right := c.a = alphaAt x y && (c.a = 0 || rounded || c.shows (shade exact))
    -- Give the same comparison value to all colors allowed by rounding a tie.
    (right, if options.length > 1 && rounded then none else some (c.r, c.g, c.b))
  (frame.w, frame.h) = (numbers.w, numbers.h) &&
  checked.values.all (·.1) && (checked.map (·.2)).calm flat

-- The second column is between two samples. With their mixture, its blue is 99.3. With the next whole
-- number, it's 99.8. So both 99 and 100 are right, but not one of them below the other.
#guard
  let shows (blue : List UInt8) : Bool :=
    let frame : Picture := .make 4 2 fun x y => ⟨98, if x = 0 then 98 else 97, [98, blue[y]!, 102, 104][x]!, 255⟩
    let u : Grid UInt8 := .make 2 1 fun x _ => if x = 0 then 128 else 131
    frame.develops (videoSamples (.make 4 2 fun _ _ => 100) u (.make 2 1 fun _ _ => 128) true) none videoShade
  shows [99, 99] && shows [100, 100] && !shows [99, 100] && !shows [98, 98] && !shows [101, 101]

/-- Are these the pixels of a picture? If a file has more than 8 bits for a number, it's the
    nearest level. -/
def Image.shows (b : Between) (image : Image) (frame : Picture) : Bool :=
  match image with
  | .pixels p => frame.both Color.same (p.map Light.color)
  | .video v => frame.develops (videoSamples v.y v.u v.v b.smooth) v.alpha videoShade
  | .photo p => frame.develops (p.numbers b) none p.shade

/- ---- The weights ---- -/

/-- Do neighbouring pixels often look the same? A program can't look at all of them, so
    these are 256 places which are spread over the picture. -/
def hasRuns (p : Picture) (percent : Nat) : Bool :=
  let last := p.w * p.h - 1
  let places := (List.range 256).map fun i => last * i / 256 + last / 256 * ((i * 159 + 73) % 256) / 256
  2 ≤ p.w * p.h && percent * 256 ≤ 100 * (places.filter fun i => p.values[i]!.same p.values[i + 1]!).length

/-- May the pictures of a file be reduced with this kernel? Photos keep more details with
    Lanczos. Drawings look good with averages, but only up to 64 rows for each new one.
    Animations always have averages, or two points if there are more rows. A GIF file also has
    two points if its first screen has long runs of the same color, like those of screen
    recordings. -/
def Kernel.fits (k : Kernel) (source : Movie) (shown : List Picture) (rows : Nat) : Bool :=
  let few := source.h ≤ 64 * rows
  match source.steps with
  | [{ image := .photo _, .. }] => k = .lanczos
  | [_] => k = .lanczos || (k = .average && few)
  | _ => k = if !few || (source.kind = .gif && shown.head?.any (hasRuns · 40)) then .two else .average

/-- One direction of a plane. In the plane of a color, a value often stands for 2 × 2 pixels
    of the result, so the last ones can lie across an edge. A mirrored picture starts with
    the last pixels. -/
def planeAxis (per : Nat) (mirrored : Bool) (samples : Nat) (extent : Rat) (out : Nat) : Axis :=
  let pixels := (out + per - 1) / per
  let step := per * extent / out
  { samples, step, pixels, first := if mirrored then extent - pixels * step else 0 }

/- ---- The reduced pictures ---- -/

/-- Is this a screen with the size of the result? Without a reduction, all pixels stay the
    same. Otherwise the weights are for blocks of pixels with these sides. In the end, the
    picture gets turned.

    Where only samples of one color count, an opaque one stays exactly the same. A translucent
    one can change a bit by rounding, but in the same way everywhere: for averages, this only
    depends on how much each row counts, whatever their order is. -/
def reduces (r : Option Reduction) (sides : Nat × Nat) (orientation : Nat) (screen small : Picture) : Bool :=
  match r with
  | none => small.both Color.same (turned orientation screen)
  | some r =>
    let means := r.means ((screen.map Color.light).blocks sides plainMean)
    let off := r.off sides screen
    let both : Grid (Light × Light) := .make means.w means.h fun x y => (means.at x y, off.at x y)
    let flat := r.flat ((screen.map fun c => if c.a = 0 then default else c).blocks sides oneValue)
    let rows := r.down.toArray.map fun w => if r.kernel = .lanczos then [] else
      ((w.values.filter (· ≠ 0)).map fun (n : Int) => (n : Rat) / w.sum).mergeSort
    let alike : Grid (Option (Color × List Rat)) := .make flat.w flat.h fun x y =>
      (flat.at x y).bind fun color => if color.a = 0 then none else some (color, rows[y]!)
    small.both (fun c (mean, off) => c.stands mean off) (turned orientation both) &&
    small.both (fun c color => color.all fun (color : Color) => color.a < 255 || c = color) (turned orientation flat) &&
    small.calm (turned orientation alike)

/-- The same for the brightness and colors of a video, if a program calculates them from an opaque
    screen at once. A color stands for 2 × 2 new pixels, and behind the edges the last ones go on.

    With whole pixels between, a value can be almost 1 from the exact one, because it's rounded
    twice. So this is enough here, too. Where all pixels have one color, it's the nearest value,
    but the numbers for this color can be rounded to 1 / 4 of a level before. What is flat stays
    flat. -/
def reducesToVideo (r : Option Reduction) (sides : Nat × Nat) (orientation : Nat) (screen : Picture) (y u v : Grid UInt8) : Bool :=
  let light := screen.map Color.light
  let means := turned orientation (match r with | some r => r.means (light.blocks sides plainMean) | none => light)
  -- Lanczos has negative weights, too, but nothing is brighter than white or darker than black.
  let means := means.map fun c => Light.solid (clamp 0 255 c.r) (clamp 0 255 c.g) (clamp 0 255 c.b)
  let flat := turned orientation (match r with | some r => r.flat (screen.blocks sides oneValue) | none => screen.map some)
  let right (per : Nat) (channel : Light → Rat) (plane : Grid UInt8) : Bool :=
    let group (x y : Nat) : List (Nat × Nat) := (List.range (per * per)).map fun i => (per * x + i % per, per * y + i / per)
    let one : Grid (Option Color) := .make plane.w plane.h fun x y =>
      let first := flat.nearest (per * x) (per * y)
      if (group x y).all fun (i, j) => flat.nearest i j == first then first else none
    (plane.w, plane.h) = ((means.w + per - 1) / per, (means.h + per - 1) / per) &&
    everywhere plane.w plane.h (fun x y =>
      let exact := total ((group x y).map fun (i, j) => channel (means.nearest i j)) / (per * per : Nat)
      let error := distance (plane.at x y).toNat exact
      if (one.at x y).isSome then error ≤ 0.63 else error < 1) &&
    plane.calm one
  screen.values.all (·.a = 255) && right 1 (·.ycc.video.y) y && right 2 (·.ycc.video.cb) u && right 2 (·.ycc.video.cr) v

/-- A plane of a photo, on a scale up to 255, and how many of its columns and rows belong to the
    picture. The last ones may only have a part of it. -/
structure Original where
  samples : Grid Rat
  extent : Rat × Rat

/-- The planes of brightness and colors in a file. Pictures have none if they need more than
    that: alpha, black for a printer, or something behind their edges. -/
def Movie.planes (m : Movie) (parts : List Part) : List Original :=
  match m.steps with
  | [{ image := .photo p, .. }] =>
    if p.space != .gray && p.space != .ycc then [] else
      (p.components.zip parts).zipIdx.map fun ((c, part), i) =>
        ⟨part.samples.map fun (sample : Nat) => p.level sample (i > 0), p.extent c.across c.down part.n⟩
  | [{ image := .video v, .. }] =>
    if v.alpha.isSome || (v.w, v.h) ≠ (m.w, m.h) then [] else
      [⟨v.y.exact, (v.w, v.h)⟩, ⟨v.u.exact, (v.w / 2, v.h / 2)⟩, ⟨v.v.exact, (v.w / 2, v.h / 2)⟩]
  | _ => []

/-- How many steps such a plane has for brightness, or for colors. JPEG uses all values of a
    byte, and WebP only a part of them. -/
def steps (k : Kind) (color : Bool) : Rat := if k != .webp then 255 else if color then 224 else 219

/-- A value of such a plane, in the range of the result. The brightness of WebP goes from 16
    on, and colors are around 128. -/
def ranged (source result : Kind) (color : Bool) (v : Rat) : Rat :=
  let start (k : Kind) : Rat := if color then 128 else if k = .webp then 16 else 0
  let same := start result + (v - start source) * steps result color / steps source color
  -- There is nothing brighter than white, or darker than black.
  if result = .webp && source != .webp && !color then clamp 16 235 same else clamp 0 255 same

/-- The same as `reduces` for a plane of a photo. Between both directions, the sums are
    rounded down to 1 / 64 of a level. The positive weights of a new value add up to 1.29 times
    their whole sum, or less. So the last step changes from 1 / 2 to 0.525 at most. What is
    flat stays flat. -/
def reducesPlane (r : Reduction) (range : Rat → Rat) (orientation : Nat) (samples : Grid Rat) (small : Grid UInt8) : Bool :=
  small.both (fun value mean => distance value.toNat (range mean) ≤ 0.525) (turned orientation (r.means samples)) &&
  small.calm (turned orientation (r.flat (samples.map some)))

/-- Are there enough samples for so many pixels? A photo without a reduction keeps all of
    its details. -/
def enough (n : Nat) (extent : Rat × Rat) (columns rows : Rat) : Bool :=
  n = 8 || (columns ≤ extent.1 && rows ≤ extent.2)

private def detail := "there is at least one sample for each pixel"
private def kernel := "the kernel fits to the file"
private def weights := "the weights are those of the kernel"
private def mean := "the result has weighted means of the pixels"

/-- Is this the picture of a photo or a still WebP file whose planes were reduced directly? -/
def planeClaims (job : Job) (source : Movie) (outW outH : Nat) (b : Between) (y u v : Grid UInt8) : Claims :=
  let o := source.orientation
  let (columns, rows) := if o < 5 then (outW, outH) else (outH, outW)
  -- Each plane of the file, how it was reduced, and what became of it: a value for each
  -- pixel, or for `per` × `per` of them
  let originals := source.planes b.parts
  let half := if job.halvesColors then 2 else 1
  let planes := (originals.zip b.reductions).zip ([y, u, v].zip [1, half, half]) |>.zipIdx
  [("only lossy WebP and JPEG files take the planes of a photo", job.lossy && job.format != .avif),
   ("only brightness and colors are reduced on their own", !originals.isEmpty),
   ("the planes have the right sizes", y.w = outW && y.h = outH &&
      [u, v].all fun c => c.w = (outW + half - 1) / half && c.h = (outH + half - 1) / half),
   ("a gray photo has no colors", originals.length = 3 || [u, v].all fun c => c.values.all (· = 128)),
   (detail, planes.all fun (((plane, _), _, per), i) =>
      enough ((b.parts[i]?.map (·.n)).getD 8) plane.extent (columns / per) (rows / per)),
   (kernel, b.reductions.all fun r => r.kernel.fits source [] rows),
   (weights, b.reductions.length = originals.length && planes.all fun (((plane, r), _, per), i) =>
      r.right (planeAxis per ([2, 3, 7, 8].contains o) plane.samples.w plane.extent.1 columns)
        (planeAxis per ([3, 4, 6, 7].contains o) plane.samples.h plane.extent.2 rows)
        (steps job.format.kind (i > 0) / steps source.kind (i > 0))),
   (mean, planes.all fun (((plane, r), small, _), i) =>
      reducesPlane r (ranged source.kind job.format.kind (i > 0)) o plane.samples small)]

/-- Do the reduced pictures come from the pixels of all frames? -/
def pixelClaims (job : Job) (source : Movie) (outW outH : Nat) (b : Between) : Claims :=
  let o := source.orientation
  -- The size of the result before it gets turned
  let (columns, rows) := if o < 5 then (outW, outH) else (outH, outW)
  let photo := match source.steps with
    | [{ image := .photo p, .. }] => some p
    | _ => none
  let shown := if photo.isSome then b.frames else screens source.steps b.frames (.make source.w source.h fun _ _ => default)
  let extent := match photo with
    | some p => p.extent p.across p.down b.n
    | none => (source.w, source.h)
  let (w, h) := match photo with
    | some p => ((p.w * b.n + 7) / 8, (p.h * b.n + 7) / 8)
    | none => (source.w, source.h)
  let sides := if b.reductions.any (·.kernel = .lanczos) then blockSides w h columns rows else (1, 1)
  let x : Axis := { samples := w, block := sides.1, step := extent.1 / columns, pixels := columns }
  let y : Axis := { samples := h, block := sides.2, step := extent.2 / rows, pixels := rows }
  [("the frames have the pixels of the file",
      b.frames.length = source.steps.length && (source.steps.zip b.frames).all fun (s, frame) => s.image.shows b frame),
   (detail, photo.isNone || (enough b.n extent columns rows && b.parts.all fun part => b.n ≤ part.n)),
   (kernel, b.reductions.all fun r => r.kernel.fits source shown rows),
   (weights, if extent = ((columns, rows) : Rat × Rat) then b.reductions.isEmpty else
      b.reductions.length = 1 && b.reductions.all (·.right x y)),
   ("only lossy WebP files have brightness and colors at once", (job.lossy && job.format = .webp) ||
      b.reduced.all fun small => match small with | .pixels _ => true | .planes .. => false),
   (mean, b.reduced.length = shown.length && (shown.zip b.reduced).all fun (screen, small) =>
      match small with
      | .pixels p => p.w = outW && p.h = outH && reduces b.reductions.head? sides o screen p
      | .planes y u v => y.w = outW && y.h = outH && reducesToVideo b.reductions.head? sides o screen y u v)]

/-- Do all reduced pictures belong to what the file shows? -/
def reductionClaims (job : Job) (source : Movie) (outW outH : Nat) (b : Between) : Claims :=
  match b.frames, b.reduced with
  | [], [.planes y u v] => planeClaims job source outW outH b y u v
  | _, _ => pixelClaims job source outW outH b

end Kotsubu.Spec
