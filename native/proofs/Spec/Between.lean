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

/-- The samples on a scale up to 255 -/
def Part.scaled (part : Part) (p : Photo) : Grid Rat := part.samples.map fun (sample : Nat) => sample * p.unit

/-- A picture in the size of the result: pixels, or brightness and colors as the format of
    the result has them. -/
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
    one, and the nearest one in a flat square. Two flat squares side by side only have different
    samples if they have different levels. -/
def Photo.reads (p : Photo) (c : Component) (part : Part) : Bool :=
  let exact := p.samples c part.n part.coarse
  let squares := c.flat part.n part.coarse
  let flat : Grid (Option Int) := .make exact.w exact.h fun x y => squares.at (x / part.n) (y / part.n)
  part.samples.w = exact.w && part.samples.h = exact.h && part.samples.values.all (· < 2 ^ p.bits) &&
  everywhere exact.w exact.h (fun x y =>
    distance (part.samples.at x y) (exact.at x y / p.unit) ≤ if (flat.at x y).isSome then 0.501 else 1) &&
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

/-- The pixels of a photo, from the samples of its planes, and how far a decoder may be off -/
def Photo.pixels (p : Photo) (b : Between) : Grid (Light × Rat) :=
  p.space.pixels ((p.w * b.n + 7) / 8) ((p.h * b.n + 7) / 8) p.unit <| (p.components.zip b.parts).map fun (c, part) =>
    { samples := part.scaled p, smooth := part.smooth
      right := p.across * b.n / (c.across * part.n), down := p.down * b.n / (c.down * part.n) }

/-- Is this the nearest pixel to a light that may be off by so much? Alpha is exact, and the
    colors get multiplied with it at the end. -/
def Color.shows (c : Color) (light : Light × Rat) : Bool :=
  let off := light.2 * light.1.a / 255
  c.stands light.1 ⟨off, off, off, 0⟩

/-- Are these the pixels of a picture? If a file has more than 8 bits for a number, it's the
    nearest level. -/
def Image.shows (b : Between) (image : Image) (frame : Picture) : Bool :=
  match image with
  | .pixels p => frame.both Color.same (p.map Light.color)
  | .video v => frame.both Color.shows (v.light b.smooth)
  | .photo p => frame.both Color.shows (p.pixels b)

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
    same. In the end, the picture gets turned. -/
def reduces (r : Option Reduction) (orientation : Nat) (screen small : Picture) : Bool :=
  match r with
  | none => small.both Color.same (turned orientation screen)
  | some r =>
    let means := r.means (screen.map Color.light)
    let off := r.off screen
    let both : Grid (Light × Light) := .make means.w means.h fun x y => (means.at x y, off.at x y)
    small.both (fun c (mean, off) => c.stands mean off) (turned orientation both)

/-- The 2 × 2 values which share a color. Behind the edges, the last ones go on. -/
def Grid.four [Inhabited α] (g : Grid α) (x y : Nat) : List α :=
  [(0, 0), (1, 0), (0, 1), (1, 1)].map fun (i, j) => g.nearest (2 * x + i) (2 * y + j)

/-- The same if there are only opaque pixels, and the result is a lossy WebP file. Then a program
    can go to brightness and colors at once, without whole numbers for red, green and blue.
    Each value is the nearest one, or almost: the calculation may add 0.15. What is flat stays
    flat. -/
def reducesOpaque (r : Option Reduction) (orientation : Nat) (screen : Picture) (y u v : Grid UInt8) : Bool :=
  let light : Grid Light := screen.map Color.light
  let means := turned orientation (match r with | some r => r.means light | none => light)
  let flat := turned orientation (match r with | some r => r.flat screen | none => screen.map some)
  let (w, h) := ((means.w + 1) / 2, (means.h + 1) / 2)
  let mixed : Grid Light := .make w h fun i j => Mean.mean ((means.four i j).map fun p => (p, 1 / 4))
  let same : Grid (Option Color) := .make w h fun i j =>
    if (flat.four i j).all (· == flat.at (2 * i) (2 * j)) then flat.at (2 * i) (2 * j) else none
  let right (plane : Grid UInt8) (channel : Ycc → Rat) (exact : Grid Light) (flat : Grid (Option Color)) : Bool :=
    plane.both (fun value p => distance value.toNat (channel p.ycc.video) ≤ 0.65) exact && plane.calm flat
  screen.values.all (·.a = 255) && right y (·.y) means flat && right u (·.cb) mixed same && right v (·.cr) mixed same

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
      (p.components.zip parts).map fun (c, part) => ⟨part.scaled p, p.extent c.across c.down part.n⟩
  | [{ image := .video v, .. }] =>
    if v.alpha.isSome || (v.w, v.h) ≠ (m.w, m.h) then [] else
      [⟨v.y.exact, (v.w, v.h)⟩, ⟨v.u.exact, (v.w / 2, v.h / 2)⟩, ⟨v.v.exact, (v.w / 2, v.h / 2)⟩]
  | _ => []

/-- A value of such a plane, in the range of the result. JPEG uses all values of a byte. WebP
    has 219 steps for brightness, from 16 on, and 224 for colors, around 128. -/
def ranged (source result : Kind) (color : Bool) (v : Rat) : Rat :=
  let steps (k : Kind) : Rat := if k != .webp then 255 else if color then 224 else 219
  let start (k : Kind) : Rat := if color then 128 else if k = .webp then 16 else 0
  let same := start result + (v - start source) * steps result / steps source
  -- There is nothing brighter than white, or darker than black.
  if result = .webp && source != .webp && !color then clamp 16 235 same else clamp 0 255 same

/-- The same as `reduces` for a plane of a photo. All sums keep at least 1 / 64 of a level
    between both directions, and their coefficients have 14 bits. So the last step changes
    from 1 / 2 to 0.52 at most. What is flat stays flat. -/
def reducesPlane (r : Reduction) (range : Rat → Rat) (orientation : Nat) (samples : Grid Rat) (small : Grid UInt8) : Bool :=
  small.both (fun value mean => distance value.toNat (range mean) ≤ 0.52) (turned orientation (r.means samples)) &&
  small.calm (turned orientation (r.flat samples))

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
   (weights, b.reductions.length = originals.length && planes.all fun (((plane, r), _, per), _) =>
      r.right (planeAxis per ([2, 3, 7, 8].contains o) plane.samples.w plane.extent.1 columns)
        (planeAxis per ([3, 4, 6, 7].contains o) plane.samples.h plane.extent.2 rows)),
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
  let x : Axis := { samples := w, step := extent.1 / columns, pixels := columns }
  let y : Axis := { samples := h, step := extent.2 / rows, pixels := rows }
  [("the frames have the pixels of the file",
      b.frames.length = source.steps.length && (source.steps.zip b.frames).all fun (s, frame) => s.image.shows b frame),
   (detail, photo.isNone || (enough b.n extent columns rows && b.parts.all fun part => b.n ≤ part.n)),
   (kernel, b.reductions.all fun r => r.kernel.fits source shown rows),
   (weights, if extent = ((columns, rows) : Rat × Rat) then b.reductions.isEmpty else
      b.reductions.length = 1 && b.reductions.all (·.right x y)),
   (mean, b.reduced.length = shown.length && (shown.zip b.reduced).all fun (screen, small) =>
      match small with
      | .pixels p => p.w = outW && p.h = outH && reduces b.reductions.head? o screen p
      | .planes y u v => job.lossy && job.format = .webp && y.w = outW && y.h = outH && reducesOpaque b.reductions.head? o screen y u v)]

/-- Do all reduced pictures belong to what the file shows? -/
def reductionClaims (job : Job) (source : Movie) (outW outH : Nat) (b : Between) : Claims :=
  match b.frames, b.reduced with
  | [], [.planes y u v] => planeClaims job source outW outH b y u v
  | _, _ => pixelClaims job source outW outH b

end Kotsubu.Spec
