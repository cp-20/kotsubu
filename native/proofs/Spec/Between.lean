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
  samples : Grid UInt8
  /-- Does it change smoothly where the picture has more pixels? -/
  smooth : Bool := true

/-- A picture in the size of the result: pixels, or brightness and colors in WebP's range.
    The latter come directly from the planes of a photo. -/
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
  /-- When each frame of an animation is over, in milliseconds after its start -/
  ends : List Nat := []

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

/-- The pixels of a photo, from the samples of its planes -/
def Photo.pixels (p : Photo) (b : Between) : Grid Light :=
  p.space.pixels ((p.w * b.n + 7) / 8) ((p.h * b.n + 7) / 8) <| (p.components.zip b.parts).map fun (c, part) =>
    { samples := part.samples.exact, smooth := part.smooth
      right := p.across * b.n / (c.across * part.n), down := p.down * b.n / (c.down * part.n) }

/-- Did a decoder read the planes of a photo as T.81 says? Each sample is a whole number
    next to the exact one. -/
def Photo.claims (p : Photo) (lossy : Bool) (b : Between) : Claims :=
  let parts := p.components.zip b.parts
  let sizes := [1, 2, 4, 8]
  [("a photo has samples for all of its planes", b.parts.length = p.components.length),
   ("a square has 1, 2, 4 or 8 samples in each direction",
    sizes.contains b.n && b.parts.all fun part => sizes.contains part.n),
   ("only lossy results leave out last bits, and only small ones",
    parts.all fun (c, part) => !part.coarse || (lossy && c.fine part.n)),
   ("each sample is right",
    parts.all fun (c, part) =>
      part.samples.both (fun s e => distance s.toNat e ≤ 1) (p.samples c part.n part.coarse)),
   ("each sample stands for whole pixels",
    parts.all fun (c, part) =>
      p.across * b.n % (c.across * part.n) = 0 && c.across * part.n ≤ p.across * b.n &&
      p.down * b.n % (c.down * part.n) = 0 && c.down * part.n ≤ p.down * b.n)]

/-- Is this the color of a pixel in such planes? A decoder rounds when it makes more samples
    for them, and again when it mixes colors with the brightness. Both together are at most
    1.5 levels, and the last rounding comes on top. Alpha is exact. -/
def Color.shows (c : Color) (p : Light) : Bool :=
  let off := 1.5 * p.a / 255
  c.stands p ⟨off, off, off, 0⟩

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
    Lanczos. Drawings look good with averages. Animations always have averages, or two
    points if there are more than 64 rows for each new one. A GIF file also has two points
    if its first screen has long runs of the same color, like those of screen recordings. -/
def Kernel.fits (k : Kernel) (source : Movie) (shown : List Picture) (rows : Nat) : Bool :=
  match source.steps with
  | [{ image := .photo _, .. }] => k = .lanczos
  | [_] => k ≠ .two
  | _ => k = if 64 * rows < source.h || (source.kind = .gif && shown.head?.any (hasRuns · 40)) then .two else .average

/-- One direction of a plane. In the plane of a color, a value stands for 2 × 2 pixels of
    the result, so the last ones can lie across an edge. A mirrored picture starts with the
    last pixels. -/
def planeAxis (color mirrored : Bool) (samples : Nat) (extent : Rat) (out : Nat) : Axis :=
  let per : Nat := if color then 2 else 1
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

/-- The same for a plane of a photo, which is in WebP's range afterwards. All sums keep at
    least 1 / 64 of a level between both directions, and their coefficients have 14 bits. So
    the last step changes from 1 / 2 to 0.52 at most. -/
def reducesPlane (r : Reduction) (color : Bool) (orientation : Nat) (samples small : Grid UInt8) : Bool :=
  let range (v : Rat) : Rat :=
    if color then clamp 0 255 (128 + (v - 128) * 224 / 255) else clamp 16 235 (16 + v * 219 / 255)
  small.both (fun s mean => distance s.toNat (range mean) ≤ 0.52) (turned orientation (r.means samples.exact))

/-- Are there enough samples for so many pixels? A photo without a reduction keeps all of
    its details. -/
def enough (n : Nat) (extent : Rat × Rat) (columns rows : Rat) : Bool :=
  n = 8 || (columns ≤ extent.1 && rows ≤ extent.2)

/-- Do all reduced pictures belong to what the file shows? -/
def reductionClaims (job : Job) (source : Movie) (outW outH : Nat) (b : Between) : Claims :=
  let decoded := "the frames have the pixels of the file"
  let detail := "there is at least one sample for each pixel"
  let kernel := "the kernel fits to the file"
  let weights := "the weights are those of the kernel"
  let mean := "the result has weighted means of the pixels"
  let o := source.orientation
  -- The size of the result before it gets turned
  let (columns, rows) := if o < 5 then (outW, outH) else (outH, outW)
  match source.steps, b.reduced with
  | [{ image := .photo p, .. }], [.planes y u v] =>
    -- Each plane of the file, how it was read and reduced, and what became of it
    let planes := ((p.components.zip b.parts).zip b.reductions).zip ([y, u, v].zip [false, true, true])
    let extent (c : Component) (part : Part) := p.extent c.across c.down part.n
    [("only lossy WebP files take the planes of a photo", job.format = .webp && job.lossy && b.frames.isEmpty),
     ("only brightness and colors are reduced on their own", p.space = .gray || p.space = .ycc),
     ("the planes have the right sizes", y.w = outW && y.h = outH &&
        [u, v].all fun c => c.w = (outW + 1) / 2 && c.h = (outH + 1) / 2),
     ("a gray photo has no colors", p.space != .gray || [u, v].all fun c => c.values.all (· = 128)),
     (detail, planes.all fun (((c, part), _), _, color) =>
        let per : Rat := if color then 2 else 1
        enough part.n (extent c part) (columns / per) (rows / per)),
     (kernel, b.reductions.all fun r => r.kernel.fits source [] rows),
     (weights, b.reductions.length = p.components.length && planes.all fun (((c, part), r), _, color) =>
        r.right (planeAxis color ([2, 3, 7, 8].contains o) part.samples.w (extent c part).1 columns)
          (planeAxis color ([3, 4, 6, 7].contains o) part.samples.h (extent c part).2 rows)),
     (mean, planes.all fun (((_, part), r), small, color) => reducesPlane r color o part.samples small)]
  | steps, reduced =>
    let photo := match steps with
      | [{ image := .photo p, .. }] => some p
      | _ => none
    let shown := if photo.isSome then b.frames else screens steps b.frames (.make source.w source.h fun _ _ => default)
    let extent := match photo with
      | some p => p.extent p.across p.down b.n
      | none => (source.w, source.h)
    let (w, h) := match photo with
      | some p => ((p.w * b.n + 7) / 8, (p.h * b.n + 7) / 8)
      | none => (source.w, source.h)
    let x : Axis := { samples := w, step := extent.1 / columns, pixels := columns }
    let y : Axis := { samples := h, step := extent.2 / rows, pixels := rows }
    [(decoded, b.frames.length = steps.length && (steps.zip b.frames).all fun (s, frame) => s.image.shows b frame),
     (detail, photo.isNone || (enough b.n extent columns rows && b.parts.all fun part => b.n ≤ part.n)),
     (kernel, b.reductions.all fun r => r.kernel.fits source shown rows),
     (weights, if extent = ((columns, rows) : Rat × Rat) then b.reductions.isEmpty else
        b.reductions.length = 1 && b.reductions.all (·.right x y)),
     (mean, reduced.length = shown.length && (shown.zip reduced).all fun (screen, small) =>
        match small with
        | .pixels p => p.w = outW && p.h = outH && reduces b.reductions.head? o screen p
        | .planes .. => false)]

end Kotsubu.Spec
