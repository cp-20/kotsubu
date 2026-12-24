import Spec.Pieces

/-! # What Kotsubu promises

`Right` at the end is the whole promise of `convert()`, for every input and all
options: an error always has a reason, and a result is right. It only speaks of
the input, the options and the result, and of what the formats say about both
files.

A result is right if there are pictures between both files which fit to each
other. All of them have whole numbers, like those in the program:

1. *frames*: the pixels of every picture in the source, as a decoder shows them.
   A photo has *samples* of its planes before that. The *screens* follow from the
   frames: what somebody sees after each step of an animation.
2. *reduced*: every screen in the size of the result.
3. *targets*: for lossy results, the brightness and colors of these.

`claims` lists what has to be true for them. Each claim has a name, so a test
can say what is wrong with a result. Nobody has to believe in the pictures
between: if any of them make all claims true, the result is right. -/

namespace Kotsubu.Spec

abbrev Claims := List (String × Bool)

/- ---- Jobs ---- -/

inductive Format where
  | webp | jpeg | baseline | png | avif
  deriving Repr, DecidableEq

/-- What `convert()` gets -/
structure Job where
  file : File
  width : Option Nat := none
  height : Option Nat := none
  format : Format := .webp
  quality : Nat := 90
  /-- Does it use the lite entry of the package, which can't write AVIF? -/
  lite : Bool := false

/-- What it gives back -/
structure Result where
  file : File
  format : String
  contentType : String
  w : Nat
  h : Nat
  frames : Nat

/-- Are the options allowed? -/
def Job.valid (job : Job) : Bool :=
  [job.width, job.height].all (fun side => side.all fun n => 1 ≤ n && n ≤ 8192) && 1 ≤ job.quality && job.quality ≤ 100

/-- Does the result have a format with losses? -/
def Job.lossy (job : Job) : Bool :=
  match job.format with
  | .webp => job.quality < 100
  | .jpeg | .baseline => true
  | .png | .avif => false

/-- The first bytes of a file, and what the result says about its format -/
def Format.fits (f : Format) (r : Result) : Bool :=
  match f with
  | .webp => hasAt r.file 0 (ascii "RIFF") && hasAt r.file 8 (ascii "WEBP") &&
    r.format == "webp" && r.contentType == "image/webp"
  | .jpeg | .baseline => hasAt r.file 0 [0xff, 0xd8, 0xff] && r.format == "jpeg" && r.contentType == "image/jpeg"
  | .png => hasAt r.file 0 [0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a] && r.format == "png" && r.contentType == "image/png"
  | .avif => hasAt r.file 4 (ascii "ftyp") && r.format == "avif" && r.contentType == "image/avif"

/- ---- The pictures between ---- -/

/-- How a program read one of the planes of a photo -/
structure Part where
  /-- It made n × n samples of each square. -/
  n : Nat := 8
  /-- It left out the scans which only add last bits. -/
  coarse : Bool := false
  samples : Grid UInt8
  /-- Does it change smoothly where the picture has more pixels? -/
  smooth : Bool := true

/-- A picture in the size of the result: pixels, or brightness and colors in
    WebP's range. The latter come directly from the planes of a photo. -/
inductive Reduced where
  | pixels (p : Picture)
  | planes (y u v : Grid UInt8)

structure Between where
  /-- Of a photo: a picture with n × n samples for each square, and its planes -/
  n : Nat := 8
  parts : List Part := []
  /-- Of lossy WebP pictures: do their colors change smoothly? -/
  smooth : Bool := true
  /-- The pixels of each picture in the file. There are none if the planes of a photo
      are reduced directly. -/
  frames : List Picture := []
  kernel : Kernel := .lanczos
  reduced : List Reduced := []
  /-- For each frame of a lossy result, the planes for which its levels stand -/
  targets : List (List (Grid UInt8)) := []
  /-- When each frame of an animation is over, in whole milliseconds after its start -/
  ends : List Int := []

/- ---- 1. What the file shows ---- -/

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

/-- How many samples in a row, and how many rows, belong to the picture of a
    photo with n × n samples for each square. The last ones may only have a part
    of it. -/
def Photo.extent (p : Photo) (across down n : Nat) : Rat × Rat :=
  (p.w * across * n / (8 * p.across : Nat), p.h * down * n / (8 * p.down : Nat))

/-- The pixels of a photo, from the samples of its planes -/
def Photo.pixels (p : Photo) (b : Between) : Grid Light :=
  p.space.pixels ((p.w * b.n + 7) / 8) ((p.h * b.n + 7) / 8) <| (p.components.zip b.parts).map fun (c, part) =>
    { samples := part.samples.exact, smooth := part.smooth
      right := p.across * b.n / (c.across * part.n), down := p.down * b.n / (c.down * part.n) }

/-- Did a decoder read the planes of a photo as T.81 says? Each sample is a whole
    number next to the exact one. -/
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

/-- Are these the pixels of a picture? Alpha is exact, except if the file has more
    than 8 bits for it. Then a program has to choose one of the two nearest levels,
    and the same goes for colors. The colors of planes may differ by 2 levels: a
    decoder rounds when it makes more samples for them, and again when it mixes
    them with the brightness. -/
def Image.shows (b : Between) (image : Image) (frame : Picture) : Bool :=
  let one : Rat := 255 / 256
  match image with
  | .pixels p rounded => frame.both (if rounded then Color.stands one one else Color.stands 0 0) p
  | .video v => frame.both (Color.stands 0 2) (v.light b.smooth)
  | .photo p => frame.both (Color.stands 0 2) (p.pixels b)

/- ---- 2. The size of the result ---- -/

/-- Do neighbouring pixels often have the same color? A program can't look at all of
    them, so these are 256 places which are spread over the picture. -/
def hasRuns (p : Picture) (percent : Nat) : Bool :=
  let last := p.w * p.h - 1
  let places := (List.range 256).map fun i => last * i / 256 + last / 256 * ((i * 159 + 73) % 256) / 256
  2 ≤ p.w * p.h && percent * 256 ≤ 100 * (places.filter fun at' => p.values[at']! = p.values[at' + 1]!).length

/-- May a file be reduced with this kernel? Photos keep more details with Lanczos.
    Drawings look good with averages. An animation with long runs of the same color
    in its first screen takes two points, and so does every animation if there are
    more than 64 rows for each new one. -/
def Kernel.fits (k : Kernel) (source : Movie) (shown : List Picture) (rows : Nat) : Bool :=
  match source.steps with
  | [{ image := .photo _, .. }] => k = .lanczos
  | [_] => k ≠ .two
  | _ => k = .average || (k = .two && (64 * rows < source.h || shown.head?.any (hasRuns · 40)))

/-- Is this the reduced picture of a screen? The picture covers w × h samples of
    the screen, and gets turned. Without a reduction, all pixels stay the same.
    Otherwise they are weighted means. -/
def reduces (k : Kernel) (w h : Rat) (orientation : Nat) (screen small : Picture) : Bool :=
  let (columns, rows) := if orientation < 5 then (small.w, small.h) else (small.h, small.w)
  if w = columns ∧ h = rows then small.both Color.same (turned orientation screen) else
    let x : Axis := { samples := screen.w, step := w / columns, pixels := columns }
    let y : Axis := { samples := screen.h, step := h / rows, pixels := rows }
    let light := screen.map Color.light
    let translucent := screen.values.any (·.a != 255)
    let sums := reduce k x y light
    let of (channel : Light → Rat) := slack k x y (light.map channel)
    let (r, g, b, a) := (of (·.r), of (·.g), of (·.b), of (·.a))
    let limits : Grid (Light × Light) := .make columns rows fun i j =>
      (sums.at i j, ⟨r.at i j, g.at i j, b.at i j, a.at i j⟩)
    small.both (fun c (sum, slack) => c.reduced (if translucent && k != .lanczos then 0.51 else 0) sum slack)
      (turned orientation limits)

/-- The same for a plane of a photo, in WebP's range. In the plane of a color,
    a value stands for 2 × 2 pixels of the result, so the last ones can lie
    across an edge. A mirrored picture starts with the last sample, of which it
    may only have a part. -/
def reducesPlane (color : Bool) (w h : Rat) (orientation outW outH : Nat) (samples small : Grid UInt8) : Bool :=
  let samples := turned orientation samples.exact
  let (w, h) := if orientation < 5 then (w, h) else (h, w)
  let per : Nat := if color then 2 else 1
  let axis (n : Nat) (extent : Rat) (mirrored : Bool) (out : Nat) : Axis :=
    { samples := n, first := if mirrored then n - extent else 0, step := per * extent / out, pixels := (out + per - 1) / per }
  let x := axis samples.w w ([2, 3, 6, 7].contains orientation) outW
  let y := axis samples.h h ([3, 4, 7, 8].contains orientation) outH
  let range (v : Rat) : Rat :=
    if color then clamp 0 255 (128 + (v - 128) * 224 / 255) else clamp 16 235 (16 + v * 219 / 255)
  let limits := slack .lanczos x y samples
  small.both (fun s (e, change) => distance s.toNat (range e) ≤ 0.52 + change)
    (.make x.pixels y.pixels fun i j => ((reduce .lanczos x y samples).at i j, limits.at i j))

/-- Are there enough samples for so many pixels? A photo without a reduction keeps
    all of its details. -/
def enough (n : Nat) (extent : Rat × Rat) (columns rows : Rat) : Bool :=
  n = 8 || (columns ≤ extent.1 && rows ≤ extent.2)

/-- Do all reduced pictures belong to what the file shows? -/
def reductionClaims (job : Job) (source : Movie) (outW outH : Nat) (b : Between) : Claims :=
  let mean := "the result has weighted means of the pixels"
  let detail := "there is at least one sample for each pixel"
  let decoded := "the frames have the pixels of the file"
  let kernel := "the kernel fits to the file"
  let (columns, rows) := if source.orientation < 5 then (outW, outH) else (outH, outW)
  match source.steps, b.reduced with
  | [{ image := .photo p, .. }], [.planes y u v] =>
    let plane (i : Nat) (small : Grid UInt8) : Bool :=
      match p.components[i]?, b.parts[i]? with
      | some c, some part => reducesPlane (i > 0) (p.extent c.across c.down part.n).1 (p.extent c.across c.down part.n).2
          source.orientation outW outH part.samples small
      | _, _ => p.space = .gray && i > 0 && small.values.all (· = 128)
    [("only lossy WebP files take the planes of a photo", job.format = .webp && job.lossy && b.frames.isEmpty),
     ("only brightness and colors are reduced on their own", p.space = .gray || p.space = .ycc),
     ("the planes have the right sizes", y.w = outW && y.h = outH &&
        [u, v].all fun c => c.w = (outW + 1) / 2 && c.h = (outH + 1) / 2),
     (detail, (p.components.zip b.parts).zipIdx.all fun ((c, part), i) =>
        let per : Rat := if i > 0 then 2 else 1
        enough part.n (p.extent c.across c.down part.n) (columns / per) (rows / per)),
     (kernel, b.kernel.fits source [] rows),
     (mean, plane 0 y && plane 1 u && plane 2 v)]
  | steps, reduced =>
    let shown := match steps with
      | [{ image := .photo _, .. }] => b.frames
      | _ => screens steps b.frames (.make source.w source.h fun _ _ => default)
    let extent := match steps with
      | [{ image := .photo p, .. }] => p.extent p.across p.down b.n
      | _ => ((source.w, source.h) : Rat × Rat)
    [(decoded, b.frames.length = steps.length && (steps.zip b.frames).all fun (s, frame) => s.image.shows b frame),
     (detail, match steps with
      | [{ image := .photo _, .. }] => enough b.n extent columns rows && b.parts.all fun part => b.n ≤ part.n
      | _ => true),
     (kernel, extent = ((columns, rows) : Rat × Rat) || b.kernel.fits source shown rows),
     (mean, reduced.length = shown.length && (shown.zip reduced).all fun (screen, small) =>
        match small with
        | .pixels p => p.w = outW && p.h = outH && reduces b.kernel extent.1 extent.2 source.orientation screen p
        | .planes .. => false)]

/- ---- 3. The result ---- -/

/-- A color that a lossy file has to keep, and how far rounding may have moved it
    before it becomes brightness and colors -/
structure Wanted where
  color : Light
  off : Rat := 0

/-- What a lossy WebP file has to keep of every pixel, in whole macroblocks of
    16 × 16. Behind the edges, the last row and column go on. Nobody sees the
    color of a transparent pixel, so it gets the mean color of the visible ones
    in its square of 8 × 8 pixels, or else of 16 × 16. That takes few bits, and
    doesn't change visible ones, which share the planes of colors with it. There
    is nothing to keep in a macroblock without any visible pixel. -/
def seen (p : Picture) : Grid (Option Wanted) :=
  let w := (p.w + 15) / 16 * 16
  let h := (p.h + 15) / 16 * 16
  let whole : Grid Color := .make w h p.nearest
  let color (c : Color) : Light := .solid c.r.toNat c.g.toNat c.b.toNat
  let mean (side : Nat) : Grid (Option Wanted) := .make (w / side) (h / side) fun x y =>
    let visible := (List.range (side * side)).filterMap fun i =>
      let c := whole.at (side * x + i % side) (side * y + i / side)
      if c.a = 0 then none else some (color c)
    if visible.isEmpty then none else
      some { color := Mean.mean (visible.map fun c => (c, 1 / (visible.length : Nat))), off := 1 / 2 }
  let small := mean 8
  let large := mean 16
  .make w h fun x y =>
    let c := whole.at x y
    if c.a = 0 then (small.at (x / 8) (y / 8)).or (large.at (x / 16) (y / 16)) else some { color := color c }

/-- An exact plane of these pixels, with one value for each `per` × `per` of them, and
    how far that may be off -/
def planeOf (pixels : Grid (Option Wanted)) (per : Nat) (channel : Light → Rat) : Grid (Option (Rat × Rat)) :=
  .make (pixels.w / per) (pixels.h / per) fun x y =>
    let parts := (List.range (per * per)).filterMap fun i => pixels.at (per * x + i % per) (per * y + i / per)
    let mean (of : Wanted → Rat) := total (parts.map of) / parts.length
    if parts.isEmpty then none else some (mean (channel ·.color), mean (·.off))

/-- Is a plane the exact one, up to rounding? The colors have coefficients with 15 or
    16 bits, which changes the last step from 1 / 2 to 0.52 at most. -/
def stands (plane : Grid UInt8) (exact : Grid (Option (Rat × Rat))) (more : Rat := 0) : Bool :=
  plane.both (fun v e => e.all fun (x, off) => distance v.toNat x ≤ 0.52 + off + more) exact

/-- Are all levels of a square right for this plane of the source? -/
def levelsRight (precision : Precision) (planes : List (Grid UInt8)) (piece : Piece) : Bool :=
  match planes[piece.plane]? with
  | some plane => piece.right precision fun x y => (plane.at x y).toNat
  | none => false

/-- Whole macroblocks of planes that a photo became -/
def wholePlanes (y u v : Grid UInt8) : List (Grid UInt8) :=
  let columns := (y.w + 15) / 16
  let rows := (y.h + 15) / 16
  [.make (16 * columns) (16 * rows) y.nearest, .make (8 * columns) (8 * rows) u.nearest, .make (8 * columns) (8 * rows) v.nearest]

/-- A macroblock without anything to keep: its colors are the mean of its neighbours,
    and it has no patterns. -/
def Macroblock.empty (m : Macroblock) : Bool :=
  m.plain && m.levels.all (·.all (· = 0)) && m.second.all (·.all (· = 0))

/-- Lossy WebP: are alpha, planes, levels, steps and smoothing right? -/
def Video.claims (v : Video) (quality : Nat) (want : Reduced) (targets : List (Grid UInt8)) : Claims :=
  let blocks := (List.range v.macroblocks.h).flatMap fun row => (List.range v.macroblocks.w).map fun column =>
    (v.macroblocks.at column row, column, row)
  let every (right : Macroblock → Bool) : Bool := blocks.all fun (m, _) => right m
  let pixels : Grid (Option Wanted) := match want with
    | .pixels p => seen p
    | .planes .. => .make 0 0 fun _ _ => none
  let hidden (column row : Nat) : Bool := match want with
    | .pixels _ => (pixels.at (16 * column) (16 * row)).isNone
    | .planes .. => false
  (match want with
  | .pixels p =>
    let exact := [planeOf pixels 1 (·.ycc.video.y), planeOf pixels 2 (·.ycc.video.cb), planeOf pixels 2 (·.ycc.video.cr)]
    [("a lossy result keeps alpha", v.w = p.w && v.h = p.h && match v.alpha with
        | some alpha => p.both (fun (c : Color) a => c.a = a) alpha
        | none => p.values.all (·.a = 255)),
     ("its planes stand for the pixels",
        targets.length = 3 && (targets.zip exact).all fun (plane, e) => stands plane e)]
  | .planes y u v' =>
    [("a photo has no alpha", v.w = y.w && v.h = y.h && v.alpha.isNone),
     ("its planes are the reduced ones",
        targets.length = 3 && (targets.zip (wholePlanes y u v')).all fun (a, b) => a.both (· == ·) b)] : Claims) ++
  ([("only lower qualities have losses", quality < 100),
   ("each level is right", blocks.all fun (m, column, row) =>
      if hidden column row then m.empty else (m.pieces column row).all (levelsRight webpPrecision targets)),
   ("the steps are those of the quality", every (·.steps = stepsOf quality)),
   ("the edges are smoothed as usual for these steps",
      !v.simple && v.sharpness = 0 && every (·.smoothing = filterOf quality))] : Claims)

/-- JPEG has no alpha, so the picture is in front of white. Below quality 90, its
    colors have half the size. A square at an edge can have samples outside of the
    picture. There the last column goes on, and also the last row of a plane. If only
    one row is left for the last samples of a color, it counts twice. -/
def Photo.holds (p : Photo) (job : Job) (want : Picture) (targets : List (Grid UInt8)) : Claims :=
  let per := if job.quality < 90 then 2 else 1
  let plane (per : Nat) (channel : Ycc → Rat) : Grid (Option (Rat × Rat)) :=
    let columns := (want.w + 8 * per - 1) / (8 * per) * (8 * per)
    let rows := (want.h + per - 1) / per * per
    let pixels : Grid (Option Wanted) := .make columns rows fun x y =>
      let c := want.nearest x y
      some { color := c.light.over (.solid 255 255 255), off := if c.a = 255 then 0 else 1 / 2 }
    let exact := planeOf pixels per (channel ·.ycc)
    .make exact.w ((exact.h + 7) / 8 * 8) exact.nearest
  let exact := [plane 1 (·.y), plane per (·.cb), plane per (·.cr)]
  [("a photo has the right size and kind", p.w = want.w && p.h = want.h && p.bits = 8 && p.space = .ycc &&
      if job.format = .baseline then p.baseline else p.progressive),
   ("its colors have the right size", p.components.map (fun c => (c.across, c.down)) = [(per, per), (1, 1), (1, 1)]),
   -- Colors of half the size are means of values that were rounded before.
   ("its planes stand for the pixels", targets.length = 3 && (targets.zip exact).zipIdx.all fun ((plane, e), i) =>
      stands plane e (if i > 0 && per = 2 then 1 / 2 else 0)),
   ("each level is right", p.pieces.all (levelsRight jpegPrecision targets)),
   ("the steps are those of the quality", p.components.map (·.steps) =
      [jpegSteps job.quality false, jpegSteps job.quality true, jpegSteps job.quality true])]

/-- A part of a picture -/
def cut (p : Picture) (r : Rect) : Picture := .make r.w r.h fun x y => p.at (r.x + x) (r.y + y)

/-- Does this step of a result change its screen so that it stands for the next
    picture? What the step doesn't change stands for the last one, which is the
    same there. All the rest is in the file, exactly or as well as the quality
    allows. -/
def Step.claims (s : Step) (job : Job) (last : Picture) (want : Reduced) (targets : List (Grid UInt8)) : Claims :=
  let same := "what stays on the screen doesn't change in the source"
  let exact := "a lossless result has exactly the reduced pixels"
  let around (p : Picture) : Bool := everywhere p.w p.h fun x y => s.place.has x y || (last.at x y).same (p.at x y)
  (("a frame stays where it is", s.after = .keep)) ::
  match s.image, want with
  | .pixels p rounded, .pixels all =>
    let want := cut all s.place
    let kept (x y : Nat) : Bool := s.front && (p.at x y).a = 0
    [(same, around all && everywhere want.w want.h fun x y =>
        !kept x y || (last.at (s.place.x + x) (s.place.y + y)).same (want.at x y)),
     (exact, !rounded && p.w = want.w && p.h = want.h && everywhere want.w want.h fun x y =>
        kept x y || (p.at x y = (want.at x y).light && (!s.front || (p.at x y).a = 255)))]
  | .pixels p rounded, .planes y u v =>
    [("a lossless result has the colors of the planes", !rounded &&
        p.both (fun shown exact => shown.a = 255 && shown.near 2 exact) (videoLight y.exact u.exact v.exact false))]
  | .video v, .pixels all => (same, around all && !s.front) :: v.claims job.quality (.pixels (cut all s.place)) targets
  | .video v, .planes .. => v.claims job.quality want targets
  | .photo p, .pixels all => p.holds job all targets
  | .photo _, .planes .. => [("a photo has pixels", false)]

/-- The same for all steps -/
def stepClaims (job : Job) : List Step → List Reduced → List (List (Grid UInt8)) → Picture → Claims
  | [], [], _, _ => []
  | s :: steps, want :: wants, targets, last =>
    s.claims job last want (targets.headD []) ++
      stepClaims job steps wants targets.tail (match want with | .pixels p => p | .planes .. => last)
  | _, _, _, _ => [("the result has all frames", false)]

/- ---- Everything else in a file ---- -/

/-- The exact times when the steps of an animation are over -/
def ends (steps : List Step) : List Rat :=
  (steps.foldl (fun (sum, all) s => (sum + s.time, (sum + s.time) :: all)) ((0 : Rat), [])).2.reverse

/-- An ICC profile that describes red, green and blue (ICC.1, 7.2), and isn't too
    large for a small result -/
def usable (profile : File) : Bool :=
  let version := (profile.get! 8).toNat
  132 ≤ profile.size && profile.size ≤ 256 * 1024 && (big profile 0 4).toOption == some profile.size &&
  hasAt profile 16 (ascii "RGB ") && hasAt profile 36 (ascii "acsp") && (version < 4 || profile.size % 4 = 0)

def fileClaims (job : Job) (source target : Movie) (b : Between) (r : Result) : Claims :=
  let (w, h) := if source.orientation < 5 then (source.w, source.h) else (source.h, source.w)
  let moving := source.steps.length > 1
  -- How long the frames last with these ends. Files have 24 bits for that.
  let times : List Int := (b.ends.zip (0 :: b.ends)).map fun (stop, start) => min (2 ^ 24 - 1) (stop - start)
  -- An APNG file has 16 bits for a time and its unit, so long times are multiples of
  -- 10 ms, 100 ms or 1 s. The nearest one is half of that away.
  let half (time : Int) : Rat := if time < 2 ^ 16 then 0 else if time ≤ 655350 then 5 else if time ≤ 6553500 then 50 else 500
  [("the format is the one that was asked for", job.format.fits r),
   ("the size is right", (r.w, r.h) = fitted w h job.width job.height),
   ("the file has this size and number of frames",
    target.w = r.w && target.h = r.h && target.steps.length = r.frames && r.frames = source.steps.length),
   ("the picture isn't turned any more", target.orientation = 1),
   ("a still picture fills everything", moving || target.steps.all fun s => s.place = ⟨0, 0, r.w, r.h⟩),
   -- So the errors of rounding don't add up.
   ("each frame ends at the nearest millisecond", !moving || (b.ends.length = source.steps.length &&
      (b.ends.zip (ends source.steps)).all fun (n, exact) => distance n exact ≤ 0.501)),
   ("each frame has its time", !moving || (target.steps.zip times).all fun (s, time) =>
      match job.format with
      | .png => distance s.time time ≤ half time
      | .avif => s.time = max 1 time
      | _ => s.time = time),
   ("it plays as often", !moving || target.plays = match source.plays with
      | none => none
      | some n => some (if job.format = .webp then min n (2 ^ 16 - 1) else min n (2 ^ 31 - 1))),
   ("it keeps the color profile", target.profile = source.profile.filter fun p =>
      usable p && job.format != .avif && !(moving && job.format = .png)),
   ("an animation has at most 12 MiB", !moving || r.file.size ≤ 12 * 2 ^ 20)]

/- ---- The promise ---- -/

/-- All that has to be true for a result. These definitions don't say how AVIF files
    code their pixels, so there are only the claims about the file. -/
def claims (job : Job) (source target : Movie) (b : Between) (r : Result) : Claims :=
  [("the description of the source is complete", source.sound), ("that of the result is complete", target.sound)] ++
  fileClaims job source target b r ++
  if job.format = .avif then [] else
    (match source.steps with
      | [{ image := .photo p, .. }] => p.claims job.lossy b
      | _ => []) ++
    reductionClaims job source r.w r.h b ++
    stepClaims job target.steps b.reduced b.targets (.make r.w r.h fun _ _ => default)

/-- A right result. It's a valid file with the stated format, size and number of
    frames, and all claims are true for the picture in the source. If the source is
    damaged, a program may show something else, and only the form of the result
    matters. If it's of a kind that Kotsubu doesn't read, there is no right
    result. -/
def Correct (read : File → Read Movie) (job : Job) (r : Result) : Prop :=
  ∃ target, read r.file = .ok target ∧
  match read job.file with
  | .ok source => ∃ b, ∀ claim ∈ claims job source target b r, claim.2 = true
  | .error (.unsupported _) => False
  | .error _ => job.format.fits r ∧ target.sound ∧ (target.w, target.h, target.steps.length) = (r.w, r.h, r.frames)

/-- The codes of `KotsubuError` that `convert()` may use for an image. There is
    also `CODEC_ERROR`, but there is never a reason for it. -/
inductive Code where
  | invalidOptions | limitExceeded | unsupportedFormat | unsupportedConversion | decodeFailed
  deriving Repr, DecidableEq

/-- Is a photo of a kind that needs much more memory than others? -/
def Photo.rare (p : Photo) : Bool :=
  p.scans > 1 && (p.bits != 8 || p.scans > 128 || p.components.any fun c =>
    c.across > 2 || c.down > 2 || (p.components.headD c).across < c.across || (p.components.headD c).down < c.down)

/-- Every valid file with up to this many pixels has a result. -/
def mostPixels (file : File) (source : Movie) : Nat :=
  match source.steps with
  | [{ image := .photo p, .. }] => if p.rare then 2097152 else 52428800
  | steps => if steps.length > 1 || source.cover then 2097152 else if hasAt file 0 (ascii "BM") then 4194304 else 12000000

/-- No frame of a file needs more bytes than this, however little its pixels
    compress. -/
def Format.mostBytes (f : Format) (w h : Nat) : Nat :=
  match f with
  | .webp => 4 * w * h + 128
  | _ => (4 * w + 1) * h * 101 / 100 + 256

/-- Can Kotsubu read a file of this size? docs/api.md has the same numbers. -/
def readable (file : File) (source : Movie) : Bool :=
  let frames := source.steps.length
  file.size ≤ 8 * 2 ^ 20 && source.w ≤ 8192 && source.h ≤ 8192 && source.w * source.h ≤ mostPixels file source &&
  (frames = 1 || (frames ≤ 1000 && frames * (source.w * source.h) ≤ 2 ^ 26))

/-- Is everything small enough? The file of an animation always fits if there is enough
    room for all frames and the color profile. -/
def Job.small (job : Job) (source : Movie) : Bool :=
  let (w, h) := (if source.orientation < 5 then fitted source.w source.h else fitted source.h source.w) job.width job.height
  let frames := source.steps.length
  let profile := (source.profile.map (·.size)).getD 0
  readable job.file source &&
  (match job.format with
    | .webp => w * h ≤ if job.quality < 100 then 6000000 else 2400000
    | .avif => (w + 63) / 64 * 64 * ((h + 63) / 64 * 64) ≤ 1200000 && (frames = 1 || (w ≤ 512 && h ≤ 512))
    | _ => w * h ≤ 6000000) &&
  (frames = 1 || (frames * (w * h) ≤ 2 ^ 24 && frames * job.format.mostBytes w h + min profile (2 ^ 18) ≤ 12 * 2 ^ 20 - 1024))

/-- Can this entry of the package write the format? -/
def Job.available (job : Job) : Bool := !(job.lite && job.format = .avif)

/-- Can the format hold it? JPEG has no animations. -/
def Job.possible (job : Job) (source : Movie) : Bool :=
  source.steps.length ≤ 1 || (job.format != .jpeg && job.format != .baseline)

/-- What can be wrong with a job. A file can be damaged and of an unsupported kind, so
    both have the same reason. For damaged files, all codes but the first one are
    fine: a program may notice something else first. -/
def Reason (read : File → Read Movie) (job : Job) (code : Code) : Prop :=
  match code, read job.file with
  | .invalidOptions, _ => job.valid = false
  | .unsupportedFormat, .ok _ => job.available = false
  | .decodeFailed, .ok _ => False
  | .unsupportedConversion, .ok source => job.possible source = false
  | .limitExceeded, .ok source => job.small source = false
  | _, .error _ => True

/-- **The promise of `convert()`.** Every error has a reason, and every result is
    right.

    `read` says what is in a file. For JPEG, PNG, GIF, BMP and WebP files it's the
    function in Read.lean. AVIF, HEIC, TIFF and SVG files, and rare kinds of the
    others, aren't defined here. Trusted libraries and our own SVG renderer read
    them. For these, the promise is about whatever picture they find (`meaning`). -/
def Right (read : File → Read Movie) (job : Job) : Except Code Result → Prop
  | .ok r => job.valid = true ∧ job.available = true ∧ Correct read job r
  | .error code => Reason read job code

/-- What is in a file, if `other` reads the kinds that these definitions leave out -/
def meaning (read other : File → Read Movie) (file : File) : Read Movie :=
  match read file with
  | .error (.undefined _) => other file
  | known => known

/-- So every valid file has a right result, if the options are allowed, all
    sizes are within the limits, and the format can hold it. -/
theorem always {read job outcome source} (right : Right read job outcome) (options : job.valid = true)
    (entry : job.available = true) (valid : read job.file = .ok source) (small : job.small source = true)
    (possible : job.possible source = true) : ∃ r, outcome = .ok r ∧ Correct read job r := by
  match outcome, right with
  | .ok r, right => exact ⟨r, rfl, right.2.2⟩
  | .error code, reason =>
    cases code <;> simp_all [Right, Reason]

/- ---- The other functions ---- -/

/-- What `optimize()` gives back: the file that it got, or a new one -/
inductive Best where
  | original
  | encoded (r : Result)

/-- **The promise of `optimize()`**, except for SVG files. `converted` is what
    `convert()` gives for the same job. The result is this file if it's smaller than
    the original, and otherwise the original. The original also comes back if it's
    too large to convert, or if the format can't hold it. -/
def RightBest (read : File → Read Movie) (job : Job) (converted : Except Code Result) (best : Except Code Best) : Prop :=
  Right read job converted ∧
  match converted, best with
  | .ok r, .ok (.encoded s) => s.file = r.file ∧ r.file.size < job.file.size
  | .ok r, .ok .original => job.file.size ≤ r.file.size
  | .error .limitExceeded, .ok .original | .error .unsupportedConversion, .ok .original => True
  | .error code, .error same => same = code ∧ code ≠ .limitExceeded ∧ code ≠ .unsupportedConversion
  | _, _ => False

/-- What `metadata()` gives back -/
structure Facts where
  format : String
  contentType : String
  byteLength : Nat
  originalWidth : Nat
  originalHeight : Nat
  width : Nat
  height : Nat
  frames : Nat

/-- The name of a format, which the first bytes of a file say -/
def nameOf (f : File) : Option String :=
  if hasAt f 0 [0x89, 0x50, 0x4e, 0x47] then some "png"
  else if hasAt f 0 [0xff, 0xd8] then some "jpeg"
  else if hasAt f 0 (ascii "GIF8") then some "gif"
  else if hasAt f 0 (ascii "BM") then some "bmp"
  else if hasAt f 0 (ascii "RIFF") then some "webp"
  else none

/-- **The promise of `metadata()`**: every valid file that isn't too large has right
    facts, for each size and every format of a result. -/
def RightFacts (read : File → Read Movie) (job : Job) : Except Code Facts → Prop
  | .ok facts => job.valid = true ∧ facts.byteLength = job.file.size ∧
    (∀ name ∈ nameOf job.file, facts.format = name ∧ facts.contentType = "image/" ++ name) ∧
    match read job.file with
    | .ok source =>
      (facts.originalWidth, facts.originalHeight) = (if source.orientation < 5 then (source.w, source.h) else (source.h, source.w)) ∧
      (facts.width, facts.height) = fitted facts.originalWidth facts.originalHeight job.width job.height ∧
      facts.frames = source.steps.length
    | .error (.unsupported _) => False
    | .error _ => 1 ≤ facts.width ∧ 1 ≤ facts.height ∧ 1 ≤ facts.frames
  | .error .limitExceeded => ∀ source, read job.file = .ok source → readable job.file source = false
  | .error code => Reason read job code ∧ code ≠ .unsupportedConversion

end Kotsubu.Spec
