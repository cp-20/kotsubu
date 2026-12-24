import Spec.Files

/-! # What Kotsubu promises

`Right` at the end is the whole promise of `convert()`, for every input and all
options: an error always has a reason, and a result is right. It only speaks of
the input, the options and the result, and of what the formats say about both
files.

A result is right if there are pictures between both files which fit to each
other. All of them have whole numbers, like those in the program:

1. *screens*: what the file shows after each of its frames. A photo has
   *samples* of its planes before that.
2. *reduced*: the same in the size of the result.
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
  /-- Are they means of larger parts? -/
  mean : Bool := false
  /-- It left out the last bits of the levels. -/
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
  /-- Of a lossy WebP picture: do its colors change smoothly? -/
  smooth : Bool := true
  screens : List Picture := []
  kernel : Kernel := .lanczos
  reduced : List Reduced := []
  /-- For each frame of a lossy result, the planes for which its levels stand -/
  targets : List (List (Grid UInt8)) := []

/- ---- 1. What the file shows ---- -/

/-- The screen when the time of a step is over -/
def Step.leave (s : Step) (before shown : Picture) : Picture :=
  match s.after with
  | .keep => shown
  | .clear => .make shown.w shown.h fun x y => if s.place.has x y then default else shown.at x y
  | .restore => before

/-- Does a step with these pixels turn one screen into the other? Mixing two
    translucent pixels rounds colors and alpha, which takes up to 2 more
    levels. -/
def Step.draws (s : Step) (pixels : Grid Light) (tolerance : Rat) (before shown : Picture) : Bool :=
  pixels.w == s.place.w && pixels.h == s.place.h && shown.w == before.w && shown.h == before.h &&
  everywhere shown.w shown.h fun x y =>
    let behind := before.at x y
    if s.place.has x y then
      let p := pixels.at (x - s.place.x) (y - s.place.y)
      let mixed := s.front && 0 < p.a && p.a < 255 && behind.a != 0
      (shown.at x y).light.near (tolerance + if mixed then 2 else 0) (if s.front then p.over behind.light else p)
    else (shown.at x y).same behind

/-- Are these the screens after all steps? -/
def draw (light : Image → Grid Light × Rat) : List Step → List Picture → Picture → Bool
  | [], [], _ => true
  | s :: steps, shown :: screens, before =>
    s.draws (light s.image).1 (light s.image).2 before shown && draw light steps screens (s.leave before shown)
  | _, _, _ => false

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

/-- The pixels of a frame, and how far those of a decoder may be from them. It
    rounds when it makes more samples for colors, and again when it mixes them
    with the brightness. -/
def Image.light (b : Between) : Image → Grid Light × Rat
  | .pixels p tolerance => (p, tolerance)
  | .video v => (v.light b.smooth, 2)
  | .photo p => (p.pixels b, 2)

/-- Did a decoder read the planes of a photo as T.81 says? Each sample is a whole
    number next to the exact one. -/
def Photo.claims (p : Photo) (lossy : Bool) (b : Between) : Claims :=
  let parts := p.components.zip b.parts
  let sizes := [1, 2, 4, 8]
  [("a photo has samples for all of its planes", b.parts.length == p.components.length),
   ("a square has 1, 2, 4 or 8 samples in each direction",
    sizes.contains b.n && b.parts.all fun part => sizes.contains part.n),
   ("only lossy results leave out last bits, and only small ones",
    parts.all fun (c, part) => !part.coarse || (lossy && c.fine part.n)),
   ("each sample is right",
    parts.all fun (c, part) =>
      part.samples.both (fun s e => e.all fun e => distance s.toNat e ≤ 1) (p.samples c part.n part.mean part.coarse)),
   ("each sample stands for whole pixels",
    parts.all fun (c, part) =>
      p.across * b.n % (c.across * part.n) == 0 && c.across * part.n ≤ p.across * b.n &&
      p.down * b.n % (c.down * part.n) == 0 && c.down * part.n ≤ p.down * b.n)]

/- ---- 2. The size of the result ---- -/

/-- Is this the reduced picture of a screen? The picture covers w × h samples of
    the screen, and gets turned. Without a reduction, all pixels stay the same.
    Otherwise they are weighted means. There are never less samples than
    pixels. -/
def reduces (k : Kernel) (moving : Bool) (w h : Rat) (orientation : Nat) (screen small : Picture) : Bool :=
  let (columns, rows) := if orientation < 5 then (small.w, small.h) else (small.h, small.w)
  if w = columns ∧ h = rows then small.both Color.same (turned orientation screen) else
    columns ≤ screen.w && rows ≤ screen.h &&
    let x : Axis := { samples := screen.w, step := w / columns, pixels := columns }
    let y : Axis := { samples := screen.h, step := h / rows, pixels := rows }
    let solid := screen.values.all (·.a == 255)
    let exact := (reduce k x y (screen.map Color.light)).map Light.possible
    near (k.tolerance solid moving x y) (small.map Color.light) (turned orientation exact)

/-- The same for a plane of a photo, in WebP's range. In the plane of a color,
    a value stands for 2 × 2 pixels of the result, so the last ones can lie
    across an edge. A mirrored picture starts with the last sample, of which it
    may only have a part. Only a file with few samples for colors can have less
    than the result, and then all of them count. -/
def reducesPlane (color all : Bool) (w h : Rat) (orientation outW outH : Nat) (samples small : Grid UInt8) : Bool :=
  let samples := turned orientation samples.exact
  let (w, h) := if orientation < 5 then (w, h) else (h, w)
  let per : Nat := if color then 2 else 1
  let axis (n : Nat) (extent : Rat) (mirrored : Bool) (out : Nat) : Axis :=
    { samples := n, first := if mirrored then n - extent else 0, step := per * extent / out, pixels := (out + per - 1) / per }
  let x := axis samples.w w ([2, 3, 6, 7].contains orientation) outW
  let y := axis samples.h h ([3, 4, 7, 8].contains orientation) outH
  let range (v : Rat) : Rat :=
    if color then clamp 0 255 (128 + (v - 128) * 224 / 255) else clamp 16 235 (16 + v * 219 / 255)
  (all || (x.pixels ≤ x.samples && y.pixels ≤ y.samples)) &&
  small.both (fun s e => distance s.toNat (range e) ≤ Kernel.lanczos.tolerance true false x y) (reduce .lanczos x y samples)

/-- Do all reduced pictures belong to what the file shows? -/
def reductionClaims (source : Movie) (outW outH : Nat) (b : Between) : Claims :=
  let moving := source.steps.length > 1
  let fits (p : Picture) : Bool := p.w == outW && p.h == outH
  let start : Picture := .make source.w source.h fun _ _ => default
  let mean := "the result has weighted means of the pixels"
  [("only animations take the mean of two points", b.kernel != .two || moving)] ++
  match source.steps, b.screens, b.reduced with
  | [{ image := .photo p, .. }], [screen], [.pixels small] =>
    let (w, h) := p.extent p.across p.down b.n
    [("the pixels have the colors of the samples", near (Image.light b (.photo p)).2 (screen.map Color.light) (p.pixels b)),
     ("no component has less samples for a square than the picture", b.parts.all fun part => b.n ≤ part.n),
     (mean, fits small && reduces b.kernel false w h source.orientation screen small)]
  | [{ image := .photo p, .. }], [], [.planes y u v] =>
    let plane (i : Nat) (small : Grid UInt8) : Bool :=
      match p.components[i]?, b.parts[i]? with
      | some c, some part =>
        let (w, h) := p.extent c.across c.down part.n
        reducesPlane (i > 0) (part.n == 8) w h source.orientation outW outH part.samples small
      | _, _ => p.space == .gray && i > 0 && small.values.all (· == 128)
    [("only brightness and colors are reduced on their own", p.space == .gray || p.space == .ycc),
     ("the planes have the right sizes", y.w == outW && y.h == outH &&
        [u, v].all fun c => c.w == (outW + 1) / 2 && c.h == (outH + 1) / 2),
     (mean, plane 0 y && plane 1 u && plane 2 v)]
  | steps, screens, reduced =>
    [("the file shows these screens", draw (Image.light b) steps screens start),
     (mean, reduced.length == screens.length && (screens.zip reduced).all fun (screen, small) =>
        match small with
        | .pixels p => fits p && reduces b.kernel moving source.w source.h source.orientation screen p
        | .planes .. => false)]

/- ---- 3. The result ---- -/

/-- What a lossy encoder has to keep of every pixel, in whole macroblocks of
    16 × 16. Behind the edges, the last row and column go on. Nobody sees the
    color of a transparent pixel, so it gets the mean color of the visible ones
    in its square of 8 × 8 pixels, or else of 16 × 16. That takes few bits, and
    doesn't change visible ones, which share the planes of colors with it. There
    is nothing to keep in a macroblock without any visible pixel. -/
def seen (p : Picture) : Grid (Option Light) :=
  let w := (p.w + 15) / 16 * 16
  let h := (p.h + 15) / 16 * 16
  let whole : Grid Color := .make w h p.nearest
  let color (c : Color) : Light := .solid c.r.toNat c.g.toNat c.b.toNat
  let mean (side : Nat) : Grid (Option Light) := .make (w / side) (h / side) fun x y =>
    let visible := (List.range (side * side)).filterMap fun i =>
      let c := whole.at (side * x + i % side) (side * y + i / side)
      if c.a == 0 then none else some (color c)
    if visible.isEmpty then none else some (Mean.mean (visible.map fun c => (c, 1 / (visible.length : Nat))))
  let small := mean 8
  let large := mean 16
  .make w h fun x y =>
    let c := whole.at x y
    if c.a == 0 then (small.at (x / 8) (y / 8)).or (large.at (x / 16) (y / 16)) else some (color c)

/-- The exact planes of these pixels, one value for each `per` × `per` of them -/
def planesOf (pixels : Grid (Option Light)) (ycc : Light → Ycc) (per : Nat) (channel : Ycc → Rat) : Grid (Option Rat) :=
  .make (pixels.w / per) (pixels.h / per) fun x y =>
    let parts := (List.range (per * per)).filterMap fun i => pixels.at (per * x + i % per) (per * y + i / per)
    if parts.isEmpty then none else some (total (parts.map fun p => channel (ycc p)) / parts.length)

/-- Is a plane the exact one, up to rounding? -/
def stands (tolerance : Rat) (plane : Grid UInt8) (exact : Grid (Option Rat)) : Bool :=
  plane.both (fun v e => e.all fun e => distance v.toNat e ≤ tolerance) exact

/-- Are all levels right, except for those where there is nothing to keep? -/
def levelsRight (precision : Precision) (pieces : List Piece) (planes : List (Grid UInt8)) (free : Piece → Bool) : Bool :=
  pieces.all fun piece => free piece || match planes[piece.plane]? with
    | some plane => piece.right precision fun x y => (plane.nearest x y).toNat
    | none => false

/-- Whole macroblocks of planes that a photo became -/
def wholePlanes (y u v : Grid UInt8) : List (Grid UInt8) :=
  let columns := (y.w + 15) / 16
  let rows := (y.h + 15) / 16
  [.make (16 * columns) (16 * rows) y.nearest, .make (8 * columns) (8 * rows) u.nearest, .make (8 * columns) (8 * rows) v.nearest]

/-- Lossy WebP: are alpha, planes, levels, steps and smoothing right? -/
def Video.holds (v : Video) (quality : Nat) (want : Reduced) (targets : List (Grid UInt8)) : Claims :=
  let of (p : Picture) : Bool × Bool × (Piece → Bool) :=
    let pixels := seen p
    let hidden := p.values.any (·.a == 0)
    let tolerance : Rat := if hidden then 1.02 else 0.52
    let video (p : Light) := p.ycc.video
    let exact := [planesOf pixels video 1 (·.y), planesOf pixels video 2 (·.cb), planesOf pixels video 2 (·.cr)]
    (v.w == p.w && v.h == p.h && match v.alpha with
      | some alpha => p.both (fun c a => c.a == a) alpha
      | none => p.values.all (·.a == 255),
     targets.length == 3 && (targets.zip exact).all fun (plane, e) => stands tolerance plane e,
     fun piece => match exact[piece.plane]? with
      | some e => (e.at piece.x piece.y).isNone
      | none => false)
  let (alpha, planes, free) := match want with
    | .pixels p => of p
    | .planes y u v' => (v.w == y.w && v.h == y.h && v.alpha.isNone,
      targets.length == 3 && (targets.zip (wholePlanes y u v')).all fun (a, b) => a.both (· == ·) b, fun _ => false)
  [("a lossy result keeps alpha", alpha),
   ("its planes stand for the pixels", planes),
   ("each level is right", levelsRight webpPrecision v.pieces targets free),
   ("the steps are those of the quality", v.steps.all (· == stepsOf quality)),
   ("the edges are smoothed as usual for these steps",
    !v.smoothing.simple && v.smoothing.level == filterOf quality && v.smoothing.sharpness == 0)]

/-- JPEG has no alpha, so the picture is in front of white. Below quality 90,
    its colors have half the size. -/
def Photo.holds (p : Photo) (job : Job) (want : Picture) (targets : List (Grid UInt8)) : Claims :=
  let solid := want.values.all (·.a == 255)
  let per := if job.quality < 90 then 2 else 1
  let side := 8 * per
  let pixels : Grid (Option Light) := .make ((want.w + side - 1) / side * side) ((want.h + side - 1) / side * side) fun x y =>
    some ((want.nearest x y).light.over (.solid 255 255 255))
  let exact := [planesOf pixels Light.ycc 1 (·.y), planesOf pixels Light.ycc per (·.cb), planesOf pixels Light.ycc per (·.cr)]
  let rounded : Rat := 0.52 + (if solid then 0 else 0.5) + if per = 2 then 0.5 else 0
  [("a photo has the right size and kind", p.w == want.w && p.h == want.h && p.bits == 8 && p.space == .ycc &&
      !p.arithmetic && p.progressive == (job.format == .jpeg)),
   ("its colors have the right size", p.components.map (fun c => (c.across, c.down)) == [(per, per), (1, 1), (1, 1)]),
   ("its planes stand for the pixels", targets.length == 3 && (targets.zip exact).all fun (plane, e) => stands rounded plane e),
   ("each level is right", levelsRight jpegPrecision p.pieces targets fun _ => false),
   ("the steps are those of the quality", p.components.map (·.steps) ==
      [jpegSteps job.quality false, jpegSteps job.quality true, jpegSteps job.quality true])]

/-- A part of a picture -/
def cut (p : Picture) (r : Rect) : Picture := .make r.w r.h fun x y => p.at (r.x + x) (r.y + y)

/-- Does this step of a result change its screen so that it stands for the next
    picture? What the step doesn't change stands for the last one, which is the
    same there. All the rest is in the file, exactly or as well as the quality
    allows. -/
def Step.holds (s : Step) (job : Job) (last : Picture) (want : Reduced) (targets : List (Grid UInt8)) : Claims :=
  let same := "what stays on the screen doesn't change in the source"
  let exact := "a lossless result has exactly the reduced pixels"
  let around (p : Picture) : Bool := everywhere p.w p.h fun x y => s.place.has x y || (last.at x y).same (p.at x y)
  (("a frame stays where it is", s.after == .keep)) ::
  match s.image, want with
  | .pixels p tolerance, .pixels all =>
    let want := cut all s.place
    let kept (x y : Nat) : Bool := s.front && (p.at x y).a == 0
    [(same, around all && everywhere want.w want.h fun x y =>
        !kept x y || (last.at (s.place.x + x) (s.place.y + y)).same (want.at x y)),
     (exact, tolerance == 0 && p.w == want.w && p.h == want.h && everywhere want.w want.h fun x y =>
        kept x y || (p.at x y == (want.at x y).light && (!s.front || (p.at x y).a == 255)))]
  | .pixels p tolerance, .planes y u v =>
    [("a lossless result has the colors of the planes", tolerance == 0 && near 2 p (videoLight y.exact u.exact v.exact false))]
  | .video v, .pixels all =>
    (same, around all && !s.front) :: ("only lower qualities have losses", job.quality < 100) ::
      v.holds job.quality (.pixels (cut all s.place)) targets
  | .video v, .planes .. => v.holds job.quality want targets
  | .photo p, .pixels all => p.holds job all targets
  | .photo _, .planes .. => [("a photo has pixels", false)]

/-- The same for all steps -/
def stepClaims (job : Job) : List Step → List Reduced → List (List (Grid UInt8)) → Picture → Claims
  | [], [], _, _ => []
  | s :: steps, want :: wants, targets, last =>
    s.holds job last want (targets.headD []) ++
      stepClaims job steps wants targets.tail (match want with | .pixels p => p | .planes .. => last)
  | _, _, _, _ => [("the result has all frames", false)]

/- ---- Everything else in a file ---- -/

/-- When each frame ends, in whole milliseconds: at the nearest one to the exact
    time. So the errors of rounding don't add up. -/
def ends (steps : List Step) : List Int :=
  (steps.foldl (fun (sum, all) s => (sum + s.time, all ++ [(sum + s.time + 1 / 2).floor])) ((0 : Rat), [])).2

/-- How long each frame lasts then. Files have 24 bits for that. -/
def times (steps : List Step) : List Int :=
  let ends := ends steps
  (ends.zip (0 :: ends)).map fun (stop, start) => min (2 ^ 24 - 1) (stop - start)

/-- An ICC profile that describes red, green and blue (ICC.1, 7.2), and isn't too
    large for a small result -/
def usable (profile : File) : Bool :=
  let version := (profile.get! 8).toNat
  132 ≤ profile.size && profile.size ≤ 256 * 1024 && (big profile 0 4).toOption == some profile.size &&
  hasAt profile 16 (ascii "RGB ") && hasAt profile 36 (ascii "acsp") && (version < 4 || profile.size % 4 == 0)

def fileClaims (job : Job) (source target : Movie) (r : Result) : Claims :=
  let (w, h) := if source.orientation < 5 then (source.w, source.h) else (source.h, source.w)
  let moving := source.steps.length > 1
  [("the format is the one that was asked for", job.format.fits r),
   ("the size is right", (r.w, r.h) == fitted w h job.width job.height),
   ("the file has this size and number of frames",
    target.w == r.w && target.h == r.h && target.steps.length == r.frames && r.frames == source.steps.length),
   ("the picture isn't turned any more", target.orientation == 1),
   ("a still picture fills everything",
    moving || target.steps.all fun s => s.place == ⟨0, 0, r.w, r.h⟩),
   ("each frame has its time", !moving || (target.steps.zip (times source.steps)).all fun (s, time) =>
      -- An APNG file has 16 bits for a time and its unit.
      distance s.time time ≤ if job.format == .png && time ≥ 2 ^ 16 then time / 10000 else 0),
   ("it plays as often", !moving || target.plays == match source.plays with
      | none => none
      | some n => some (if job.format == .webp then min n (2 ^ 16 - 1) else min n (2 ^ 31 - 1))),
   ("it keeps the color profile", target.profile == source.profile.filter fun p =>
      usable p && !(moving && job.format == .png))]

/- ---- The promise ---- -/

/-- All that has to be true for a result -/
def claims (job : Job) (source target : Movie) (b : Between) (r : Result) : Claims :=
  fileClaims job source target r ++
  (match source.steps with
    | [{ image := .photo p, .. }] => p.claims job.lossy b
    | _ => []) ++
  reductionClaims source r.w r.h b ++
  stepClaims job target.steps b.reduced b.targets (.make r.w r.h fun _ _ => default)

/-- A result is a valid file of its format, with the stated size and number of
    frames. These definitions don't read AVIF files. -/
def WellFormed (read : File → Read Movie) (job : Job) (r : Result) : Prop :=
  job.format.fits r ∧
  match read r.file with
  | .ok target => job.format ≠ .avif ∧ (target.w, target.h, target.steps.length) = (r.w, r.h, r.frames)
  | .error (.undefined _) => job.format = .avif
  | .error _ => False

/-- A right result. If the source is damaged, or of a kind that these definitions
    leave out, only its form matters. -/
def Correct (read : File → Read Movie) (job : Job) (r : Result) : Prop :=
  WellFormed read job r ∧
  match read job.file with
  | .ok source =>
    (r.w, r.h) = (if source.orientation < 5 then fitted source.w source.h else fitted source.h source.w) job.width job.height ∧
    r.frames = source.steps.length ∧
    ∀ target, read r.file = .ok target → ∃ b, ∀ claim ∈ claims job source target b r, claim.2 = true
  | .error _ => True

/-- The codes of `KotsubuError` that `convert()` may use for an image. There is
    also `CODEC_ERROR`, but there is never a reason for it. -/
inductive Code where
  | invalidOptions | limitExceeded | unsupportedFormat | unsupportedConversion | decodeFailed
  deriving Repr, DecidableEq

/-- Is a photo of a kind that needs much more memory than others? -/
def Photo.rare (p : Photo) : Bool :=
  p.scans > 1 && (p.arithmetic || p.bits != 8 || p.scans > 128 || p.components.any fun c =>
    c.across > 2 || c.down > 2 || (p.components.headD c).across < c.across || (p.components.headD c).down < c.down)

/-- Every valid file with up to this many pixels has a result. -/
def mostPixels (file : File) (source : Movie) : Nat :=
  let moving := source.steps.length > 1
  match source.steps with
  | [{ image := .photo p, .. }] => if p.rare then 2097152 else 52428800
  | _ => if moving then 2097152 else if hasAt file 0 (ascii "BM") then 4194304 else 12000000

/-- No frame of a file needs more bytes than this, however little its pixels
    compress. -/
def Format.mostBytes (f : Format) (w h : Nat) : Nat :=
  match f with
  | .webp => 4 * w * h + 128
  | _ => (4 * w + 1) * h * 101 / 100 + 256

/-- Is everything small enough? docs/api.md has the same numbers. The file of an
    animation can have 12 MiB, so it always fits if all frames could. -/
def Job.small (job : Job) (source : Movie) : Bool :=
  let (w, h) := (if source.orientation < 5 then fitted source.w source.h else fitted source.h source.w) job.width job.height
  let frames := source.steps.length
  job.file.size ≤ 8 * 2 ^ 20 && source.w ≤ 8192 && source.h ≤ 8192 &&
  source.w * source.h ≤ mostPixels job.file source &&
  (match job.format with
    | .webp => w * h ≤ if job.quality < 100 then 6000000 else 2400000
    | .avif => (w + 63) / 64 * 64 * ((h + 63) / 64 * 64) ≤ 1200000 && (frames == 1 || (w ≤ 512 && h ≤ 512))
    | _ => w * h ≤ 6000000) &&
  (frames == 1 || (frames ≤ 1000 && frames * (source.w * source.h) ≤ 2 ^ 26 && frames * (w * h) ≤ 2 ^ 24 &&
    frames * job.format.mostBytes w h ≤ 12 * 2 ^ 20 - 1024))

/-- What can be wrong with a job. JPEG can't hold an animation. A file can be
    damaged and of an unsupported kind, so both have the same reason. -/
def Reason (read : File → Read Movie) (job : Job) : Code → Prop
  | .invalidOptions => job.valid = false
  | .decodeFailed | .unsupportedFormat => ∀ source, read job.file ≠ .ok source
  | .unsupportedConversion => (job.format = .jpeg ∨ job.format = .baseline) ∧
    ∀ source, read job.file = .ok source → source.steps.length > 1
  | .limitExceeded => ∀ source, read job.file = .ok source → job.small source = false

/-- **The promise of `convert()`.** Every error has a reason, and every result is
    right. -/
def Right (read : File → Read Movie) (job : Job) : Except Code Result → Prop
  | .ok r => job.valid = true ∧ Correct read job r
  | .error code => Reason read job code

/-- So every valid file has a right result, if the options are allowed, all
    sizes are within the limits, and the format can hold it. -/
theorem always {read job outcome source} (right : Right read job outcome) (options : job.valid = true)
    (valid : read job.file = .ok source) (small : job.small source = true)
    (still : source.steps.length ≤ 1 ∨ (job.format ≠ .jpeg ∧ job.format ≠ .baseline)) :
    ∃ r, outcome = .ok r ∧ Correct read job r := by
  match outcome, right with
  | .ok r, right => exact ⟨r, rfl, right.2⟩
  | .error .invalidOptions, reason => simp [Right, Reason, options] at reason
  | .error .limitExceeded, reason => simp [reason source valid] at small
  | .error .unsupportedFormat, reason => exact absurd valid (reason source)
  | .error .decodeFailed, reason => exact absurd valid (reason source)
  | .error .unsupportedConversion, reason =>
    have := reason.2 source valid
    rcases still with one | other
    · omega
    · rcases reason.1 with h | h
      · exact absurd h other.1
      · exact absurd h other.2

/- ---- The other functions ---- -/

/-- What `optimize()` gives back: the file that it got, or a new one -/
inductive Best where
  | original
  | encoded (r : Result)

/-- **The promise of `optimize()`**, except for SVG files: it's the smaller one of
    the original and what `convert()` gives for the same job. The original also
    comes back if it's too large, or if the format can't hold it. -/
def RightBest (read : File → Read Movie) (job : Job) (converted : Except Code Result) : Except Code Best → Prop
  | .ok .original => ∀ r, converted = .ok r → job.file.size ≤ r.file.size
  | .ok (.encoded r) => Right read job (.ok r) ∧ r.file.size < job.file.size
  | .error code => Reason read job code ∧ code ≠ .limitExceeded ∧ code ≠ .unsupportedConversion

/-- What `metadata()` gives back, besides the format and the number of bytes -/
structure Facts where
  originalWidth : Nat
  originalHeight : Nat
  width : Nat
  height : Nat
  frames : Nat

/-- **The promise of `metadata()`** -/
def RightFacts (read : File → Read Movie) (job : Job) : Except Code Facts → Prop
  | .ok facts => ∀ source, read job.file = .ok source →
    (facts.originalWidth, facts.originalHeight) = (if source.orientation < 5 then (source.w, source.h) else (source.h, source.w)) ∧
    (facts.width, facts.height) = fitted facts.originalWidth facts.originalHeight job.width job.height ∧
    facts.frames = source.steps.length
  | .error code => Reason read job code

end Kotsubu.Spec
