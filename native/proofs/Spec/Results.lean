import Spec.Between
import Spec.Pieces

/-! # From smaller pictures to a result

A lossless result has exactly the reduced pictures. JPEG and lossy WebP files have levels
instead, and each of them has to be right (Lossy.lean). A frame of an animation may leave
out what stays the same. -/

namespace Kotsubu.Spec

/- ---- What a lossy file has to keep ---- -/

/-- A color that a lossy file has to keep, and how far rounding may have moved it before it
    becomes brightness and colors -/
structure Wanted where
  color : Light
  off : Rat := 0

/-- What a lossy WebP file has to keep of every pixel, in whole macroblocks of 16 × 16.
    Behind the edges, the last row and column go on. Nobody sees the color of a transparent
    pixel, so it gets the mean color of the visible ones in its square of 8 × 8 pixels, or
    else of 16 × 16. That takes few bits, and doesn't change visible ones, which share the
    planes of colors with it. There is nothing to keep in a macroblock without any visible
    pixel. -/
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

/-- An exact plane of these pixels, with one value for each `per` × `per` of them, and how
    far that may be off -/
def planeOf (pixels : Grid (Option Wanted)) (per : Nat) (channel : Light → Rat) : Grid (Option (Rat × Rat)) :=
  .make (pixels.w / per) (pixels.h / per) fun x y =>
    let parts := (List.range (per * per)).filterMap fun i => pixels.at (per * x + i % per) (per * y + i / per)
    let mean (of : Wanted → Rat) := total (parts.map of) / parts.length
    if parts.isEmpty then none else some (mean (channel ·.color), mean (·.off))

/-- Is a plane the exact one, up to rounding? The colors have coefficients with 15 or 16
    bits, which changes the last step from 1 / 2 to 0.52 at most. -/
def stands (plane : Grid UInt8) (exact : Grid (Option (Rat × Rat))) (more : Rat := 0) : Bool :=
  plane.both (fun v e => e.all fun (x, off) => distance v.toNat x ≤ 0.52 + off + more) exact

/-- Are all levels of a square right for this plane of the source? -/
def levelsRight (precision : Precision) (planes : List (Grid UInt8)) (piece : Piece) : Bool :=
  match planes[piece.plane]? with
  | some plane => piece.right precision fun x y => (plane.at x y).toNat
  | none => false

/- ---- WebP ---- -/

/-- Whole squares of a plane that a photo became: the last column and row go on. -/
def whole (side : Nat) (plane : Grid UInt8) : Grid UInt8 :=
  .make ((plane.w + side - 1) / side * side) ((plane.h + side - 1) / side * side) plane.nearest

/-- The same for all planes of a WebP file, in macroblocks -/
def wholePlanes (y u v : Grid UInt8) : List (Grid UInt8) := [whole 16 y, whole 8 u, whole 8 v]

/-- A macroblock without anything to keep: its colors are the mean of its neighbours, and it
    has no patterns. -/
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

/- ---- JPEG ---- -/

/-- What a JPEG file has to keep of these pixels, and how far each plane may be off. JPEG has
    no alpha, so the picture is in front of white, with 8 bits again. Below quality 90, its
    colors have half the size. A square at an edge can have samples outside of the picture.
    There the last column goes on, and also the last row of a plane. If only one row is left
    for the last samples of a color, it counts twice. -/
def Picture.printed (want : Picture) (per : Nat) : List (Grid (Option (Rat × Rat)) × Rat) :=
  let white : Grid Light := want.map fun c => (c.light.over (.solid 255 255 255)).color.light
  let plane (per : Nat) (channel : Ycc → Rat) : Grid (Option (Rat × Rat)) :=
    let columns := (want.w + 8 * per - 1) / (8 * per) * (8 * per)
    let rows := (want.h + per - 1) / per * per
    let exact := planeOf (.make columns rows fun x y => some { color := white.nearest x y }) per (channel ·.ycc)
    .make exact.w ((exact.h + 7) / 8 * 8) exact.nearest
  -- Colors of half the size are means of values that were rounded before.
  let more : Rat := if per = 2 then 1 / 2 else 0
  [(plane 1 (·.y), 0), (plane per (·.cb), more), (plane per (·.cr), more)]

/-- JPEG: are planes, levels and steps right? -/
def Photo.holds (p : Photo) (quality : Nat) (want : Reduced) (targets : List (Grid UInt8)) : Claims :=
  let per := if quality < 90 then 2 else 1
  let (w, h) := match want with
    | .pixels want => (want.w, want.h)
    | .planes y .. => (y.w, y.h)
  [("a photo has the right size and kind", p.w = w && p.h = h && p.bits = 8 && p.space = .ycc),
   ("its colors have the right size", p.components.map (fun c => (c.across, c.down)) = [(per, per), (1, 1), (1, 1)]),
   match want with
   | .pixels want => ("its planes stand for the pixels", targets.length = 3 &&
      (targets.zip (want.printed per)).all fun (plane, exact, more) => stands plane exact more)
   | .planes y u v => ("its planes are the reduced ones", targets.length = 3 &&
      (targets.zip [y, u, v]).all fun (plane, all) => plane.both (· == ·) (whole 8 all)),
   ("each level is right", p.pieces.all (levelsRight jpegPrecision targets)),
   ("the steps are those of the quality", p.components.map (·.steps) =
      [jpegSteps quality false, jpegSteps quality true, jpegSteps quality true])]

/- ---- The steps of a result ---- -/

/-- A part of a picture -/
def cut (p : Picture) (r : Rect) : Picture := .make r.w r.h fun x y => p.at (r.x + x) (r.y + y)

/-- Does this step of a result change its screen so that it stands for the next picture?
    What the step doesn't change stands for the last one, which is the same there. All the
    rest is in the file, exactly or as well as the quality allows.

    A lossy result may still store a picture without losses, because this often takes fewer
    bytes for drawings. If the planes of a photo were reduced directly, it has their colors. -/
def Step.claims (s : Step) (t : Trusted) (job : Job) (last : Picture) (want : Reduced) (targets : List (Grid UInt8)) : Claims :=
  let same := "what stays on the screen doesn't change in the source"
  let exact := "a lossless result has exactly the reduced pixels"
  let around (p : Picture) : Bool := everywhere p.w p.h fun x y => s.place.has x y || (last.at x y).same (p.at x y)
  ("a frame stays where it is", s.after = .keep) ::
  match s.image, want with
  | .pixels p, .pixels all =>
    let want := cut all s.place
    if job.format = .avif && job.lossy then
      [(same, around all && !s.front),
       ("a lossy result keeps alpha", p.both (fun shown c => shown.a = c.a.toNat) want),
       ("the loss is fine for this quality", t.close job.quality want (p.map Light.color))]
    else
      let kept (x y : Nat) : Bool := s.front && (p.at x y).a = 0
      [(same, around all && everywhere want.w want.h fun x y =>
          !kept x y || (last.at (s.place.x + x) (s.place.y + y)).same (want.at x y)),
       (exact, p.w = want.w && p.h = want.h && everywhere want.w want.h fun x y =>
          kept x y || (p.at x y = (want.at x y).light && (!s.front || (p.at x y).a = 255)))]
  | .pixels p, .planes y u v =>
    [("a lossless result has the colors of the planes",
        p.both (fun shown exact => shown = shown.color.light && shown.color.shows exact) (videoLight y.exact u.exact v.exact false))]
  | .video v, .pixels all => (same, around all && !s.front) :: v.claims job.quality (.pixels (cut all s.place)) targets
  | .video v, .planes .. => v.claims job.quality want targets
  | .photo p, _ => p.holds job.quality want targets

/-- The same for all steps -/
def stepClaims (t : Trusted) (job : Job) : List Step → List Reduced → List (List (Grid UInt8)) → Picture → Claims
  | [], [], targets, _ => [("there are planes for the frames only", targets.isEmpty)]
  | s :: steps, want :: wants, targets, last =>
    s.claims t job last want (targets.headD []) ++
      stepClaims t job steps wants targets.tail (match want with | .pixels p => p | .planes .. => last)
  | _, _, _, _ => [("the result has all frames", false)]

/- ---- Everything else in a result ---- -/

/-- When the steps of an animation are over -/
def ends (steps : List Step) : List Rat := sums (steps.map (·.time))

/-- The time of a frame in a result. A frame of an AVIF file has at least 1 ms. An APNG file
    has 16 bits for a time and for its unit, so a long time is the nearest multiple of 10 ms,
    100 ms or 1 s. -/
def Format.time (f : Format) (ms : Nat) : Nat :=
  match f with
  | .avif => max 1 ms
  | .png =>
    let unit := ([1, 10, 100].find? fun unit => ms ≤ 65535 * unit).getD 1000
    (ms + unit / 2) / unit * unit
  | _ => ms

#guard [65535, 65536, 65545, 655351, 16777215].map (Format.time .png) = [65535, 65540, 65550, 655400, 16777000]

/-- An ICC profile that describes red, green and blue (ICC.1, 7.2), and isn't too large for a
    small result -/
def usable (profile : File) : Bool :=
  let version := (profile.get! 8).toNat
  132 ≤ profile.size && profile.size ≤ 256 * 1024 && (big profile 0 4).toOption == some profile.size &&
  hasAt profile 16 (ascii "RGB ") && hasAt profile 36 (ascii "acsp") && (version < 4 || profile.size % 4 = 0)

/-- What every result needs, whatever the source is -/
def formClaims (job : Job) (target : Movie) (r : Result) : Claims :=
  let moving := r.frames > 1
  [("the description of the result is complete", target.sound),
   ("the entry can write the format", job.writes),
   ("the format is the one that was asked for", job.format.fits target &&
      r.format = target.kind.name && r.contentType = target.kind.type),
   ("the file has this size and number of frames", target.w = r.w && target.h = r.h && target.steps.length = r.frames),
   ("the result isn't larger than the box", job.width.all (r.w ≤ ·) && job.height.all (r.h ≤ ·)),
   ("the file of the source isn't too large", job.file.size ≤ mostBytes),
   ("the result isn't too large", job.holds r.w r.h r.frames && (!moving || r.file.size ≤ mostAnimation)),
   ("the picture isn't turned any more", target.orientation = 1),
   ("only animations say that they move", target.animated = moving && !target.cover),
   ("a still picture fills everything", moving || target.steps.all fun s => s.place = ⟨0, 0, r.w, r.h⟩)]

/-- What it needs besides the right pixels, if there is a source -/
def fileClaims (job : Job) (source target : Movie) (b : Between) (r : Result) : Claims :=
  let moving := source.steps.length > 1
  -- How long the frames last with these ends. Files have 24 bits for that.
  let times := (b.ends.zip (0 :: b.ends)).map fun (stop, start) => min (2 ^ 24 - 1) (stop - start)
  [("the description of the source is complete", source.sound),
   ("the entry can read the source", job.reads source.kind),
   ("the source isn't too large", job.allowed source),
   ("the size is right", (r.w, r.h) = job.size source),
   ("the number of frames is right", r.frames = source.steps.length),
   -- Only the ends are rounded, so the errors don't add up.
   ("each frame ends at the nearest millisecond", if moving then
      b.ends.length = source.steps.length && ((0 :: b.ends).zip b.ends).all (fun (start, stop) => start ≤ stop) &&
      (b.ends.zip (ends source.steps)).all fun (n, exact) => distance n exact ≤ 0.501
      else b.ends.isEmpty),
   ("each frame has its time", !moving ||
      target.steps.map (·.time) = times.map fun ms => (job.format.time ms : Rat)),
   ("it plays as often", !moving || target.plays = match source.plays with
      | none => none
      | some n => some (if job.format = .webp then min n (2 ^ 16 - 1) else min n (2 ^ 31 - 1))),
   ("it keeps the color profile", target.profile = source.profile.filter fun p =>
      usable p && [.jpeg, .png, .webp, .tiff].contains source.kind && job.format != .avif && !(moving && job.format = .png))]

/-- All that has to be true for a result, and for the pictures between both files -/
def claims (t : Trusted) (job : Job) (source target : Movie) (b : Between) (r : Result) : Claims :=
  formClaims job target r ++ fileClaims job source target b r ++
  (match source.steps with
    | [{ image := .photo p, .. }] => p.claims job.lossy b
    | _ => [("only photos have samples", b.parts.isEmpty)]) ++
  reductionClaims job source r.w r.h b ++
  stepClaims t job target.steps b.reduced b.targets (.make r.w r.h fun _ _ => default)

end Kotsubu.Spec
