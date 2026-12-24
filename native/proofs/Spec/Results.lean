import Spec.Between
import Spec.Pieces
import Spec.Strict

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
  deriving DecidableEq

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

/-- What a JPEG file has to keep of these pixels. JPEG has no alpha, so the picture is in
    front of white, with 8 bits again. A square at an edge can have samples outside of the
    picture. There the last column goes on. -/
def printedOn (p : Picture) (per : Nat) : Grid (Option Wanted) :=
  let white : Grid Light := p.map fun c => (c.light.over (.solid 255 255 255)).color.light
  .make ((p.w + 8 * per - 1) / (8 * per) * (8 * per)) ((p.h + per - 1) / per * per) fun x y => some { color := white.nearest x y }

/-- The pixels for which each value of a plane stands: `per` × `per` of them, without those that
    don't matter -/
def groups (pixels : Grid (Option Wanted)) (per : Nat) : Grid (List Wanted) :=
  .make (pixels.w / per) (pixels.h / per) fun x y =>
    (List.range (per * per)).filterMap fun i => pixels.at (per * x + i % per) (per * y + i / per)

/-- Does this plane stand for these pixels? Each value is the mean of its group, up to
    rounding. The conversion has coefficients with 15 or 16 bits, which changes the last step
    from 1 / 2 to 0.52 at most. If a program does it `twice`, it rounds the value of each pixel
    to a whole number, too. Two groups side by side with the same pixels have the same value. -/
def stands (plane : Grid UInt8) (groups : Grid (List Wanted)) (channel : Light → Rat) (twice : Bool := false) : Bool :=
  let mean (values : List Rat) : Rat := total values / values.length
  plane.both (fun value group =>
    let exact := group.map fun want => channel want.color
    let off := (group.zip exact).map fun (want, x) => want.off + if twice && x.den ≠ 1 then 1 / 2 else 0
    group.isEmpty || distance value.toNat (mean exact) ≤ 0.52 + mean off) groups &&
  plane.calm (groups.map fun group => if group.isEmpty || group.any (·.off ≠ 0) then none else some group)

/-- Are all levels of a square right for this plane of the source? -/
def levelsRight (precision : Precision) (planes : List (Grid UInt8)) (piece : Piece) : Bool :=
  match planes[piece.plane]? with
  | some plane => piece.right precision fun x y => (plane.at x y).toNat
  | none => false

/-- Whole squares of a plane: the last column and row go on. -/
def whole (side : Nat) (plane : Grid UInt8) : Grid UInt8 :=
  .make ((plane.w + side - 1) / side * side) ((plane.h + side - 1) / side * side) plane.nearest

/-- Are these the same planes, in whole squares with these sides? -/
def areWhole (targets planes : List (Grid UInt8)) (sides : List Nat) : Bool :=
  targets.length = 3 && (targets.zip (planes.zip sides)).all fun (target, plane, side) => target.both (· == ·) (whole side plane)

/- ---- WebP ---- -/

/-- A macroblock without anything to keep: its colors are the mean of its neighbours, and it
    has no patterns. -/
def Macroblock.empty (m : Macroblock) : Bool :=
  m.plain && m.levels.all (·.all (· = 0)) && m.second.all (·.all (· = 0))

/-- Lossy WebP: are planes and levels right for this picture? What a frame only `keeps` counts
    like a transparent pixel. -/
def Video.claims (v : Video) (want : Reduced) (keeps : Nat → Nat → Bool) (targets : List (Grid UInt8)) : Claims :=
  let hides (x y : Nat) : Bool := keeps x y || match want with | .pixels p => (p.at x y).a = 0 | .planes .. => false
  let nothing (column row : Nat) : Bool := (List.range 256).all fun i =>
    hides (min (16 * column + i % 16) (v.w - 1)) (min (16 * row + i / 16) (v.h - 1))
  [match want with
   | .pixels p =>
     let pixels := seen (.make p.w p.h fun x y => if keeps x y then default else p.at x y)
     ("its planes stand for the pixels", match targets with
       | [y, cb, cr] => stands y (groups pixels 1) (·.ycc.video.y) &&
         stands cb (groups pixels 2) (·.ycc.video.cb) && stands cr (groups pixels 2) (·.ycc.video.cr)
       | _ => false)
   | .planes y cb cr => ("its planes are the reduced ones", areWhole targets [y, cb, cr] [16, 8, 8]),
   ("each level is right", (List.range v.macroblocks.h).all fun row => (List.range v.macroblocks.w).all fun column =>
      let m := v.macroblocks.at column row
      if nothing column row then m.empty else (m.pieces column row).all (levelsRight webpPrecision targets))]

/- ---- JPEG ---- -/

/-- JPEG: are planes and levels right for this picture? If its colors have half the size, a
    program makes them from the rounded ones of all pixels. In whole squares, the last row of a
    plane goes on. -/
def Photo.holds (p : Photo) (want : Reduced) (targets : List (Grid UInt8)) : Claims :=
  let per := p.across
  [match want with
   | .pixels want =>
     let plane (per : Nat) : Grid (List Wanted) :=
       let all := groups (printedOn want per) per
       .make all.w ((all.h + 7) / 8 * 8) all.nearest
     ("its planes stand for the pixels", match targets with
       | [y, cb, cr] => stands y (plane 1) (·.ycc.y) &&
         stands cb (plane per) (·.ycc.cb) (per = 2) && stands cr (plane per) (·.ycc.cr) (per = 2)
       | _ => false)
   | .planes y cb cr => ("its planes are the reduced ones", areWhole targets [y, cb, cr] [8, 8, 8]),
   ("each level is right", p.pieces.all (levelsRight jpegPrecision targets))]

/- ---- The steps of a result ---- -/

/-- A part of a plane or picture -/
def Grid.cut [Inhabited α] (g : Grid α) (r : Rect) : Grid α := .make r.w r.h fun x y => g.at (r.x + x) (r.y + y)

/-- A part of a reduced picture. Frames of WebP files have even places, so whole values of the
    planes for colors belong to it. -/
def Reduced.cut (p : Reduced) (r : Rect) : Reduced :=
  let half : Rect := ⟨r.x / 2, r.y / 2, (r.w + 1) / 2, (r.h + 1) / 2⟩
  match p with
  | .pixels p => .pixels (p.cut r)
  | .planes y u v => .planes (y.cut r) (u.cut half) (v.cut half)

/-- Is this pixel the same in both pictures? -/
def Reduced.same (p q : Reduced) (x y : Nat) : Bool :=
  match p, q with
  | .pixels p, .pixels q => (p.at x y).same (q.at x y)
  | .planes y₁ u₁ v₁, .planes y₂ u₂ v₂ =>
    y₁.at x y = y₂.at x y && u₁.at (x / 2) (y / 2) = u₂.at (x / 2) (y / 2) && v₁.at (x / 2) (y / 2) = v₂.at (x / 2) (y / 2)
  | _, _ => false

/-- The alpha of a pixel. Planes are opaque. -/
def Reduced.alpha : Reduced → (x y : Nat) → Rat
  | .pixels p, x, y => (p.at x y).a.toNat
  | .planes .., _, _ => 255

def Image.alpha : Image → (x y : Nat) → Rat
  | .pixels p, x, y => (p.at x y).a
  | .video v, x, y => match v.alpha with | some alpha => (alpha.at x y).toNat | none => 255
  | .photo _, _, _ => 255

/-- Does this step of a result change its screen so that it stands for the picture `now`? It
    `keeps` what is there with transparent pixels in front of it. This and all outside of its
    place stands for the `last` picture, which is the same there. Everything else is in the file,
    exactly or as well as the quality allows, and hides what was there before.

    A lossy result may still store a picture without losses, because this often takes fewer
    bytes for drawings. If only planes were reduced, it has their colors. -/
def Step.claims (s : Step) (t : Trusted) (job : Job) (last now : Reduced) (targets : List (Grid UInt8)) : Claims :=
  let place := s.place
  let want := now.cut place
  let keeps (x y : Nat) : Bool := s.front && s.image.alpha x y = 0
  let others (right : Nat → Nat → Bool) : Bool := everywhere place.w place.h fun x y => keeps x y || right x y
  let (w, h) := match now with | .pixels p => (p.w, p.h) | .planes y .. => (y.w, y.h)
  [("what stays on the screen doesn't change in the source", everywhere w h fun x y =>
      (place.has x y && !keeps (x - place.x) (y - place.y)) || last.same now x y),
   ("a frame hides what it changes", others fun x y => !s.front || s.image.alpha x y = 255)] ++
  let alpha := ("a lossy result keeps alpha", others fun x y => s.image.alpha x y = want.alpha x y)
  let none := ("only lossy results have planes", targets.isEmpty)
  match s.image, want with
  | .pixels p, .pixels want =>
    if job.format = .avif && job.lossy then
      [none, alpha, ("the loss is fine for this quality", t.close job.quality want (p.map Light.color))]
    else [none, ("a lossless result has exactly the reduced pixels", others fun x y => p.at x y = (want.at x y).light)]
  | .pixels p, .planes y u v =>
    let colors := videoLight y.exact u.exact v.exact false
    [none, ("a lossless result has the colors of the planes", others fun x y =>
      (p.at x y).a = 255 && p.at x y = (p.at x y).color.light && (p.at x y).color.shows (colors.at x y))]
  | .video v, want => alpha :: v.claims want keeps targets
  | .photo p, want => p.holds want targets

/-- The same for all steps -/
def stepClaims (t : Trusted) (job : Job) : List Step → List Reduced → List (List (Grid UInt8)) → (last : Reduced) → Claims
  | [], [], targets, _ => [("there are planes for the frames only", targets.isEmpty)]
  | s :: steps, now :: others, targets, last => s.claims t job last now (targets.headD []) ++ stepClaims t job steps others targets.tail now
  | _, _, _, _ => [("the result has all frames", false)]

/- ---- Everything else in a result ---- -/

/-- When the frames of an animation are over, in whole milliseconds after its start. A program
    adds multiples of 2^-24 ms, so a sum of 1000 times is precise enough. Only the ends are
    rounded to whole numbers, so the errors don't add up. -/
def ends (times : List Rat) : List Nat :=
  (sums (times.map fun time => ((time * 2 ^ 24 + 1 / 2).floor : Rat))).map fun sum => (sum / 2 ^ 24 + 1 / 2).floor.toNat

-- Six frames of 1 / 96 s take 62.5 ms.
#guard ends (.replicate 6 (1000 / 96)) = [10, 21, 31, 42, 52, 63]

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

/-- The times of all frames, for which files have 24 bits -/
def Format.times (f : Format) (source : Movie) : List Nat :=
  let stops := ends (source.steps.map (·.time))
  (stops.zip (0 :: stops)).map fun (stop, start) => f.time (min (2 ^ 24 - 1) (stop - start))

/-- How often a file can play its frames, which take so much time together. An AVIF file has 64
    bits for the time of all repetitions (ISO/IEC 14496-12, 8.6.6), and only ones mean that it's
    unknown. -/
def Format.mostPlays (f : Format) (time : Nat) : Nat :=
  match f with
  | .webp => 2 ^ 16 - 1
  | .avif => min (2 ^ 31 - 1) ((2 ^ 64 - 2) / max 1 time)
  | _ => 2 ^ 31 - 1

/-- What the quality says about a lossy picture -/
def Image.claims (image : Image) (job : Job) : Claims :=
  match image with
  | .pixels _ => []
  | .video v =>
    let every (right : Macroblock → Bool) : Bool := v.macroblocks.values.all right
    [("only lower qualities have losses", job.lossy),
     ("the steps are those of the quality", every (·.steps = stepsOf job.quality)),
     ("the edges are smoothed as usual for these steps",
        !v.simple && v.sharpness = 0 && every (·.smoothing = filterOf job.quality))]
  | .photo p =>
    let per := if job.halvesColors then 2 else 1
    [("a photo has brightness and two colors with 8 bits", p.bits = 8 && p.space = .ycc),
     ("its colors have the right size", p.components.map (fun c => (c.across, c.down)) = [(per, per), (1, 1), (1, 1)]),
     ("the steps are those of the quality", p.components.map (·.steps) =
        [jpegSteps job.quality false, jpegSteps job.quality true, jpegSteps job.quality true])]

/-- Does a file keep all rules of its format, also those that our readers don't need? -/
def Format.strict (format : Format) (t : Trusted) (f : File) : Bool :=
  match format with
  | .webp => (Webp.strict f).isOk
  | .png => (Png.strict f).isOk
  | .jpeg | .baseline => (Jpeg.strict f).isOk
  | .avif => t.strict f

/-- What every result needs, whatever the source is -/
def formClaims (t : Trusted) (job : Job) (target : Movie) (r : Result) : Claims :=
  let moving := r.frames > 1
  [("the file keeps all rules of its format", job.format.strict t r.file),
   ("the description of the result is complete", target.sound),
   ("the format is the one that was asked for", job.format.fits target &&
      r.format = target.kind.name && r.contentType = target.kind.type),
   ("the file has this size and number of frames", target.w = r.w && target.h = r.h && target.steps.length = r.frames),
   ("the result isn't larger than the box", job.width.all (r.w ≤ ·) && job.height.all (r.h ≤ ·)),
   ("the result isn't too large", job.holds r.w r.h r.frames && (!moving || r.file.size ≤ mostAnimation)),
   ("the picture isn't turned any more", target.orientation = 1),
   ("only animations say that they move", target.animated = moving && !target.cover),
   ("a still picture fills everything", moving || target.steps.all fun s => s.place = ⟨0, 0, r.w, r.h⟩),
   ("a frame stays where it is", target.steps.all (·.after = .keep))] ++
  target.steps.flatMap (·.image.claims job)

/-- What it needs besides the right pixels, if there is a source -/
def fileClaims (job : Job) (source target : Movie) (r : Result) : Claims :=
  let moving := source.steps.length > 1
  let times := job.format.times source
  [("the description of the source is complete", source.sound),
   ("the source isn't too large", job.allowed source),
   ("the size is right", (r.w, r.h) = job.size source),
   ("the number of frames is right", r.frames = source.steps.length),
   ("each frame has its time", !moving || target.steps.map (·.time) = times.map fun (ms : Nat) => (ms : Rat)),
   ("it plays as often", !moving || target.plays = source.plays.map (min (job.format.mostPlays times.sum))),
   ("it keeps the color profile", target.profile = job.profile source)]

/-- All that has to be true for a result, and for the pictures between both files -/
def claims (t : Trusted) (job : Job) (source target : Movie) (b : Between) (r : Result) : Claims :=
  formClaims t job target r ++ fileClaims job source target r ++
  (match source.steps with
    | [{ image := .photo p, .. }] => p.claims job.lossy b
    | _ => [("only photos have samples", b.parts.isEmpty)]) ++
  reductionClaims job source r.w r.h b ++
  stepClaims t job target.steps b.reduced b.targets (.pixels (.make r.w r.h fun _ _ => default))

end Kotsubu.Spec
