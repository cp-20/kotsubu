import Spec.Between
import Spec.Strict

/-! # From smaller pictures to a result

A lossless result has exactly the reduced pictures. A frame may leave out what stays the same. A picture
with losses may have errors, and Loss.lean says how large they can be. In a lossy animation, that is so for each
screen, and it doesn't matter how the file was cut into frames. -/

namespace Kotsubu.Spec

/- ---- The steps of a result without losses ---- -/

/-- A part of a picture -/
def Grid.cut [Inhabited α] (g : Grid α) (r : Rect) : Grid α := .make r.w r.h fun x y => g.at (r.x + x) (r.y + y)

def Image.alpha : Image → (x y : Nat) → Rat
  | .pixels p, x, y => (p.at x y).a
  | .video v, x, y => match v.alpha with | some alpha => (alpha.at x y).toNat | none => 255
  | .photo _, _, _ => 255

/-- Does this step of a result change its screen from the `last` picture to the one of `now`? It `keeps` what is there with
    transparent pixels in front of it. This and all outside of its place is the same in both pictures. Everything else is in
    the file, and hides what was there before. An AVIF file can have losses, and another program says if they are fine. -/
def Step.claims (s : Step) (t : Trusted) (job : Job) (last now : Picture) : Claims :=
  let place := s.place
  let want := now.cut place
  let keeps (x y : Nat) : Bool := s.front && s.image.alpha x y = 0
  let others (right : Nat → Nat → Bool) : Bool := everywhere place.w place.h fun x y => keeps x y || right x y
  [("what stays on the screen doesn't change in the source", everywhere now.w now.h fun x y =>
      (place.has x y && !keeps (x - place.x) (y - place.y)) || (last.at x y).same (now.at x y)),
   ("a frame hides what it changes", others fun x y => !s.front || s.image.alpha x y = 255)] ++
  match s.image with
  | .pixels p =>
    if job.format = .avif && job.lossy then
      [("a lossy result keeps alpha", others fun x y => s.image.alpha x y = (want.at x y).a.toNat),
       ("the loss is fine for this quality", t.close job.quality want (p.map Light.color))]
    else [("a lossless result has exactly the reduced pixels", others fun x y => p.at x y = (want.at x y).light)]
  | _ => [("only a lossy result has frames with losses", false)]

/-- The same for all steps -/
def stepClaims (t : Trusted) (job : Job) : List Step → List Picture → (last : Picture) → Claims
  | [], [], _ => []
  | s :: steps, now :: others, last => s.claims t job last now ++ stepClaims t job steps others now
  | _, _, _ => [("the result has all frames", false)]

/- ---- Results with losses ---- -/

/-- Does each pixel have the alpha of this picture? A JPEG file has none. -/
def Image.sameAlpha (image : Image) (want : Picture) : Bool :=
  match image with
  | .photo _ => true
  | image => everywhere want.w want.h fun x y => image.alpha x y = (want.at x y).a.toNat

/-- Is a still picture with losses right? Its errors are small enough for the quality, whoever has written the file and
    however it stores the picture. A file without losses can be the smaller one, and has to keep the same rules. JPEG has
    no alpha, so there the picture is in front of white. In other files, alpha can move a little, and then the errors count for what one sees in front of
    every color.

    If the source stores planes, the smaller picture may come from its pixels or from these planes (LossPlanes.lean). -/
def Image.lossy (image : Image) (quality : Nat) (source : Movie) (b : Between) : Claims :=
  match b.reduced, b.losses with
  | [want], [choice] =>
    let same := image.sameAlpha want
    let now : Option (Grid Rat) := if same then none else some (.make want.w want.h fun x y => image.alpha x y / 255)
    [("alpha moves by 8 levels at most, and never from or to an end", same || everywhere want.w want.h fun x y => Loss.mayBecome (want.at x y).a.toNat (image.alpha x y)),
     ("the errors are small enough for this quality", if b.direct then same && image.follows quality source choice else image.right quality want choice now)]
  | _, _ => [("a lossy picture has a smaller one, and a way to compare both", false)]

/-- With the same alpha, all is as it was before alpha could move. -/
theorem Image.same_alpha {image : Image} {quality : Nat} {source : Movie} {b : Between} {want : Picture} {choice : Loss.Choice}
    (one : b.reduced = [want]) (way : b.losses = [choice]) (same : image.sameAlpha want = true) :
    (image.lossy quality source b).map (·.2) =
      [true, if b.direct then image.follows quality source choice else image.right quality want choice] := by
  simp [Image.lossy, one, way, same]

/-- Is each screen of an animation with losses right? A frame without losses can be a part of it, or all of them. Their pixels have
    to keep the same rules. So a file can also leave out changes that are too small to see. -/
def screenClaims (quality : Nat) : List (Grid Seen) → List Picture → List Loss.ScreenChoice → Claims
  | [], [], [] => []
  | screen :: screens, want :: others, choice :: choices =>
    [("each pixel shows a single frame", screen.values.all (·.isSome)),
     ("a lossy result keeps alpha", screen.both (fun (seen : Seen) (c : Color) => seen.any fun (_, a) => a = (c.a.toNat : Rat)) want),
     ("the errors are small enough for this quality",
        Loss.rightScreen want quality (screen.map fun seen => (seen.map (·.1)).getD (.solid 0 0 0)) choice)] ++
    screenClaims quality screens others choices
  | _, _, _ => [("a lossy animation has a picture for each screen, and a way to compare both", false)]

/- ---- Everything else in a result ---- -/

/-- When the frames of an animation are over, in whole milliseconds after its start. Only these
    ends are rounded to whole numbers, so the errors don't add up.

    A PNG file has a fraction of a second for each frame, and a program can't add them exactly.
    It adds multiples of 2^-24 ms, so a sum of 2000 times is precise enough. -/
def Movie.ends (m : Movie) : List Nat :=
  let nearest (t : Rat) : Nat := (t + 1 / 2).floor.toNat
  let unit : Rat := 1 / 2 ^ 24
  (sums (m.steps.map fun s => if m.kind = .png then nearest (s.time / unit) * unit else s.time)).map nearest

private def timed (kind : Kind) (time : Rat) (n : Nat) : Movie :=
  let place : Rect := ⟨0, 0, 1, 1⟩
  { kind, w := 1, h := 1, steps := .replicate n { place, image := .pixels (.make 1 1 fun _ _ => default), time } }

-- Six frames of 1 / 96 s take 62.5 ms. Six of 121 / 12000 s take 60.5 ms, but this sum is a bit
-- too small.
#guard (timed .png (1000 / 96) 6).ends = [10, 21, 31, 42, 52, 63]
#guard (timed .avif (121 / 12) 6).ends = [10, 20, 30, 40, 50, 61] && (timed .png (121 / 12) 6).ends = [10, 20, 30, 40, 50, 60]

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

/-- The most milliseconds for a frame: files have 24 bits for them. -/
def mostTime : Nat := 2 ^ 24 - 1

/-- The times of all frames -/
def Format.times (f : Format) (source : Movie) : List Nat :=
  let stops := source.ends
  (stops.zip (0 :: stops)).map fun (stop, start) => f.time (min mostTime (stop - start))

/-- How often a file can play its frames, which take so much time together. An AVIF file has 64
    bits for the time of all repetitions (ISO/IEC 14496-12, 8.6.6), and only ones mean that it's
    unknown. -/
def Format.mostPlays (f : Format) (time : Nat) : Nat :=
  match f with
  | .webp => 2 ^ 16 - 1
  | .avif => min (2 ^ 31 - 1) ((2 ^ 64 - 2) / max 1 time)
  | _ => 2 ^ 31 - 1

/-- What the options say about the kind of a picture -/
def Image.claims (image : Image) (job : Job) : Claims :=
  match image with
  | .pixels _ => []
  | .video _ => [("only lower qualities have losses", job.lossy)]
  | .photo p =>
    let gray := p.space = .gray
    [("a photo has brightness and two colors with 8 bits", p.bits = 8 && (p.space = .ycc || gray)),
     ("only files for new programs have no colors", !gray || job.format = .jpeg)]

/-- Does a file keep all rules of its format, also those that our readers don't need? -/
def Format.strict (format : Format) (t : Trusted) (f : File) : Bool :=
  if format = .avif then t.strict f else (Spec.strict f).isOk

/-- What every result needs, also if the source is damaged. Then only its kind is sure. -/
def formClaims (t : Trusted) (job : Job) (target : Movie) (r : Result) : Claims :=
  let moving := r.frames > 1
  let from' (test : Kind → Bool) : Bool := (t.kind job.file).any test
  let times : List Nat := target.steps.map (·.time.floor.toNat)
  [("the file keeps all rules of its format", job.format.strict t r.file),
   ("the description of the result is complete", target.sound),
   ("the format is the one that was asked for", job.format.fits job.quality target &&
      r.format = target.kind.name && r.contentType = target.kind.type),
   ("the file has this size and number of frames", target.w = r.w && target.h = r.h && target.steps.length = r.frames),
   ("the result isn't larger than the box", job.width.all (r.w ≤ ·) && job.height.all (r.h ≤ ·)),
   ("the result isn't too large", job.holds r.w r.h r.frames && (!moving || r.file.size ≤ mostAnimation)),
   ("the picture isn't turned any more", target.orientation = 1),
   ("only animations say that they move", target.animated = moving && !target.cover),
   ("a still picture fills everything", moving || target.steps.all fun s => s.place = ⟨0, 0, r.w, r.h⟩),
   ("a frame stays where it is", target.steps.all (·.after = .keep)),
   ("only animations become animations", !moving || from' Kind.moves),
   ("each frame has a time for such a file", !moving || (target.steps.zip times).all fun (s, ms) =>
      s.time = (ms : Rat) && ms ≤ mostTime && job.format.time ms = ms),
   ("it plays as often as such a file can say", !moving || target.plays.all (· ≤ job.format.mostPlays times.sum)),
   -- The profile of a source is for its colors, so it would be wrong for a file without any.
   ("a photo with a color profile has colors", target.profile.isNone || target.steps.all fun s => match s.image with
      | .photo p => p.space ≠ .gray
      | _ => true),
   ("a color profile comes from a file that can have one", target.profile.isNone || from' (carries · job.format moving))] ++
  target.steps.flatMap (·.image.claims job)

/-- Browsers show a frame of up to so many milliseconds for 100 ms. -/
def briefFrame : Nat := 10

/-- The steps of a file, one for each of these times. If nothing changes, a longer frame can stay for several frames of the source:
    then this is what it shows for the first time, and for each other time a step with a transparent pixel, which keeps the screen. All of these times
    are longer than `briefFrame`, so a browser shows each picture at the same moment as with a frame for each time. -/
def spread : List Step → List Nat → List Step
  | s :: steps, ms :: times =>
    if briefFrame < ms && (ms : Rat) + briefFrame < s.time then
      { s with time := ms } :: spread ({ place := ⟨0, 0, 1, 1⟩, image := .pixels (.make 1 1 fun _ _ => default), front := true, time := s.time - ms } :: steps) times
    else s :: spread steps times
  | steps, _ => steps

/-- The result of a job with a step for each frame of the source -/
def Movie.during (target : Movie) (job : Job) (source : Movie) : Movie :=
  if source.steps.length > 1 then { target with steps := spread target.steps (job.format.times source) } else target

/-- What it needs besides the right pixels, if there is a source. The steps of `target` are those of `during`. -/
def fileClaims (job : Job) (source target : Movie) (r : Result) : Claims :=
  let moving := source.steps.length > 1
  let times := job.format.times source
  [("the description of the source is complete", source.sound),
   ("the source isn't too large", job.allowed source),
   ("the size is right", (r.w, r.h) = job.size source),
   ("all frames together aren't too large", !moving || job.together source),
   ("each frame of the source is there", target.steps.length = source.steps.length),
   ("each frame has its time", !moving || target.steps.map (·.time) = times.map fun (ms : Nat) => (ms : Rat)),
   ("it plays as often", !moving || target.plays = source.plays.map (min (job.format.mostPlays times.sum))),
   ("it keeps the color profile", keepsProfile target.profile (job.profile source))]

/-- All that has to be true for a result, and for the pictures between both files -/
def claims (t : Trusted) (job : Job) (source target : Movie) (b : Between) (r : Result) : Claims :=
  formClaims t job target r ++
  let target := target.during job source
  fileClaims job source target r ++
  (match source.steps with
    | [{ image := .photo p, .. }] => p.claims job.lossy b
    | _ => [("only photos have samples", b.parts.isEmpty)]) ++
  reductionClaims job source r.w r.h b ++
  if job.lossy && job.format ≠ .avif then
    match target.animated, target.steps with
    | false, [s] => s.image.lossy job.quality source b
    | _, steps => screenClaims job.quality (shownScreens steps (.make r.w r.h fun _ _ => some (.solid 0 0 0, 0))) b.reduced b.screens
  else stepClaims t job target.steps b.reduced (.make r.w r.h fun _ _ => default)

end Kotsubu.Spec
