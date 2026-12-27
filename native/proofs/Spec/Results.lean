import Spec.Between
import Spec.Pieces
import Spec.Strict

/-! # From smaller pictures to a result

A lossless result has exactly the reduced pictures. JPEG and lossy WebP files have levels
instead, and each of them has to be right (Lossy.lean). A frame of an animation may leave
out what stays the same, and in a lossy file also changes that are too small to see. -/

namespace Kotsubu.Spec

/- ---- What a lossy file has to keep ---- -/

/-- A color that a lossy file has to keep, and how much it counts for a value that several
    pixels share -/
structure Wanted where
  color : Light
  share : Nat := 1
  deriving DecidableEq

/-- What a lossy WebP file has to keep of every pixel, in whole macroblocks of 16 × 16.
    Behind the edges, the last row and column go on. That is for the brightness: see `coloring` for
    the colors. Nobody sees the color of a transparent pixel, so there is nothing to keep. A
    translucent one counts by its alpha, in 32 steps: without that, a pixel that nobody notices
    would change the color of an opaque one next to it, because 2 × 2 pixels share their color. -/
def seen (p : Picture) : Grid (Option Wanted) :=
  .make ((p.w + 15) / 16 * 16) ((p.h + 15) / 16 * 16) fun x y =>
    let c := p.nearest x y
    if c.a = 0 then none else some { color := .solid c.r.toNat c.g.toNat c.b.toNat, share := (c.a.toNat + 7) / 8 }

/-- What a JPEG file has to keep of these pixels. JPEG has no alpha, so the picture is in
    front of white, with 8 bits again. If `per` × `per` pixels share a value, the last group can
    have some outside of the picture. There the last column and row go on. -/
def printedOn (p : Picture) (per : Nat) : Grid (Option Wanted) :=
  let white : Grid Light := p.map fun c => (c.light.over (.solid 255 255 255)).color.light
  .make ((p.w + per - 1) / per * per) ((p.h + per - 1) / per * per) fun x y => some { color := white.nearest x y }

/-- The pixels for which each value of a plane stands: `per` × `per` of them, without those that
    don't matter -/
def groups (pixels : Grid (Option Wanted)) (per : Nat) : Grid (List Wanted) :=
  .make (pixels.w / per) (pixels.h / per) fun x y =>
    (List.range (per * per)).filterMap fun i => pixels.at (per * x + i % per) (per * y + i / per)

/-- The pixels for which each color of a lossy WebP file stands. In whole macroblocks, the last colors go
    on, and not the last pixels: the last color can have others in it, too. -/
def coloring (p : Picture) : Grid (List Wanted) :=
  let pixels := seen p
  let all := groups (.make ((p.w + 1) / 2 * 2) ((p.h + 1) / 2 * 2) pixels.at) 2
  .make (pixels.w / 2) (pixels.h / 2) all.nearest

/-- Does this plane stand for these pixels? Each value is the mean of its group, up to
    rounding. The conversion has coefficients with 15 or 16 bits, which changes the last step
    from 1 / 2 to 0.52 at most. Two groups side by side with the same pixels have the same
    value. -/
def stands (plane : Grid UInt8) (groups : Grid (List Wanted)) (channel : Light → Rat) : Bool :=
  plane.both (fun value group =>
    let all := (group.map (·.share)).sum
    let mean := total (group.map fun want => channel want.color * want.share) / all
    group.isEmpty || distance value.toNat mean ≤ 0.52) groups &&
  plane.calm (groups.map fun group => if group.isEmpty then none else some group)

/-- Where no pixel counts, a sample of the colors is free. But when a decoder changes colors smoothly, each sample
    gets into the 4 × 4 pixels around it. If somebody sees any of these, it is the mean of their colors, up to
    rounding, and each pixel counts by its alpha. So a pixel that nobody notices can't bring its color to others.
    `painted` has all pixels that somebody sees, and nothing else. Samples behind the picture don't matter. -/
def blends (cb cr : Grid UInt8) (groups : Grid (List Wanted)) (painted : Picture) : Bool :=
  everywhere ((painted.w + 1) / 2) ((painted.h + 1) / 2) fun x y =>
    let around : List (Nat × Nat × Int) := (List.range 16).filterMap fun i =>
      -- The square begins one pixel above the 2 × 2 pixels of the sample, and to the left of them.
      let (column, row) := (2 * x + i % 4, 2 * y + i / 4)
      if column = 0 || row = 0 then none else some (column - 1, row - 1, (painted.at (column - 1) (row - 1)).a.toNat)
    let isMean (plane : Grid UInt8) : Bool :=
      let own : Int := (plane.at x y).toNat
      let apart := around.map fun (column, row, alpha) => alpha * ((plane.at (column / 2) (row / 2)).toNat - own)
      2 * apart.sum.natAbs ≤ (around.map (·.2.2)).sum
    !(groups.at x y).isEmpty || (isMean cb && isMean cr)

/-- Are all levels of a square right for this plane of the source, which has all of its values? -/
def levelsRight (precision : Precision) (planes : List (Grid UInt8)) (piece : Piece) : Bool :=
  match planes[piece.plane]? with
  | some plane => piece.x + piece.side ≤ plane.w && piece.y + piece.side ≤ plane.h &&
    piece.right precision fun x y => (plane.at x y).toNat
  | none => false

/-- Whole squares of a plane: the last column and row go on. -/
def whole (side : Nat) (plane : Grid UInt8) : Grid UInt8 :=
  .make ((plane.w + side - 1) / side * side) ((plane.h + side - 1) / side * side) plane.nearest

/-- Are these the same planes, in whole squares with these sides? -/
def areWhole (targets planes : List (Grid UInt8)) (sides : List Nat) : Bool :=
  targets.length = 3 && (targets.zip (planes.zip sides)).all fun (target, plane, side) => target.both (· == ·) (whole side plane)

/- ---- WebP ---- -/

/-- Does nobody see what this pattern does? A pattern belongs to the samples where it isn't zero.
    For most of them, that is a square of 4 × 4 samples. Only the patterns of the second transform
    belong to all 16 × 16 pixels of a macroblock. -/
def Piece.unseen (p : Piece) (hides : Nat → Nat → Bool) (t : Term) : Bool :=
  (List.range (p.side * p.side)).all fun i => t.pattern[i]?.getD 0 = 0 || hides (p.x + i % p.side) (p.y + i / p.side)

/-- Are the levels of a square right, if they are left out for what nobody sees? A
    pattern that nobody sees has level 0. All others have the same precision as if everything was
    seen, also if only one of their samples is.

    This is about the samples before a decoder smooths the edges between squares. There, it mixes
    samples from both sides, so those that nobody sees can change up to three seen ones next to
    them. It only does this where the two sides hardly differ. One application across one edge changes
    each 8-bit sample by at most 1 / 4 of the inner edge limit plus 1 / 2, or 27 / 64 of the
    macroblock edge limit plus 1 (`subblockFilter_bounded` and `mbFilter_bounded` in Vp8Filter.lean).
    These bounds exclude subsequent passes and color enlargement. They depend on the quality and not on
    what is on the other side, so they are the same between two seen squares. -/
def levelsSeen (planes : List (Grid UInt8)) (hides : (plane x y : Nat) → Bool) (piece : Piece) : Bool :=
  let (unseen, others) := piece.terms.partition (piece.unseen (hides piece.plane))
  unseen.all (·.level = 0) && levelsRight webpPrecision planes { piece with terms := others }

/-- Lossy WebP: are planes and levels right for this picture? Nobody sees transparent pixels, and those
    which a frame only `keeps`. But the colors stand for the pixels that it keeps as well, because the
    seen pixels next to them have to be right. The brightness of kept pixels gets nowhere else, so it
    is free. All that nobody sees is left out in the frames of a `moving` picture. In a still one, that
    is so for macroblocks without any seen pixel, and in all others each level is right. -/
def Video.claims (v : Video) (moving : Bool) (want : Reduced) (keeps : Nat → Nat → Bool) (targets : List (Grid UInt8)) : Claims :=
  let hides (x y : Nat) : Bool := keeps x y || match want with | .pixels p => (p.at x y).a = 0 | .planes .. => false
  -- Behind the edges, the last row and column go on. A sample of a color stands for 2 × 2 pixels, and
  -- those around these get a part of it if colors change smoothly (`enlarged` in Colors.lean).
  let hidden (x y : Nat) : Bool := hides (min x (v.w - 1)) (min y (v.h - 1))
  let nothing (column row : Nat) : Bool := (List.range 256).all fun i => hidden (16 * column + i % 16) (16 * row + i / 16)
  let hidesSample (plane x y : Nat) : Bool :=
    -- Nothing gets a part of what is behind the edges.
    if plane = 0 then x ≥ v.w || y ≥ v.h || hidden x y else
      x ≥ v.u.w || y ≥ v.u.h || (List.range 16).all fun i => hidden (2 * x + i % 4 - 1) (2 * y + i / 4 - 1)
  [match want with
   | .pixels p =>
     let painted : Picture := .make p.w p.h fun x y => if keeps x y then default else p.at x y
     ("its planes stand for the pixels", match targets with
       | [y, cb, cr] =>
         let colors := coloring p
         stands y (groups (seen painted) 1) (·.ycc.video.y) && stands cb colors (·.ycc.video.cb) && stands cr colors (·.ycc.video.cr) &&
         blends cb cr colors painted
       | _ => false)
   | .planes y cb cr => ("its planes are the reduced ones", match targets with
     | [light, u, v] =>
       let light := Grid.make light.w light.h fun i j => if hidden i j then y.nearest i j else light.at i j
       areWhole [light, u, v] [y, cb, cr] [16, 8, 8]
     | _ => false),
   ("each level is right", (List.range v.macroblocks.h).all fun row => (List.range v.macroblocks.w).all fun column =>
      let m := v.macroblocks.at column row
      (m.pieces column row).all (if moving || nothing column row then levelsSeen targets hidesSample
        else levelsRight webpPrecision targets))]

/- ---- JPEG ---- -/

/-- The brightness for which the levels of a JPEG file stand. Only white and black samples can be
    different from those of the picture: `behind` says how much whiter or blacker they are. -/
def pushed (plane behind : Grid UInt8) (x y : Nat) : Rat :=
  let value : Rat := (plane.at x y).toNat
  let more : Rat := (behind.at x y).toNat
  if value = 255 then value + more else if value = 0 then value - more else value

/-- A JPEG file can have only brightness. Decoders show it exactly like a file whose colors have no levels at all, because
    both colors are then 128 everywhere. So it's allowed if a file with these levels is right, and it's judged like
    that file. If every fourth pixel has a color, the brightness has twice as many samples in each direction. -/
def Photo.colored (p : Photo) (job : Job) : Photo :=
  match p.space, p.components with
  | .gray, [y] =>
    let per := if job.halvesColors then 2 else 1
    let squares (n : Nat) := (n + 8 * per - 1) / (8 * per)
    let color : Component := { across := 1, down := 1, steps := jpegSteps job.quality true
                               squares := .make (squares p.w) (squares p.h) fun _ _ => .replicate 64 0 }
    { p with space := .ycc, components := [{ y with across := per, down := per }, color, color] }
  | _, _ => p

/-- JPEG: are planes and levels right for this picture? If its colors have half the size, each
    value stands for 2 × 2 pixels. In whole squares, the last row and column of a plane go on: the
    values, and not the pixels. The fourth plane says how far white and black samples are behind these. -/
def Photo.holds (p : Photo) (want : Reduced) (targets : List (Grid UInt8)) : Claims :=
  let per := p.across
  let (targets, behind) := (targets.take 3, targets.drop 3)
  [match want with
   | .pixels want =>
     let plane (per : Nat) : Grid (List Wanted) :=
       let all := groups (printedOn want per) per
       .make ((all.w + 7) / 8 * 8) ((all.h + 7) / 8 * 8) all.nearest
     ("its planes stand for the pixels", match targets with
       | [y, cb, cr] => stands y (plane 1) (·.ycc.y) &&
         stands cb (plane per) (·.ycc.cb) && stands cr (plane per) (·.ycc.cr)
       | _ => false)
   | .planes y cb cr => ("its planes are the reduced ones", areWhole targets [y, cb, cr] [8, 8, 8]),
   ("samples are only a bit behind white and black", match targets, behind with
     | y :: _, [behind] => (y.w, y.h) = (behind.w, behind.h) && behind.values.all (·.toNat ≤ mostBehind)
     | _, _ => false),
   ("each level is right", match targets, behind with
     | y :: _, [behind] => p.pieces.all fun piece =>
       if piece.plane = 0 then piece.x + piece.side ≤ y.w && piece.y + piece.side ≤ y.h && piece.right jpegPrecision (pushed y behind)
       else levelsRight jpegPrecision targets piece
     | _, _ => false)]

/- ---- The steps of a result ---- -/

/-- A part of a plane or picture -/
def Grid.cut [Inhabited α] (g : Grid α) (r : Rect) : Grid α := .make r.w r.h fun x y => g.at (r.x + x) (r.y + y)

/-- A part of a reduced picture. In a smaller part of planes, a color stands for 2 × 2 pixels. -/
def Reduced.cut (p : Reduced) (r : Rect) : Reduced :=
  match p with
  | .pixels p => .pixels (p.cut r)
  | .planes y cb cr =>
    let half : Rect := ⟨r.x / 2, r.y / 2, (r.w + 1) / 2, (r.h + 1) / 2⟩
    if (r.w, r.h) = (y.w, y.h) then p else .planes (y.cut r) (cb.cut half) (cr.cut half)

/-- Does this part begin with whole colors? If it ends in the middle of one, the other pixels of
    this color stay on the screen, so it's the same as before. -/
def Reduced.aligned (p : Reduced) (r : Rect) : Bool :=
  match p with
  | .pixels _ => true
  | .planes .. => r.x % 2 = 0 && r.y % 2 = 0

/-- Is this pixel the same in both pictures? -/
def Reduced.same (p q : Reduced) (x y : Nat) : Bool :=
  match p, q with
  | .pixels p, .pixels q => (p.at x y).same (q.at x y)
  | .planes light cb cr, .planes light' cb' cr' => light.at x y = light'.at x y &&
    cb.at (x / 2) (y / 2) = cb'.at (x / 2) (y / 2) && cr.at (x / 2) (y / 2) = cr'.at (x / 2) (y / 2)
  | _, _ => false

/-- The alpha of a pixel. Planes are opaque. -/
def Reduced.alpha : Reduced → (x y : Nat) → Rat
  | .pixels p, x, y => (p.at x y).a.toNat
  | .planes .., _, _ => 255

def Image.alpha : Image → (x y : Nat) → Rat
  | .pixels p, x, y => (p.at x y).a
  | .video v, x, y => match v.alpha with | some alpha => (alpha.at x y).toNat | none => 255
  | .photo _, _, _ => 255

/-- How far what is on the screen may be from the new picture, so that a lossy animation can leave it
    there. These are levels of brightness and colors in the range of video. -/
structure Slack where
  /-- For the brightness of each pixel, and for both of its colors if they are known -/
  each : Rat
  /-- For the mean brightness of 8 × 2 pixels -/
  mean : Rat
  /-- For the mean of 2 × 2 pixels, or a color in planes, which belongs to as many -/
  color : Rat
  /-- For the mean color of 8 × 2 pixels -/
  colorMean : Rat

/-- All of it comes from the step for waves of brightness, so it's less than what this quality loses
    anyway. Noise, and what an earlier encoder has left, are waves around the same mean. A shadow, a
    slow fade or an area with a new color change the mean, and people see that much sooner. -/
def slackOf (quality : Nat) : Slack :=
  let step : Rat := (stepsOf quality).waves
  { each := step / 4, mean := step / 48, color := step / 8, colorMean := step / 32 }

/-- Is each value close to the new one? -/
def Grid.near (most : Rat) (now old : Grid Rat) : Bool := now.both (fun a b => distance a b ≤ most) old

/-- Is the mean of each 8 × 2 values close to the new one? The last column and row go on. -/
def Grid.level (most : Rat) (now old : Grid Rat) : Bool :=
  let sum (g : Grid Rat) (i j : Nat) : Rat := total ((List.range 16).map fun k => g.nearest (8 * i + k % 8) (2 * j + k / 8))
  everywhere ((now.w + 7) / 8) ((now.h + 1) / 2) fun i j => distance (sum now i j) (sum old i j) ≤ 16 * most

/-- The means of 2 × 2 values. The last column and row go on. -/
def Grid.pairs (g : Grid Rat) : Grid Rat := .make ((g.w + 1) / 2) ((g.h + 1) / 2) fun x y =>
  total ((List.range 4).map fun k => g.nearest (2 * x + k % 2) (2 * y + k / 2)) / 4

/-- Is the mean of four values in a row close to the new one? At the end of a row, there can be fewer. -/
def Grid.levelInRows (most : Rat) (now old : Grid Rat) : Bool :=
  everywhere ((now.w + 3) / 4) now.h fun i y =>
    let places := (List.range' (4 * i) 4).filter (· < now.w)
    let sum (g : Grid Rat) : Rat := total (places.map fun x => g.at x y)
    distance (sum now) (sum old) ≤ places.length * most

/-- The brightness and both colors of each pixel. Nobody sees the color of a transparent one, so it counts as
    black. -/
def Picture.video (p : Picture) : List (Grid Rat) :=
  let all := p.map fun c => (if c.a = 0 then Light.solid 0 0 0 else .solid c.r.toNat c.g.toNat c.b.toNat).ycc.video
  [all.map (·.y), all.map (·.cb), all.map (·.cr)]

/-- Does the `old` picture look like the one of `now`? Brightness and both colors have limits for each pixel,
    because in a mean, the change of one pixel could make up for that of the next one. The means of 2 × 2
    and of 8 × 2 pixels have smaller ones. In planes, each color is already such a mean of 2 × 2 pixels, and nobody
    knows more about it. So it only has the limits for means. In pixels, alpha stays the same, too, and the code
    has coefficients of 13 bits, which changes a limit by less than 1 / 50. -/
def Reduced.looks (s : Slack) (now old : Reduced) : Bool :=
  match now, old with
  | .pixels p, .pixels q =>
    p.both (fun a b => a.a = b.a) q &&
    ((p.video.zip q.video).zip [s.mean, s.colorMean, s.colorMean]).all fun ((c, c'), mean) =>
      c.near (s.each + 1 / 50) c' && c.pairs.near (s.color + 1 / 50) c'.pairs && c.level (mean + 1 / 50) c'
  | .planes y u v, .planes y' u' v' =>
    let numbers (g : Grid UInt8) : Grid Rat := g.map fun x => (x.toNat : Rat)
    (numbers y).near s.each (numbers y') && (numbers y).pairs.near s.color (numbers y').pairs && (numbers y).level s.mean (numbers y') &&
    [(u, u'), (v, v')].all fun (c, c') => (numbers c).near s.color (numbers c') && (numbers c).levelInRows s.colorMean (numbers c')
  | _, _ => false

/-- May the screens stand for the pictures `shown`? Each one looks like the new picture of its own time.
    So it doesn't matter how long something stays, and small changes don't add up. A pixel only has its
    new value, or the one that it had before. -/
def shownClaims (s : Slack) : (now shown : List Reduced) → (last : Reduced) → Claims
  | [], [], _ => []
  | p :: now, q :: shown, last =>
    let (w, h) := match p with | .pixels p => (p.w, p.h) | .planes y .. => (y.w, y.h)
    [("what an animation leaves out is too small to see", p.looks s q),
     ("a pixel is the new one or the one before", everywhere w h fun x y => q.same p x y || q.same last x y)] ++
    shownClaims s now shown q
  | _, _, _ => [("there is a screen for each picture", false)]

/-- Does this step of a result change its screen so that it stands for the picture `now`? It
    `keeps` what is there with transparent pixels in front of it. This and all outside of its
    place stands for the `last` picture, which is the same there. Everything else is in the file,
    exactly or as well as the quality allows, and hides what was there before.

    A lossy result may still store a picture without losses, because this often takes fewer
    bytes for drawings. If the writer has made both files of a still picture, it takes the
    lossless one if that is at most 1.05 times as large as the other one. If only planes were
    reduced, a picture without losses has their colors.

    This is about the samples in the file. A color belongs to 2 × 2 pixels, and most programs
    smooth it, but only within a frame. So along its sides, they mix a pixel with a quarter
    less of the color behind the side than in a frame that goes on there. -/
def Step.claims (s : Step) (t : Trusted) (job : Job) (moving : Bool) (last now : Reduced) (targets : List (Grid UInt8)) : Claims :=
  let place := s.place
  let want := now.cut place
  let keeps (x y : Nat) : Bool := s.front && s.image.alpha x y = 0
  let others (right : Nat → Nat → Bool) : Bool := everywhere place.w place.h fun x y => keeps x y || right x y
  let (w, h) := match now with | .pixels p => (p.w, p.h) | .planes y .. => (y.w, y.h)
  [("a frame begins with whole colors", now.aligned place),
   ("what stays on the screen doesn't change in the source", everywhere w h fun x y =>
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
    let pixels : Picture := p.map Light.color
    let shown : Grid UInt8 := .make place.w place.h fun x y => if keeps x y then 0 else 255
    [none, ("a lossless result has the colors of the planes",
      p.both (fun light c => light = c.light) pixels && pixels.develops (videoSamples y u v false) shown videoShade)]
  | .video v, want => alpha :: v.claims moving want keeps targets
  | .photo p, want => (p.colored job).holds want targets

/-- The brightness and colors of all pixels that a frame without losses paints, and what it
    paints for them -/
def Step.paints (s : Step) (now : Reduced) : List ((UInt8 × UInt8 × UInt8) × Color) :=
  match s.image, now.cut s.place with
  | .pixels p, .planes y u v => (List.range (p.w * p.h)).filterMap fun i =>
    let (x, j) := (i % p.w, i / p.w)
    let color := (p.at x j).color
    if s.front && color.a = 0 then none else some ((y.at x j, u.at (x / 2) (j / 2), v.at (x / 2) (j / 2)), color)
  | _, _ => []

/-- Does the same key always have the same value? -/
def alike [BEq α] [Hashable α] [BEq β] (pairs : List (α × β)) : Bool :=
  let values : Std.HashMap α β := .ofList pairs
  pairs.all fun (key, value) => values[key]? == some value

#guard alike [(1, 'a'), (2, 'a'), (1, 'a')] && !alike [(1, 'a'), (2, 'a'), (1, 'b')]

/-- The same for all steps -/
def stepClaims (t : Trusted) (job : Job) (moving : Bool) : List Step → List Reduced → List (List (Grid UInt8)) → (last : Reduced) → Claims
  | [], [], targets, _ => [("there are planes for the frames only", targets.isEmpty)]
  | s :: steps, now :: others, targets, last =>
    s.claims t job moving last now (targets.headD []) ++ stepClaims t job moving steps others targets.tail now
  | _, _, _, _ => [("the result has all frames", false)]

/- ---- Everything else in a result ---- -/

/-- When the frames of an animation are over, in whole milliseconds after its start. Only these
    ends are rounded to whole numbers, so the errors don't add up.

    A PNG file has a fraction of a second for each frame, and a program can't add them exactly.
    It adds multiples of 2^-24 ms, so a sum of 1000 times is precise enough. -/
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
    let gray := p.space = .gray
    [("a photo has brightness and two colors with 8 bits", p.bits = 8 && (p.space = .ycc || gray)),
     ("only files for new programs have no colors", !gray || job.format = .jpeg),
     ("its colors have the right size", p.components.map (fun c => (c.across, c.down)) =
        if gray then [(1, 1)] else [(per, per), (1, 1), (1, 1)]),
     ("the steps are those of the quality", (p.colored job).components.map (·.steps) =
        [jpegSteps job.quality false, jpegSteps job.quality true, jpegSteps job.quality true])]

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

/-- What it needs besides the right pixels, if there is a source -/
def fileClaims (job : Job) (source target : Movie) (r : Result) : Claims :=
  let moving := source.steps.length > 1
  let times := job.format.times source
  [("the description of the source is complete", source.sound),
   ("the source isn't too large", job.allowed source),
   ("the size is right", (r.w, r.h) = job.size source),
   ("all frames together aren't too large", !moving || job.together source),
   ("the number of frames is right", r.frames = source.steps.length),
   ("each frame has its time", !moving || target.steps.map (·.time) = times.map fun (ms : Nat) => (ms : Rat)),
   ("it plays as often", !moving || target.plays = source.plays.map (min (job.format.mostPlays times.sum))),
   ("it keeps the color profile", target.profile = job.profile source)]

/-- All that has to be true for a result, and for the pictures between both files -/
def claims (t : Trusted) (job : Job) (source target : Movie) (b : Between) (r : Result) : Claims :=
  let blank : Reduced := .pixels (.make r.w r.h fun _ _ => default)
  let shown := if b.shown.isEmpty then b.reduced else b.shown
  formClaims t job target r ++ fileClaims job source target r ++
  (match source.steps with
    | [{ image := .photo p, .. }] => p.claims job.lossy b
    | _ => [("only photos have samples", b.parts.isEmpty)]) ++
  reductionClaims job source r.w r.h b ++
  (if b.shown.isEmpty then [] else
    ("only lossy WebP animations leave changes out", target.animated && job.format = .webp && job.lossy) ::
    shownClaims (slackOf job.quality) b.reduced b.shown blank) ++
  -- Often, several colors have the same brightness and colors. If frames without losses had
  -- different ones of them, transparent pixels could give a texture to something flat.
  [("the same brightness and colors always become the same color",
      alike ((target.steps.zip shown).flatMap fun (s, now) => s.paints now))] ++
  stepClaims t job target.animated target.steps shown b.targets blank

end Kotsubu.Spec
