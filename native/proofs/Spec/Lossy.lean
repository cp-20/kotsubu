import Spec.Colors

/-! # How our writers choose the levels of a lossy file

**No result has to keep these rules.** Loss.lean says when a lossy picture is right, whoever has written it. This file is about our own
writers, and the proofs about them use it. Loss.lean only takes `allowance`, `standardSteps` and `cosines` from here.

JPEG and lossy WebP do the same. They cut brightness and colors into small
squares, and predict each one, from its neighbours or as a middle gray. What the
prediction misses is a sum of patterns: waves with different directions and
lengths, each with a number for its strength. A file only has room for whole
multiples of a step for each pattern: its *level*. The quality chooses these
steps, and larger ones make smaller files.

Rounding strengths to whole steps is what saves bytes. **No strength in our files is further from the
exact one than a part of a step.** A JPEG level is the nearest one, up to the precision of a
transform, or 0 if the strength is less than 3 / 4 of a step. In
WebP files, a level is right if it's not further away than 0.55 steps, and never further from
zero than the nearest one. Short waves of brightness are hard to see and cost many bits. So the
level of such a wave can also be 0 if it's a little stronger, but always weaker than a whole step.
Waves of colors keep 0.55: they stand for twice as many pixels in each direction, so they are twice as
long and easy to see, and the errors of colors cost more quality than their bits would save.

So these rules say how much a square of samples can lose at most. If two levels are both near
enough, they don't say which one is better. A picture also loses something before that,
when it becomes brightness and colors, and a decoder of WebP smooths the edges
of squares. Spec/Meaning.lean says what the distances mean for samples. -/

namespace Kotsubu.Spec

/-- One pattern in a square, and how strong it is there -/
structure Term where
  /-- Its values for all pixels, row by row -/
  pattern : Array Rat
  step : Nat
  level : Int
  /-- How short the waves of a pattern are: the number of half waves from left to right, and from top to
      bottom. 0 for means, and in WebP files also for all patterns of colors and averages -/
  waves : Nat := 0

/-- A square of samples as its file has it: a prediction, and what to add -/
structure Piece where
  /-- 0 for brightness, 1 and 2 for colors -/
  plane : Nat
  x : Nat
  y : Nat
  side : Nat
  prediction : Array Rat
  terms : List Term

def dot (a b : Array Rat) : Rat := total (a.zipWith (· * ·) b).toList

/-- How strong a pattern is in a square: no other multiple of this pattern is
    closer to it. All patterns of a square are at right angles to each other. So
    the strength of one doesn't depend on the others, and the sum of all of them
    is the square. -/
def strength (pattern square : Array Rat) : Rat := dot square pattern / dot pattern pattern

/-- The samples which the file stands for, before a decoder rounds them -/
def Piece.samples (p : Piece) : Array Rat :=
  p.terms.foldl (init := p.prediction) fun sum t =>
    if t.level = 0 then sum else sum.zipWith (· + ·) (t.pattern.map (· * (t.level * t.step)))

/-- How far a level may be from the exact strength, in units of strength. The nearest level would
    be up to step / 2 away. -/
structure Precision where
  /-- if the level is nearer to zero than the exact strength -/
  below : Term → Rat
  /-- if it's further away from zero -/
  above : Term → Rat

/-- Is a level right if the exact strength is this much larger than what the level stands for? -/
def Precision.allows (precision : Precision) (t : Term) (apart : Rat) : Bool :=
  if t.level = 0 then -precision.below t ≤ apart && apart ≤ precision.below t
  else if 0 < t.level then -precision.above t ≤ apart && apart ≤ precision.below t
  else -precision.below t ≤ apart && apart ≤ precision.above t

/-- Are all levels of this square right for these samples of the source? -/
def Piece.right (p : Piece) (precision : Precision) (source : Nat → Nat → Rat) : Bool :=
  let square := Array.ofFn fun i : Fin (p.side * p.side) =>
    source (p.x + i % p.side) (p.y + i / p.side) - p.prediction[i.val]?.getD 0
  p.terms.all fun t =>
    precision.allows t (strength t.pattern square - t.level * t.step)

/- ---- WebP ---- -/

/-- The steps of a VP8 picture. The mean brightness of the 16 squares in a
    macroblock can have patterns of its own: the second transform. -/
structure Steps where
  mean : Nat
  waves : Nat
  secondMean : Nat
  secondWaves : Nat
  colorMean : Nat
  colorWaves : Nat
  deriving Repr, DecidableEq, Inhabited

/-- RFC 6386, 14.1 -/
def meanSteps : Array Nat := #[
  4, 5, 6, 7, 8, 9, 10, 10, 11, 12, 13, 14, 15, 16, 17, 17, 18, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 25, 25, 26, 27,
  28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 46, 47, 48, 49, 50, 51, 52, 53, 54,
  55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 76, 77, 78, 79, 80, 81, 82,
  83, 84, 85, 86, 87, 88, 89, 91, 93, 95, 96, 98, 100, 101, 102, 104, 106, 108, 110, 112, 114, 116, 118, 122, 124, 126,
  128, 130, 132, 134, 136, 138, 140, 143, 145, 148, 151, 154, 157]

/-- RFC 6386, 14.1 -/
def waveSteps : Array Nat := #[
  4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34,
  35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 60, 62, 64, 66, 68,
  70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104, 106, 108, 110, 112, 114, 116, 119, 122,
  125, 128, 131, 134, 137, 140, 143, 146, 149, 152, 155, 158, 161, 164, 167, 170, 173, 177, 181, 185, 189, 193, 197,
  201, 205, 209, 213, 217, 221, 225, 229, 234, 239, 245, 249, 254, 259, 264, 269, 274, 279, 284]

/-- The place in these tables for a quality: 127 · (1 - ∛x), rounded down.
    x is quality / 150 below 75, and 2 · quality / 100 - 1 from there on. This is
    libwebp's rule. -/
def placeOf (quality : Nat) : Nat :=
  let x : Rat := if quality < 75 then quality / 150 else 2 * quality / 100 - 1
  ((List.range 128).filter fun n => x * 127 ^ 3 ≤ (127 - n : Nat) ^ 3).getLastD 0

/-- RFC 6386, 14.1 and 9.6: the format derives the steps from places in its tables. Errors of a
    mean are easy to see, because they make edges between squares. So means have much finer steps
    than in libwebp: those of 15 places before, the most that the format allows, and 8 places for
    the averages of a whole macroblock. This pays for waves with steps that are up to two places
    coarser, except for the best qualities.

    A still photo that comes from a JPEG or a lossy WebP file has errors already. If its planes are kept until here, its waves have
    steps up to two places coarser again. Its means are still finer than its waves, but hardly below 7 levels.

    In a still picture with many colored edges, from Q80 to Q90, the writer moves shared colors, so that they show as much light as the
    source has. This looks better, so all steps can be `more` places coarser: up to 2, or 1 for such a photo. -/
def usualPlace (quality : Nat) (photo : Bool := false) (more : Nat := 0) : Nat :=
  let place := placeOf quality
  let place := min 127 (place + min 2 ((place - 5) / 4))
  min 127 ((if photo then min 127 (place + min 2 (place / 10)) else place) + more)

/-- The steps of this place, where those for means are so many places before it -/
def stepsAt (place finer : Nat) : Steps :=
  let second := (finer + 1) / 2
  let waves := waveSteps[place]!
  { mean := meanSteps[place - finer]!, waves
    secondMean := 2 * meanSteps[place - second]!, secondWaves := max 8 (waveSteps[place - second]! * 155 / 100)
    colorMean := meanSteps[min 117 (place - finer)]!, colorWaves := waves }

/-- How many places the steps for means are before those for waves -/
def finerMeans (quality : Nat) (photo : Bool := false) : Nat :=
  if photo then max 8 (min 15 (usualPlace quality photo - 3)) else 15

def stepsOf (quality : Nat) (photo : Bool := false) (more : Nat := 0) : Steps :=
  stepsAt (usualPlace quality photo more) (finerMeans quality photo)

-- Even with 2 more places, no wave has a step that is more than 2 units or 10 % coarser.
#guard (List.range 100).all fun quality => (stepsOf quality false 2).waves ≤ (stepsOf quality).waves + max 2 ((stepsOf quality).waves / 10)
#guard [stepsOf 80 false 1, stepsOf 80 false 2, stepsOf 90 false 1, stepsOf 90 false 2, stepsOf 90 true 1].map (·.waves) = [26, 27, 15, 16, 16]

-- No step for a mean is coarser than libwebp's, and no wave has one that is more than a tenth and a unit coarser.
#guard (List.range 100).all fun quality =>
  let (ours, place) := (stepsOf quality, placeOf quality)
  ours.mean ≤ meanSteps[place]! && ours.secondMean ≤ 2 * meanSteps[place]! && ours.colorMean ≤ meanSteps[place - 2]! &&
  ours.secondWaves ≤ max 8 (waveSteps[place]! * 155 / 100) && 10 * ours.waves ≤ 11 * waveSteps[place]! + 10

-- For photos, no step is finer than for other pictures, no wave has one that is more than 2 units or 7 % coarser, and up to Q90, means have at
-- least 7 levels. At Q80, only the place is another one.
#guard (List.range 100).all fun quality =>
  let (photo, other) := (stepsOf quality true, stepsOf quality)
  other.mean ≤ photo.mean && other.secondMean ≤ photo.secondMean && other.waves ≤ photo.waves && photo.waves ≤ other.waves + max 2 (other.waves * 7 / 100) &&
  (90 < quality || 7 ≤ photo.mean)
#guard [stepsOf 80, stepsOf 80 true, stepsOf 90, stepsOf 90 true].map (fun s => (s.waves, s.mean, s.secondMean)) = [(25, 10, 32), (27, 11, 34), (14, 4, 12), (15, 7, 20)]

/-- A flat square whose color is between two coarse steps would get a tint, which is easy to see. So where the means of colors have
    steps of 12 or more, such a square can belong to another segment with these steps (RFC 6386, 9.3): the place is 22, and the means
    are as fine as usual. The filter stays the same. -/
def flatSteps : Steps :=
  { mean := meanSteps[22 - 15]!, waves := waveSteps[22]!
    secondMean := 2 * meanSteps[22 - 8]!, secondWaves := max 8 (waveSteps[22 - 8]! * 155 / 100)
    colorMean := meanSteps[22 - 15]!, colorWaves := waveSteps[22]! }

def hasFlatSteps (quality : Nat) (photo : Bool := false) (more : Nat := 0) : Bool := 12 ≤ (stepsOf quality photo more).colorMean

-- They are never coarser than the usual ones, and without more places, there are none from Q80 on.
#guard (List.range 100).all fun quality => [true, false].all fun photo =>
  let (flat, usual) := (flatSteps, stepsOf quality photo)
  hasFlatSteps quality photo == (quality < if photo then 80 else 79) && (!hasFlatSteps quality photo ||
    flat.mean ≤ usual.mean && flat.waves ≤ usual.waves && flat.secondMean ≤ usual.secondMean && flat.secondWaves ≤ usual.secondWaves &&
    flat.colorMean ≤ usual.colorMean && flat.colorWaves ≤ usual.colorWaves)

/-- Errors are easy to see next to a weak pattern and in the dark, and hide in a strong one. So in a still picture, a macroblock can also
    belong to a segment with finer steps, or to one with coarser ones. Their waves have the smallest step that is at least 27 / 32 of the
    usual one, and the largest that is at most 37 / 32 of it. -/
def finerSteps (quality : Nat) (photo : Bool := false) (more : Nat := 0) : Steps :=
  let usual := usualPlace quality photo more
  stepsAt (((List.range 128).find? fun n => 27 * waveSteps[usual]! ≤ 32 * waveSteps[n]!).getD usual) (finerMeans quality photo)

def coarserSteps (quality : Nat) (photo : Bool := false) (more : Nat := 0) : Steps :=
  let usual := usualPlace quality photo more
  stepsAt (((List.range 128).filter fun n => 32 * waveSteps[n]! ≤ 37 * waveSteps[usual]!).getLastD usual) (finerMeans quality photo)

#guard [finerSteps 80, stepsOf 80, coarserSteps 80, finerSteps 90, stepsOf 90, coarserSteps 90].map (·.waves) = [22, 25, 28, 12, 14, 16]

/-- The strength of the filter that smoothes the edges of all squares after
    decoding (RFC 6386, 15): about 0.8 · waves / 4. Fine steps for means leave weaker edges. Finer and coarser steps have their own. -/
def filterFor (steps : Steps) : Nat :=
  let level := steps.waves / 4 * 200 / 256
  if level < 2 then 0 else min 63 level

def filterOf (quality : Nat) (photo : Bool := false) (more : Nat := 0) : Nat := filterFor (stepsOf quality photo more)

/-- Our encoder takes the nearest level, or the smaller one of two if that is hardly further away: up
    to 0.55 steps. For brightness, a wave of length 1 also has this limit for level 0, and each shorter one
    has 0.08 more, up to 0.95 for the shortest.

    With `effort: "small"`, waves of brightness need to be stronger for a level: 0.6 steps instead of 0.55 for a wave of
    length 1, so up to 1.0 for the shortest. (The encoder takes 0.565 for small pictures.) Nothing else changes.

    Instead of dividing by 4 · step, the encoder multiplies with 2^15 / (4 · step), rounded to a whole number.
    So quotients can be wrong by step / 2^14 of them. That makes a difference for large steps, also for the
    strength at which the next level begins: (level + 0.55) · step. The transform is precise to 0.52, and the
    encoder rounds its numbers for 0.05 steps, too. The proof of lossy_steps() in formulas.mjs shows for all
    steps and strengths that 0.62 is enough for these. -/
def webpPrecision (small : Bool := false) : Precision :=
  let limit (t : Term) : Rat := if t.level = 0 && t.waves > 0 then (if small then 0.6 else 0.55) + 0.08 * ((t.waves - 1 : Nat) : Rat) else 0.55
  let rest (t : Term) (part : Rat) : Rat := (t.level.natAbs + part) * t.step ^ 2 / 2 ^ 14 + 0.62
  { below := fun t => limit t * t.step + rest t 0.55
    above := fun t => t.step / 2 + rest t 0 }

-- A strength may be left out up to this limit. It is less than the step of 40, and with "small" the shortest wave has just this step.
#guard (List.range 7).map (fun waves => webpPrecision.below { pattern := #[], step := 40, level := 0, waves } - 0.62 - 0.55 * 40 ^ 2 / 2 ^ 14) =
  [22, 22, 25.2, 28.4, 31.6, 34.8, 38]
#guard (List.range 7).map (fun waves =>
    (webpPrecision (small := true)).below { pattern := #[], step := 40, level := 0, waves } - 0.62 - 0.55 * 40 ^ 2 / 2 ^ 14) =
  [22, 24, 27.2, 30.4, 33.6, 36.8, 40]
-- Other levels have the same limits for each effort.
#guard (List.range 7).all fun waves => let t : Term := { pattern := #[], step := 40, level := 1, waves }
  (webpPrecision (small := true)).below t = webpPrecision.below t && (webpPrecision (small := true)).above t = webpPrecision.above t
-- The encoder really leaves this strength out. It multiplies with 44 instead of 44.28 there.
#guard webpPrecision.allows { pattern := #[], step := 185, level := 0, waves := 1 } 102.38
#guard !webpPrecision.allows { pattern := #[], step := 185, level := 0, waves := 1 } 103.6

/- ---- JPEG ---- -/

/-! The steps for libjpeg's 100 percent, in rows. The format leaves them to the encoder. Of all that we compared, these give the
    smallest files that look equally good. A color stands for 2 × 2 pixels below quality 90, and needs other steps there. -/

/-- Brightness, times 4 -/
def brightnessTable : Array Nat := #[
  49, 59, 76, 98, 121, 141, 153, 151, 59, 72, 89, 109, 130, 147, 156, 151,
  76, 89, 106, 125, 144, 159, 166, 159, 98, 109, 125, 143, 161, 175, 180, 173,
  121, 130, 144, 161, 178, 191, 197, 189, 141, 147, 159, 175, 191, 205, 212, 206,
  153, 156, 166, 180, 197, 212, 221, 219, 151, 151, 159, 173, 189, 206, 219, 222]

/-- Halved colors, below quality 90, times 4 -/
def colorTable : Array Nat := #[
  45, 54, 72, 91, 111, 135, 163, 199, 54, 71, 89, 108, 127, 148, 172, 204,
  72, 89, 107, 123, 139, 156, 177, 205, 91, 108, 123, 136, 149, 163, 180, 203,
  111, 127, 139, 149, 158, 168, 182, 202, 135, 148, 156, 163, 168, 175, 186, 204,
  163, 172, 177, 180, 182, 186, 195, 212, 199, 204, 205, 203, 202, 204, 212, 230]

/-- Colors of the full size, from quality 90 on, times 2. All steps of quality 100 are 1. -/
def wholeColorTable : Array Nat := #[
  36, 70, 97, 122, 141, 158, 173, 194, 70, 95, 117, 133, 145, 156, 169, 192,
  97, 117, 131, 139, 146, 155, 171, 203, 122, 133, 139, 143, 148, 159, 184, 214,
  141, 145, 146, 148, 156, 175, 214, 214, 158, 156, 155, 159, 175, 211, 214, 214,
  173, 169, 171, 184, 214, 214, 214, 214, 194, 192, 203, 214, 214, 214, 214, 214]

/-- The steps of quality 50 in the standard (T.81, tables K.1 and K.2) -/
def standardTable (color : Bool) : Array Nat := if color then #[
  17, 18, 24, 47, 99, 99, 99, 99, 18, 21, 26, 66, 99, 99, 99, 99,
  24, 26, 56, 99, 99, 99, 99, 99, 47, 66, 99, 99, 99, 99, 99, 99,
  99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99,
  99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99] else #[
  16, 11, 10, 16, 24, 40, 51, 61, 12, 12, 14, 19, 26, 58, 60, 55,
  14, 13, 16, 24, 40, 57, 69, 56, 14, 17, 22, 29, 51, 87, 80, 62,
  18, 22, 37, 56, 68, 109, 103, 77, 24, 35, 55, 64, 81, 104, 113, 92,
  49, 64, 78, 87, 103, 121, 120, 101, 72, 92, 95, 98, 112, 100, 103, 99]

/-- Those for another quality, between 1 and 255. They aren't rounded. -/
def standardSteps (quality : Nat) (color : Bool) : Array Rat :=
  let times : Rat := if quality < 50 then 50 / quality else 2 - (quality : Rat) / 50
  (standardTable color).map fun (step : Nat) => max 1 (min 255 (step * times))

/-- How much brighter or darker a square may get: 1 level, and 0.1 more for each step of the quality
    below 100, but at least 1.5 -/
def allowance (quality : Nat) : Rat := max (3 / 2) (1 + (100 - quality) / 10)

/-- The steps for a quality: these tables times 50 / quality, or 2 - quality / 50 from 50 on. This is
    libjpeg's rule. There are up to 3 percent more, because the steps of high qualities would be needlessly
    fine otherwise. From 90 on, those of brightness are a bit finer. The first step is that of the mean,
    and at most 152: with half of it, a square gets 9.5 levels brighter or darker, and quality 4 allows 10.6.
    None is far above that of the standard: by 5 allowances at most, and by 1.5 for colors of the full
    size. So a square doesn't lose too much, even if each wave is off by half a step. -/
def jpegSteps (quality : Nat) (color : Bool) : Array Nat :=
  let percent := if quality < 50 then 5000 / quality else 200 - 2 * quality
  let (table, size) := if quality < 90 then (if color then colorTable else brightnessTable, 10 * percent + 30)
    else if color then (wholeColorTable, 20 * percent + 28) else (brightnessTable, 9 * percent + 16)
  let above := (if color && quality ≥ 90 then 3 / 2 else 5) * allowance quality
  (table.zip (standardSteps quality color)).mapIdx fun wave (step, standard) =>
    let most := min (standard + above).floor.toNat (if wave = 0 then 152 else 255)
    max 1 (min most ((step * size + 2000) / 4000))

/-- The nearest level is at most half of a step away. A lonely small level needs many bits and is
    hardly seen, so it may be left out: then the strength is up to 3 / 4 of a step from 0. That is
    never so for a mean, which makes edges between squares, and for steps of 1 and 2, which are for
    pictures that should lose nothing. No level is further from 0 than the nearest one. The transform
    is precise to 0.3. So whatever the file doesn't have is weaker than one step of its wave. -/
def jpegPrecision : Precision :=
  { below := fun t => (if t.level = 0 && t.step ≥ 3 && t.waves > 0 then 3 / 4 else 1 / 2) * t.step + 0.3
    above := fun t => t.step / 2 + 0.3 }

/-- White is 255 and black is 0, but levels can stand for more than white and less than black.
    Decoders show these as white and black. So a file may have any such value there, up to
    this distance. That avoids shadows around text, and nobody sees the difference in a decoder that
    keeps samples between 0 and 255. -/
def mostBehind : Nat := 15

/-- cos (k · π / 16). All but one of these are rounded to 64 bits. The one for 7 is
    calculated from them, so that the waves below are exactly at right angles to each
    other. It's as precise as the others. -/
def sixteenth (k : Nat) : Rat :=
  let table := cosineTable
  let k := k % 32
  let k := if k > 16 then 32 - k else k
  if k > 8 then -table[16 - k]! else table[k]!
where
  cosineTable : Array Rat :=
    let near := Array.ofFn fun k : Fin 7 => short (cosine (k * pi / 16))
    near ++ #[near[1]! * (near[3]! - near[5]!) / (near[3]! + near[5]!), 0]

#guard distance (sixteenth 7) (cosine (7 * pi / 16)) < 1 / 2 ^ 60

/-- The value of wave k at this place in a row or column of a square, which is 16 long
    (T.81, A.3.3). Wave k has k half waves, and wave 0 is constant. -/
def wave (k place : Nat) : Rat := (if k = 0 then sixteenth 4 else sixteenth (k * place)) / 2

/-- The patterns of T.81, A.3.3, for an 8 × 8 square. Pattern 8v + u has wave u from
    left to right, and wave v from top to bottom. -/
def cosines : Array (Array Rat) :=
  let waves := Array.ofFn fun k : Fin 8 => Array.ofFn fun i : Fin 8 => wave k (2 * i.val + 1)
  Array.ofFn fun k : Fin 64 => Array.ofFn fun i : Fin 64 =>
    waves[k.val % 8]![i.val % 8]! * waves[k.val / 8]![i.val / 8]!

end Kotsubu.Spec
