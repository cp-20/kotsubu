import Spec.Colors

/-! # What a lossy file has to keep

JPEG and lossy WebP do the same. They cut brightness and colors into small
squares, and predict each one, from its neighbours or as a middle gray. What the
prediction misses is a sum of patterns: waves with different directions and
lengths, each with a number for its strength. A file only has room for whole
multiples of a step for each pattern: its *level*. The quality chooses these
steps, and larger ones make smaller files.

Rounding strengths to whole steps is what saves bytes. So this is what makes a
lossy result right: **no strength in the file is further from the exact one than a
part of a step.** A JPEG level has to be the nearest one, up to the precision of a
transform, or 0 if the strength is less than 3 / 4 of a step. In
WebP files, a level is right if it's not further away than 0.55 steps, and never further from
zero than the nearest one. Short waves of brightness are hard to see and cost many bits. So the
level of such a wave can also be 0 if it's a little stronger, but always weaker than a whole step.
Waves of colors keep 0.55: they stand for twice as many pixels in each direction, so they are twice as
long and easy to see, and the errors of colors cost more quality than their bits would save.

So these rules say how much a square of samples can lose at most. If two levels are both near
enough, they don't say which one is better. A picture also loses something before that,
when it becomes brightness and colors (Results.lean), and a decoder of WebP smooths the edges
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
    coarser, except for the best qualities. -/
def stepsOf (quality : Nat) : Steps :=
  let place := placeOf quality
  let place := min 127 (place + min 2 ((place - 5) / 4))
  let waves := waveSteps[place]!
  { mean := meanSteps[place - 15]!, waves
    secondMean := 2 * meanSteps[place - 8]!, secondWaves := max 8 (waveSteps[place - 8]! * 155 / 100)
    colorMean := meanSteps[min 117 (place - 15)]!, colorWaves := waves }

-- No step for a mean is coarser than libwebp's, and no wave has one that is more than a tenth and a unit coarser.
#guard (List.range 100).all fun quality =>
  let (ours, place) := (stepsOf quality, placeOf quality)
  ours.mean ≤ meanSteps[place]! && ours.secondMean ≤ 2 * meanSteps[place]! && ours.colorMean ≤ meanSteps[place - 2]! &&
  ours.secondWaves ≤ max 8 (waveSteps[place]! * 155 / 100) && 10 * ours.waves ≤ 11 * waveSteps[place]! + 10

/-- The strength of the filter that smoothes the edges of all squares after
    decoding (RFC 6386, 15): about 0.8 · waves / 4. Fine steps for means leave weaker edges. -/
def filterOf (quality : Nat) : Nat :=
  let level := (stepsOf quality).waves / 4 * 200 / 256
  if level < 2 then 0 else min 63 level

/-- Our encoder takes the nearest level, or the smaller one of two if that is hardly further away: up
    to 0.55 steps. For brightness, a wave of length 1 also has this limit for level 0, and each shorter one
    has 0.08 more, up to 0.95 for the shortest.

    Instead of dividing by 4 · step, the encoder multiplies with 2^15 / (4 · step), rounded to a whole number.
    So quotients can be wrong by step / 2^14 of them. That makes a difference for large steps, also for the
    strength at which the next level begins: (level + 0.55) · step. The transform is precise to 0.52, and the
    encoder rounds its numbers for 0.05 steps, too. The proof of lossy_steps() in formulas.mjs shows for all
    steps and strengths that 0.62 is enough for these. -/
def webpPrecision : Precision :=
  let limit (t : Term) : Rat := if t.level = 0 then 0.55 + 0.08 * ((t.waves - 1 : Nat) : Rat) else 0.55
  let rest (t : Term) (part : Rat) : Rat := (t.level.natAbs + part) * t.step ^ 2 / 2 ^ 14 + 0.62
  { below := fun t => limit t * t.step + rest t 0.55
    above := fun t => t.step / 2 + rest t 0 }

-- A strength may be left out up to this limit, but never a whole step of 40.
#guard (List.range 7).map (fun waves => webpPrecision.below { pattern := #[], step := 40, level := 0, waves } - 0.62 - 0.55 * 40 ^ 2 / 2 ^ 14) =
  [22, 22, 25.2, 28.4, 31.6, 34.8, 38]
-- The encoder really leaves this strength out. It multiplies with 44 instead of 44.28 there.
#guard webpPrecision.allows { pattern := #[], step := 185, level := 0, waves := 1 } 102.38
#guard !webpPrecision.allows { pattern := #[], step := 185, level := 0, waves := 1 } 103.6

/- ---- JPEG ---- -/

/-! The steps of quality 50, in rows. The format leaves them to the encoder. Of all that we compared, these give the smallest
    files that look equally good. A color stands for 2 × 2 pixels below quality 90, and needs other steps there. -/

/-- Brightness up to quality 70 -/
def brightnessTable : Array Nat := #[
  14, 13, 13, 16, 22, 34, 49, 70, 13, 14, 16, 22, 29, 40, 49, 62,
  14, 16, 20, 26, 38, 55, 76, 98, 15, 22, 26, 33, 47, 69, 89, 111,
  21, 27, 37, 48, 62, 88, 111, 136, 30, 35, 54, 64, 82, 107, 138, 169,
  49, 50, 79, 91, 111, 140, 174, 182, 73, 71, 111, 125, 149, 172, 183, 181]

/-- Halved colors, below quality 90 -/
def colorTable : Array Nat := #[
  12, 12, 14, 21, 36, 44, 54, 66, 12, 14, 16, 30, 42, 45, 52, 62,
  14, 16, 26, 40, 47, 56, 68, 83, 21, 30, 40, 45, 52, 62, 74, 89,
  36, 42, 47, 52, 60, 69, 82, 98, 44, 45, 56, 62, 69, 80, 93, 111,
  54, 52, 68, 74, 82, 93, 108, 114, 66, 62, 83, 89, 98, 111, 114, 114]

/-- Brightness from quality 90 on -/
def fineBrightnessTable : Array Nat := #[
  16, 14, 13, 15, 21, 30, 40, 55, 14, 14, 16, 21, 25, 33, 38, 45,
  14, 15, 19, 23, 31, 42, 55, 65, 15, 21, 23, 28, 36, 49, 60, 68,
  20, 24, 31, 37, 44, 59, 68, 76, 26, 29, 42, 46, 55, 66, 77, 85,
  40, 39, 57, 61, 68, 78, 88, 82, 57, 52, 74, 76, 83, 88, 83, 72]

/-- Colors of the full size, from quality 90 on -/
def wholeColorTable : Array Nat := #[
  22, 22, 25, 37, 64, 78, 96, 118, 22, 25, 30, 55, 75, 81, 94, 111,
  25, 30, 47, 71, 84, 101, 123, 149, 37, 55, 71, 81, 94, 110, 132, 160,
  64, 75, 84, 94, 106, 125, 146, 176, 78, 81, 101, 110, 125, 142, 167, 198,
  96, 94, 123, 132, 146, 167, 193, 205, 118, 111, 149, 160, 176, 198, 205, 205]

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
    libjpeg's rule. The higher the quality, the better people see the short waves of brightness. So from
    70 to 90 its table goes over to the finer one, in equal parts. Files would get larger by that, so
    the steps are also up to 5 % coarser on the way there. The first step is that of the mean, and at
    most 152: with half of it, a square gets 9.5 levels brighter or darker, and quality 4 allows 10.6.
    None is far above that of the standard: by 5 allowances at most, and by 1.5 for colors of the full
    size. So a square doesn't lose too much, even if each wave is off by half a step. -/
def jpegSteps (quality : Nat) (color : Bool) : Array Nat :=
  let percent := if quality < 50 then 5000 / quality else 200 - 2 * quality
  let (rough, fine) := if color then (colorTable, wholeColorTable) else (brightnessTable, fineBrightnessTable)
  let part := if quality ≥ 90 then 20 else if color then 0 else quality - 70
  let size := 100 + (part ^ 2 * (20 - part) + 120) / 240
  let above := (if color && quality ≥ 90 then 3 / 2 else 5) * allowance quality
  ((rough.zip fine).zip (standardSteps quality color)).mapIdx fun wave ((rough, fine), standard) =>
    let most := min (standard + above).floor.toNat (if wave = 0 then 152 else 255)
    max 1 (min most (((rough * (20 - part) + fine * part) * size * percent + 100000) / 200000))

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
