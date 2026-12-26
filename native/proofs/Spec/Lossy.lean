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
transform: some strength within 0.3 of the exact one has it as its nearest level. In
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
  /-- How short the waves of a pattern for the brightness of 4 × 4 samples are: the number of half waves
      from left to right, and from top to bottom. 0 for all other patterns -/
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
    has 0.08 more, up to 0.95 for the shortest. The encoder multiplies with a rounded 1 / (4 · step)
    instead of dividing. That makes a difference for large levels. Its transforms are precise to 0.6. -/
def webpPrecision : Precision :=
  let rest (t : Term) : Rat := t.level.natAbs * t.step ^ 2 / 2 ^ 14 + 0.6
  let limit (t : Term) : Rat := if t.level = 0 then 0.55 + 0.08 * ((t.waves - 1 : Nat) : Rat) else 0.55
  { below := fun t => limit t * t.step + rest t
    above := fun t => t.step / 2 + rest t }

-- A strength may be left out up to this limit, but never a whole step of 40.
#guard (List.range 7).map (fun waves => webpPrecision.below { pattern := #[], step := 40, level := 0, waves } - 0.6) =
  [22, 22, 25.2, 28.4, 31.6, 34.8, 38]

/- ---- JPEG ---- -/

/-- T.81, tables K.1 and K.2, in rows -/
def brightnessTable : Array Nat := #[
  16, 11, 10, 16, 24, 40, 51, 61, 12, 12, 14, 19, 26, 58, 60, 55, 14, 13, 16, 24, 40, 57, 69, 56, 14, 17, 22, 29, 51,
  87, 80, 62, 18, 22, 37, 56, 68, 109, 103, 77, 24, 35, 55, 64, 81, 104, 113, 92, 49, 64, 78, 87, 103, 121, 120, 101,
  72, 92, 95, 98, 112, 100, 103, 99]

def colorTable : Array Nat := #[
  17, 18, 24, 47, 99, 99, 99, 99, 18, 21, 26, 66, 99, 99, 99, 99, 24, 26, 56, 99, 99, 99, 99, 99, 47, 66, 99, 99, 99,
  99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99,
  99, 99, 99, 99, 99, 99]

/-- The steps for a quality: these tables times 50 / quality, or
    2 - quality / 50 from 50 on. This is libjpeg's rule. -/
def jpegSteps (quality : Nat) (color : Bool) : Array Nat :=
  let percent := if quality < 50 then 5000 / quality else 200 - 2 * quality
  (if color then colorTable else brightnessTable).map fun step => max 1 (min 255 ((step * percent + 50) / 100))

/-- The nearest level is at most half of a step away. libjpeg's transform is precise to
    0.3. -/
def jpegPrecision : Precision := { below := fun t => t.step / 2 + 0.3, above := fun t => t.step / 2 + 0.3 }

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
