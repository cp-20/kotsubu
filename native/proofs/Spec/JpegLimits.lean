import Spec.JpegScans
import Spec.Lossy

/-! # How much a square of a JPEG file can lose

The writer leaves out small levels, and its steps aren't those of the standard. The definition gives each wave half
a step of the standard, and the whole square 1.75 allowances more. This file calculates the worst square: each of
its waves loses the most that the writer lets it lose, all of them together. It stays inside for every quality.

native/test/readers/jpeg-limits.mjs compares all of these limits with those of the writer. The 0.3 for a strength has two
parts: the transform is precise to 0.2 for all pixels (`jpeg_strengths` in native/test/formulas.mjs), and the division to
0.09 for all strengths (jpeg-limits.c). Which levels stand alone is a part of `jpeg_levels` there. What isn't here: the step
from these limits to the samples of a real picture. Squares with samples behind white and black are in JpegPushed.lean:
the writer looks at each of them. -/

namespace Kotsubu.Spec.JpegLimits

/-- So much more than half a step of the standard may be left out: `left_out()` in jpeg-writer.c -/
def leftOut (quality : Nat) (color : Bool) : Rat :=
  if !color then 86 / 10 else if quality < 90 then 16 else 65 / 100 + 28 / 100 * (95 - quality : Nat)

/-- The transform of the writer makes waves larger by these factors: across and down. Here they are rounded down. A
    smaller one makes the division less precise, and so the limit larger. -/
def across : Array Rat := #[32, 33668 / 1000, 24491 / 1000, 33668 / 1000, 32, 33668 / 1000, 24491 / 1000, 33668 / 1000]
def down : Array Rat := #[1, 1019 / 1000, 765 / 1000, 1081 / 1000, 1, 1081 / 1000, 765 / 1000, 1019 / 1000]

/-- The first of the two divisions has so many bits behind the point: `more` in `prepare_division()` -/
def bits (wave step : Nat) : Nat :=
  min 14 (across[wave % 8]! * down[wave / 8]! * step * 9999 / 10000).floor.toNat.log2

/-- Half a unit of the first division, in steps -/
def unit (wave step : Nat) : Rat := 1 / 2 / 2 ^ bits wave step

/-- Up to this part of a step, a level is left out: `none` in `prepare_division()`. Short waves can lose a bit more. -/
def own (wave : Nat) : Rat := 1 / 2 + ((wave % 8 + wave / 8 : Nat) : Rat) / 140

/-- But never more than this, so that a wave doesn't lose much more than half a step of the standard -/
def most (extra : Rat) (step : Nat) (standard : Rat) : Rat := max (1 / 2) (((20 * standard).floor / 40 + extra) / step)

/-- Up to this part of a step, a level is really left out. One that stands alone can be a bit larger: `weak`. Steps of 1
    and 2 are only rounded. -/
def limit (step : Nat) (own most unit : Rat) (alone : Bool) : Rat :=
  (if step < 3 then 1 / 2 else min (own + if alone then 12 / 100 else 0) most) + unit

/-- What a wave can lose beyond half a step of the standard. A level is off by half a step at most if it isn't left out. A
    strength is precise to 0.3. A wave that loses less than its half can still be off by twice that. -/
def lost (step : Nat) (own most unit half : Rat) (alone : Bool) : Rat :=
  max (6 / 10) (max (limit step own most unit alone * step) (step / 2) + 3 / 10 - half)

/-- The place in a square of each level of the file -/
def places : List Nat := [
  0, 1, 8, 16, 9, 2, 3, 10, 17, 24, 32, 25, 18, 11, 4, 5,
  12, 19, 26, 33, 40, 48, 41, 34, 27, 20, 13, 6, 7, 14, 21, 28,
  35, 42, 49, 56, 57, 50, 43, 36, 29, 22, 15, 23, 30, 37, 44, 51,
  58, 59, 52, 45, 38, 31, 39, 46, 53, 60, 61, 54, 47, 55, 62, 63]

theorem places_right : places.map (Jpeg.zigzag[·]!) = List.range 64 := by decide +kernel

/-- What a wave has: its place, its step, and that of the standard -/
structure Wave where
  place : Nat
  step : Nat
  standard : Rat

def waves (quality : Nat) (color : Bool) : List Wave :=
  places.map fun k => { place := k, step := (jpegSteps quality color)[k]!, standard := (standardSteps quality color)[k]! }

def Wave.squared (extra : Rat) (w : Wave) (alone : Bool) : Rat :=
  lost w.step (own w.place) (most extra w.step w.standard) (unit w.place w.step) (w.standard / 2) alone ^ 2

/-- What three levels in a row in the file lose, if one of them stands alone: the one for which that is the most -/
def three (extra : Rat) (a b c : Wave) : Rat :=
  let more (w : Wave) := w.squared extra true - w.squared extra false
  a.squared extra false + b.squared extra false + c.squared extra false + max (more a) (max (more b) (more c))

/-- The sum of the squares of all that these waves lose, added to what there is already -/
def sum (extra : Rat) : Rat → List Wave → Rat
  | all, a :: b :: c :: rest => sum extra (all + three extra a b c) rest
  | all, _ => all

/-- The same for the worst square. For the mean, nothing is left out, and nothing is allowed. -/
def worst (quality : Nat) (color : Bool) : Rat :=
  match waves quality color with
  | mean :: others => sum (leftOut quality color) ((mean.step / 2 + 3 / 10) ^ 2) others
  | [] => 0

/-- What the definition leaves for the waves, for each of the 64 values: 1.75 allowances, without 0.5 because a
    decoder rounds, and twice 0.52 because samples are that far from the exact ones, in the picture's waves and in
    what is off -/
def left (quality : Nat) : Rat := 7 / 4 * allowance quality - 1 / 2 - 2 * 52 / 100

/-- No square loses more than it may, whatever the picture is. -/
def fits (quality : Nat) (color : Bool) : Bool := 0 ≤ left quality && worst quality color ≤ 64 * left quality ^ 2

/-- The mean of a square is off by half a step at most. A strength is 8 times as large, and precise to 0.3. The narrowest
    is quality 4. -/
def meanFits (quality : Nat) (color : Bool) : Bool :=
  ((jpegSteps quality color)[0]! / 2 + 3 / 10 : Rat) / 8 + 1 / 2 + 52 / 100 ≤ allowance quality

/-! The kernel of Lean would calculate the same numbers again and again. So these functions do the same with numbers that
    are calculated first. -/

def nowNat (n : Nat) (next : Nat → α) : α := match n with | 0 => next 0 | m + 1 => next (m + 1)
def nowInt (n : Int) (next : Int → α) : α := match n with | .ofNat m => nowNat m fun m => next (.ofNat m) | .negSucc m => nowNat m fun m => next (.negSucc m)
def nowRat (r : Rat) (next : Rat → α) : α := nowInt r.num fun n => nowNat r.den fun d => next (mkRat n d)

theorem nowNat_eq (n : Nat) (next : Nat → α) : nowNat n next = next n := by cases n <;> rfl
theorem nowInt_eq (n : Int) (next : Int → α) : nowInt n next = next n := by cases n <;> simp [nowInt, nowNat_eq]
theorem nowRat_eq (r : Rat) (next : Rat → α) : nowRat r next = next r := by simp [nowRat, nowInt_eq, nowNat_eq, Rat.mkRat_self]

/-! Each step on its own, because the arrays of the definition take most of the time -/

def standardAt (quality : Nat) (color : Bool) (k : Nat) : Rat :=
  let times : Rat := if quality < 50 then 50 / quality else 2 - (quality : Rat) / 50
  max 1 (min 255 (((standardTable color)[k]! : Nat) * times))

def stepAt (quality : Nat) (color : Bool) (k : Nat) (standard : Rat) : Nat :=
  let percent := if quality < 50 then 5000 / quality else 200 - 2 * quality
  let step := if quality < 90 then (if color then colorTable else brightnessTable)[k]! * (10 * percent + 30)
    else if color then wholeColorTable[k]! * (20 * percent + 28) else brightnessTable[k]! * (9 * percent + 16)
  let above : Rat := (if color && quality ≥ 90 then 3 / 2 else 5) * allowance quality
  max 1 (min (min (standard + above).floor.toNat (if k = 0 then 152 else 255)) ((step + 2000) / 4000))

theorem sizes (color : Bool) : (standardTable color).size = 64 ∧ brightnessTable.size = 64 ∧ colorTable.size = 64 ∧ wholeColorTable.size = 64 := by
  cases color <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem standardAt_eq (quality : Nat) (color : Bool) (k : Nat) (h : k < 64) : (standardSteps quality color)[k]! = standardAt quality color k := by
  have s := sizes color
  rw [getElem!_pos (standardSteps quality color) k (by simp [standardSteps, s, h])]
  simp [standardSteps, standardAt, getElem!_pos (standardTable color) k (by omega)]

theorem stepAt_eq (quality : Nat) (color : Bool) (k : Nat) (h : k < 64) :
    (jpegSteps quality color)[k]! = stepAt quality color k (standardAt quality color k) := by
  have s := sizes color
  have t : (standardSteps quality color).size = 64 := by simp [standardSteps, s]
  rw [← standardAt_eq quality color k h, getElem!_pos (standardSteps quality color) k (by omega)]
  by_cases q : quality < 90 <;> cases color <;>
    (rw [getElem!_pos _ k (by simp [jpegSteps, q, s, t, h])]
     simp [jpegSteps, stepAt, q, getElem!_pos brightnessTable k (by omega), getElem!_pos colorTable k (by omega), getElem!_pos wholeColorTable k (by omega)])

def quickWaves (quality : Nat) (color : Bool) : List Wave :=
  places.map fun k => nowRat (standardAt quality color k) fun standard => { place := k, step := stepAt quality color k standard, standard }
theorem quickWaves_eq (quality : Nat) (color : Bool) : quickWaves quality color = waves quality color := by
  refine List.map_congr_left fun k h => ?_
  have h : k < 64 := (by decide +kernel : ∀ k ∈ places, k < 64) k h
  rw [nowRat_eq, stepAt_eq quality color k h, standardAt_eq quality color k h]

/-- What a wave loses, and how much more if it stands alone -/
def quickSquares (extra : Rat) (w : Wave) (next : Rat → Rat → α) : α :=
  nowNat w.place fun place => nowNat w.step fun step => nowRat w.standard fun standard =>
  nowRat (own place) fun own => nowRat (most extra step standard) fun most => nowRat (unit place step) fun unit => nowRat (standard / 2) fun half =>
  nowRat (lost step own most unit half false ^ 2) fun usual => nowRat (lost step own most unit half true ^ 2 - usual) fun more => next usual more
theorem quickSquares_eq (extra : Rat) (w : Wave) (next : Rat → Rat → α) :
    quickSquares extra w next = next (w.squared extra false) (w.squared extra true - w.squared extra false) := by
  simp [quickSquares, nowNat_eq, nowRat_eq, Wave.squared]

/-- Only these two numbers. The kernel copies all that comes after a number which is calculated first, so that has to be short. -/
def pair (extra : Rat) (w : Wave) : Rat × Rat := quickSquares extra w Prod.mk
theorem pair_eq (extra : Rat) (w : Wave) : pair extra w = (w.squared extra false, w.squared extra true - w.squared extra false) := by
  simp [pair, quickSquares_eq]

def quickThree (extra : Rat) (a b c : Wave) : Rat :=
  match pair extra a, pair extra b, pair extra c with
  | (a, more_a), (b, more_b), (c, more_c) => a + b + c + max more_a (max more_b more_c)
theorem quickThree_eq (extra : Rat) (a b c : Wave) : quickThree extra a b c = three extra a b c := by simp [quickThree, pair_eq, three]

def quickSum (extra : Rat) : Rat → List Wave → Rat
  | all, a :: b :: c :: rest => nowRat (all + quickThree extra a b c) fun all => quickSum extra all rest
  | all, _ => all
theorem quickSum_eq (extra : Rat) (all : Rat) (list : List Wave) : quickSum extra all list = sum extra all list := by
  fun_induction sum extra all list with
  | case1 all a b c rest ih =>
    rw [← ih]
    simp [quickSum, quickThree_eq, nowRat_eq]
  | case2 all list h =>
    unfold quickSum
    split
    · exact (h _ _ _ _ rfl).elim
    · rfl

def quickWorst (quality : Nat) (color : Bool) : Rat :=
  match quickWaves quality color with
  | mean :: others => nowRat (leftOut quality color) fun extra => nowRat ((mean.step / 2 + 3 / 10) ^ 2) fun all => quickSum extra all others
  | [] => 0
theorem quickWorst_eq (quality : Nat) (color : Bool) : quickWorst quality color = worst quality color := by
  unfold quickWorst worst
  rw [quickWaves_eq]
  cases waves quality color <;> simp [nowRat_eq, quickSum_eq]

def quickFits (quality : Nat) (color : Bool) : Bool := 0 ≤ left quality && quickWorst quality color ≤ 64 * left quality ^ 2
theorem quickFits_eq (quality : Nat) (color : Bool) : quickFits quality color = fits quality color := by
  simp [quickFits, fits, quickWorst_eq]

def quickMeanFits (quality : Nat) (color : Bool) : Bool :=
  (stepAt quality color 0 (standardAt quality color 0) / 2 + 3 / 10 : Rat) / 8 + 1 / 2 + 52 / 100 ≤ allowance quality
theorem quickMeanFits_eq (quality : Nat) (color : Bool) : quickMeanFits quality color = meanFits quality color := by
  simp only [quickMeanFits, meanFits, stepAt_eq quality color 0 (by decide)]

end Kotsubu.Spec.JpegLimits
