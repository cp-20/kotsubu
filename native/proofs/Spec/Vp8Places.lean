import Spec.Vp8
import Spec.JpegPlaces

/-! # The levels of VP8 as a small program

The definition moves through the data bit by bit, and keeps the levels in lists. Our reader
has many bits at once in one number with 64 bits, looks several bools up in a table, and writes
levels to their places. The program here stands between both: `bool` reads one bool, `step` one
level, and `blocks` those of a macroblock.

`Bools`, `Blocks` and `Macroblocks` say that it gives what the definition says, for all data
where the definition has a result. `Words` and `Filled` say that the number with 64 bits stands
for the same state, however many bits are in it. None of this is proven yet, only compared with the
definition on the examples below. That one step of the C code is one step of this
program is not a part of this file. -/

namespace Kotsubu.Spec.Vp8.Places

open Jpeg.Places (bitsAt)

/- ---- Bools ---- -/

/-- The state between two bools. It has the numbers of `Decoder`. -/
structure Coder where
  /-- The next bit of the data that isn't in `value` -/
  bit : Nat
  range : Nat
  value : Nat
  deriving Repr, DecidableEq

def Coder.good (c : Coder) : Prop := 128 ≤ c.range ∧ c.range ≤ 255 ∧ c.value < c.range

def coderOf (d : Decoder) : Coder := { bit := d.used, range := d.range, value := d.value }

/-- The first part of the interval, which is for a 0 -/
def split (range p : Nat) : Nat := 1 + (range - 1) * p / 256

/-- By how many bits an interval of this size moves on -/
def moves (range : Nat) : Nat := 7 - range.log2

/-- Read a bool. -/
def bool (data : File) (p : Nat) (c : Coder) : Bool × Coder :=
  let one := split c.range p ≤ c.value
  let range := if one then c.range - split c.range p else split c.range p
  let value := if one then c.value - split c.range p else c.value
  let n := moves range
  (one, { bit := c.bit + n, range := range * 2 ^ n, value := value * 2 ^ n + bitsAt data c.bit n })

/-- If the definition reads a bool, the program gives the same one, and the same state behind it. -/
def Bools : Prop :=
  ∀ (d e : Decoder) (p : Nat) (b : Bool), p < 256 → (coderOf d).good → readBool p d = .ok (b, e) →
    bool d.data p (coderOf d) = (b, coderOf e) ∧ (coderOf e).good ∧ e.data = d.data

/- ---- Many bits at once ---- -/

/-- `value` in C while n more bits of the data are loaded: first the value, then these bits,
    then a 1, and then zeros -/
def word (data : File) (c : Coder) (n : Nat) : Nat :=
  (2 * (c.value * 2 ^ n + bitsAt data c.bit n) + 1) * 2 ^ (55 - n)

/-- `any_bool()` in C: the bool, the next range, and the next word -/
def wordBool (p range w : Nat) : Bool × Nat × Nat :=
  let least := split range p * 2 ^ 56
  let one := least ≤ w
  let next := if one then range - split range p else split range p
  (one, next * 2 ^ moves next, (if one then w - least else w) * 2 ^ moves next % 2 ^ 64)

/-- Whatever number of bits is loaded, the word gives the right bool and range. If the next
    interval needs no more bits than those, the next word stands for the next state. If it does,
    either that was the last bool, or the definition finds that data is missing. -/
def Words : Prop :=
  ∀ (data : File) (c : Coder) (p n : Nat), p < 256 → c.good → n ≤ 55 →
    let (b, next) := bool data p c
    let (one, range, w) := wordBool p c.range (word data c n)
    one = b ∧ range = next.range ∧ (next.bit ≤ c.bit + n → w = word data next (c.bit + n - next.bit))

/-- `fill()` and `add_bits()` in C: k more bits behind those that are there -/
def Filled : Prop :=
  ∀ (data : File) (c : Coder) (n k : Nat), n + k ≤ 55 →
    word data c n + (2 * bitsAt data (c.bit + n) k + 1) * 2 ^ (55 - n - k) = word data c (n + k) + 2 ^ (55 - n)

/- ---- A block ---- -/

/-- A number whose bits have these probabilities -/
def extra (data : File) : (probs : List Nat) → (found : Nat) → Coder → Nat × Coder
  | [], found, c => (found, c)
  | p :: rest, found, c =>
    let (b, c) := bool data p c
    extra data rest (2 * found + b.toNat) c

/-- The absolute value of a level that isn't 0. In C: `large_level()` and `huge_level()` -/
def size (data : File) (p : Array Nat) (c : Coder) : Nat × Coder :=
  let more (base : Nat) (probs : List Nat) (c : Coder) := let (x, c) := extra data probs 0 c; (base + x, c)
  let (large, c) := bool data p[2]! c
  if !large then (1, c) else
  let (huge, c) := bool data p[3]! c
  if !huge then
    let (above, c) := bool data p[4]! c
    if above then more 3 [p[5]!] c else (2, c)
  else
    let (high, c) := bool data p[6]! c
    if !high then
      let (seven, c) := bool data p[7]! c
      if seven then more 7 [165, 145] c else more 5 [159] c
    else
      let (top, c) := bool data p[8]! c
      let (odd, c) := bool data p[if top then 10 else 9]! c
      match top, odd with
      | false, false => more 11 [173, 148, 140] c
      | false, true => more 19 [176, 155, 140, 135] c
      | true, false => more 35 [180, 157, 141, 134, 130] c
      | true, true => more 67 [254, 254, 243, 230, 196, 177, 153, 140, 133, 130, 129] c

inductive Status where
  | running
  /-- The block has ended. -/
  | complete
  /-- It ends with a level of 0, which breaks a rule. Then the reader can do anything. -/
  | wrong
  deriving Repr, DecidableEq

structure State where
  status : Status
  coder : Coder
  /-- The place of the next level, in the order of the file -/
  place : Nat
  /-- What is known about the level before: its absolute value up to 2, and whether that is 0. At
      the start, the first number is about the neighbours. -/
  context : Nat
  afterZero : Bool
  /-- The levels by their places in the square, row by row -/
  levels : Nat → Int

/-- Levels with another value at one place -/
def set (levels : Nat → Int) (k : Nat) (level : Int) : Nat → Int := fun i => if i = k then level else levels i

/-- Before the first level, whose place is 0 or 1 -/
def begin (c : Coder) (first context : Nat) : State where
  status := .running
  coder := c
  place := first
  context
  afterZero := false
  levels := fun _ => 0

/-- Read one level, or that there is none. -/
def step (probs : Array (Array (Array Nat))) (data : File) (s : State) : State :=
  if s.status ≠ .running then s
  else if s.place = 16 then { s with status := if s.afterZero then .wrong else .complete }
  else
    let p := probs[coeffBands[s.place]!]![s.context]!
    -- There is no end after a level of 0.
    let (goesOn, c) := if s.afterZero then (true, s.coder) else bool data p[0]! s.coder
    if !goesOn then { s with status := .complete, coder := c }
    else
      let (isLevel, c) := bool data p[1]! c
      if !isLevel then { s with coder := c, place := s.place + 1, context := 0, afterZero := true }
      else
        let (n, c) := size data p c
        let (negative, c) := bool data 128 c
        { s with
          coder := c, place := s.place + 1, context := min n 2, afterZero := false
          levels := set s.levels zigzag[s.place]! (if negative then -n else n) }

/-- After so many steps. A block needs 17 at most. -/
def after (probs : Array (Array (Array Nat))) (data : File) (s : State) : Nat → State
  | 0 => s
  | n + 1 => step probs data (after probs data s n)

/-- The probabilities are bytes. -/
def small (probs : Array (Array (Array Nat))) : Prop := ∀ (b c i : Nat), probs[b]![c]![i]! < 256

/-- The levels of the definition, by their places in the square -/
def placed (first : Nat) (levels : Levels) (i : Nat) : Int :=
  ((List.range 16).find? (zigzag[·]! = i)).elim 0 fun k => if k < first then 0 else levels.getD (k - first) 0

/-- If the definition gives the levels of a block, the program is complete with the same ones, in
    the same state of the decoder. The place where it ends tells whether the block has levels,
    which is the context for the next blocks. -/
def Blocks : Prop :=
  ∀ (probs : Array (Array (Array Nat))) (d e : Decoder) (first context : Nat) (levels : Levels),
    small probs → (coderOf d).good → first ≤ 1 → context ≤ 2 → readLevels probs (16 - first) context false d = .ok (levels, e) →
    let s := after probs d.data (begin (coderOf d) first context) 17
    s.status = .complete ∧ s.coder = coderOf e ∧ (coderOf e).good ∧ e.data = d.data ∧
      s.place = first + levels.length ∧ ∀ i, i < 16 → s.levels i = placed first levels i

/- ---- A macroblock ---- -/

/-! It has 25 blocks in the order of the file: number 0 is Y2, 1 to 16 are those of Y, 17 to 20
those of U, and 21 to 24 those of V. -/

/-- The block above this one in the same macroblock, or the one in the macroblock above -/
def blockAbove (i : Nat) : Bool × Nat :=
  if i = 0 then (false, 0) else if i < 5 then (false, i + 12) else if i < 17 then (true, i - 4)
  else if (i - 17) % 4 < 2 then (false, i + 2) else (true, i - 2)

/-- The same for the one on the left -/
def blockLeft (i : Nat) : Bool × Nat :=
  if i = 0 then (false, 0) else if i < 17 then (if i % 4 = 1 then (false, i + 3) else (true, i - 1))
  else if i % 2 = 1 then (false, i + 1) else (true, i - 1)

/-- The first index of the probabilities (13.3) -/
def kindOf (hasY2 : Bool) (i : Nat) : Nat := if i = 0 then 1 else if 17 ≤ i then 2 else if hasY2 then 0 else 3

structure Found where
  status : Status
  coder : Coder
  /-- Which blocks have levels -/
  full : Nat → Bool
  levels : Nat → Nat → Int

/-- Read the levels of block i. `above` and `left` tell which blocks of the neighbours have levels.
    Block 0 is that of the last macroblock which has one. -/
def block (probs : Array (Array (Array (Array Nat)))) (data : File) (hasY2 : Bool) (above left : Nat → Bool) (f : Found) (i : Nat) : Found :=
  if f.status ≠ .complete ∨ (i = 0 ∧ !hasY2) then f
  else
    let known (outside : Nat → Bool) (place : Bool × Nat) := (if place.1 then f.full else outside) place.2
    let context := (known above (blockAbove i)).toNat + (known left (blockLeft i)).toNat
    let first := if hasY2 ∧ 1 ≤ i ∧ i < 17 then 1 else 0
    let s := after probs[kindOf hasY2 i]! data (begin f.coder first context) 17
    { status := s.status
      coder := s.coder
      full := fun k => if k = i then first < s.place else f.full k
      levels := fun k => if k = i then s.levels else f.levels k }

def blocks (probs : Array (Array (Array (Array Nat)))) (data : File) (c : Coder) (hasY2 : Bool) (above left : Nat → Bool) : Found :=
  (List.range 25).foldl (block probs data hasY2 above left) { status := .complete, coder := c, full := fun _ => false, levels := fun _ _ => 0 }

/-- The blocks of the definition in this order, with the last levels of Y2 for number 0 -/
def Residue.block (r : Residue) (y2 : Levels) (i : Nat) : Levels :=
  if i = 0 then y2 else if i < 17 then r.y[i - 1]! else if i < 21 then r.u[i - 17]! else r.v[i - 21]!

/-- Which of them have levels. Outside of the frame, none has. -/
def fullIn (r : Option Residue) (y2 : Levels) (i : Nat) : Bool := !(Residue.block (r.getD (.empty false)) y2 i).isEmpty

/-- If the definition gives the levels of a macroblock, the program is complete with the same ones, in
    the same state of the decoder. It knows the same about which blocks have levels, so the next
    macroblocks have the right contexts, too. -/
def Macroblocks : Prop :=
  ∀ (probs : Array (Array (Array (Array Nat)))) (d e : Decoder) (hasY2 : Bool) (above left : Option Residue) (aboveY2 leftY2 : Levels) (r : Residue),
    (∀ k : Nat, small probs[k]!) → (coderOf d).good →
    residualData probs hasY2 above left aboveY2 leftY2 d = .ok (r, e) →
    let f := blocks probs d.data (coderOf d) hasY2 (fullIn above aboveY2) (fullIn left leftY2)
    f.status = .complete ∧ f.coder = coderOf e ∧ (coderOf e).good ∧ e.data = d.data ∧
      ∀ i, i < 25 → f.full i = !(Residue.block r (r.y2.getD []) i).isEmpty ∧
        ∀ k, k < 16 → f.levels i k = placed (if hasY2 ∧ 1 ≤ i ∧ i < 17 then 1 else 0) (Residue.block r (r.y2.getD []) i) k

/- ---- Examples ---- -/

/-- A partition that looks random. Its first byte is never 255. -/
def noise (seed size : Nat) : File := (Jpeg.Places.noise (2 * seed) size).set! 0 (seed * 37 % 255).toUInt8

/-- Any probabilities, many of which are the smallest and largest ones -/
def strange (seed : Nat) : Array (Array (Array Nat)) :=
  (Array.range 8).map fun b => (Array.range 3).map fun c => (Array.range 11).map fun i =>
    let x := ((seed * 131 + b * 31 + c * 7 + i + 1) * 48271 % 2147483647 * 48271 % 2147483647) / 64
    match x % 4 with
    | 0 => #[0, 1, 254, 255][x / 4 % 4]!
    | _ => x / 4 % 256

/-- What a chain of blocks or macroblocks has shown: does the statement hold for all of them, and what
    did they have? -/
structure Seen where
  holds : Bool := true
  /-- How many there were before the data ended or a rule was broken -/
  count : Nat := 0
  /-- How many blocks went up to the last place. For macroblocks: how many blocks had levels -/
  whole : Nat := 0
  largest : Nat := 0
  /-- How many chains ended in the last bits of the data, or by a level of 0 at the end of a block -/
  used : Nat := 0
  wrong : Nat := 0
  deriving Repr, DecidableEq

def Seen.add (a b : Seen) : Seen :=
  { holds := a.holds && b.holds, count := a.count + b.count, whole := a.whole + b.whole
    largest := max a.largest b.largest, used := a.used + b.used, wrong := a.wrong + b.wrong }

/-- Blocks behind each other, with all contexts and first places -/
def blockChain (probs : Array (Array (Array Nat))) (d : Decoder) (seen : Seen) : (most : Nat) → Seen
  | 0 => seen
  | n + 1 =>
    let first := n % 2
    let context := n % 3
    let s := after probs d.data (begin (coderOf d) first context) 17
    match readLevels probs (16 - first) context false d with
    | .ok (levels, e) =>
      let same := s.status = .complete && s.coder = coderOf e && s.place = first + levels.length &&
        (List.range 16).all fun i => s.levels i = placed first levels i
      let sizes := levels.map Int.natAbs
      blockChain probs e
        { seen with holds := seen.holds && same, count := seen.count + 1, whole := seen.whole + (if s.place = 16 then 1 else 0)
                    largest := sizes.foldl max seen.largest } n
    | .error (.damaged "a level of 0 has another level behind it") => { seen with holds := seen.holds && s.status = .wrong, wrong := seen.wrong + 1 }
    | .error _ => { seen with used := seen.used + 1 }

/-- The same for all these partitions -/
def chains (one : Decoder → Seen) (seeds size : Nat) : Seen :=
  (List.range seeds).foldl (init := {}) fun seen seed =>
    match Decoder.start (noise seed size) with
    | .ok d => seen.add (one d)
    | .error _ => seen

/-- Macroblocks behind each other, whose neighbours are the last ones -/
def macroblockChain (probs : Array (Array (Array (Array Nat)))) (d : Decoder) (above left : Option Residue) (aboveY2 leftY2 : Levels) (seen : Seen) :
    (most : Nat) → Seen
  | 0 => seen
  | n + 1 =>
    let hasY2 := n % 3 ≠ 0
    let f := blocks probs d.data (coderOf d) hasY2 (fullIn above aboveY2) (fullIn left leftY2)
    match residualData probs hasY2 above left aboveY2 leftY2 d with
    | .ok (r, e) =>
      let y2 := r.y2.getD []
      let same := f.status = .complete && f.coder = coderOf e && (List.range 25).all fun i =>
        f.full i = !(Residue.block r y2 i).isEmpty &&
          (List.range 16).all fun k => f.levels i k = placed (if hasY2 ∧ 1 ≤ i ∧ i < 17 then 1 else 0) (Residue.block r y2 i) k
      let full := (List.range 25).countP f.full
      macroblockChain probs e left (some r) leftY2 (if hasY2 then y2 else leftY2)
        { seen with holds := seen.holds && same, count := seen.count + 1, whole := seen.whole + full } n
    | .error (.damaged "a level of 0 has another level behind it") => { seen with holds := seen.holds && f.status = .wrong, wrong := seen.wrong + 1 }
    | .error _ => { seen with used := seen.used + 1 }

/-- One bool from any state, with any number of bits in the word -/
def boolHolds (seed : Nat) : Bool :=
  let x := seed * 48271 % 2147483647 * 48271 % 2147483647
  let data := noise (x % 1000) 12
  let range := 128 + x / 7 % 128
  let d : Decoder := { data, used := 8 + x / 11 % 30, range, value := x / 13 % range }
  let p := if seed % 5 = 0 then #[0, 1, 254, 255][x % 4]! else x / 17 % 256
  let n := x / 19 % 56
  let (b, c) := bool data p (coderOf d)
  let (one, r, w) := wordBool p range (word data (coderOf d) n)
  (match readBool p d with
    | .ok (bit, e) => b = bit && c = coderOf e && 128 ≤ e.range && e.range ≤ 255 && e.value < e.range
    | .error _ => false) &&
  one = b && r = c.range && (d.used + n < c.bit || w = word data c (d.used + n - c.bit)) &&
  (List.range (56 - n)).all fun k =>
    word data (coderOf d) n + (2 * bitsAt data (d.used + n) k + 1) * 2 ^ (55 - n - k) = word data (coderOf d) (n + k) + 2 ^ (55 - n)

#guard (List.range 3000).all boolHolds

def Seen.sum (all : List Seen) : Seen := all.foldl .add {}

#guard Seen.sum ((List.range 4).map fun k => chains (blockChain defaultCoeffProbs[k]! · {} 400) 16 40) ==
  { count := 5242, whole := 26, largest := 132, used := 64, wrong := 0 }
#guard Seen.sum ((List.range 12).map fun k => chains (blockChain (strange k) · {} 600) 8 90) ==
  { count := 11270, whole := 71, largest := 1170, used := 71, wrong := 25 }
#guard chains (macroblockChain defaultCoeffProbs · none none [] [] {} 60) 8 300 == { count := 477, whole := 1716, used := 1 }
#guard Seen.sum ((List.range 3).map fun k => chains (macroblockChain ((Array.range 4).map fun i => strange (4 * k + i)) · none none [] [] {} 60) 8 900) ==
  { count := 579, whole := 4930, wrong := 17 }

end Kotsubu.Spec.Vp8.Places
