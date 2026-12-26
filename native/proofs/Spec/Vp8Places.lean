import Spec.Vp8
import Spec.JpegPlaces

/-! # The levels of VP8 as a small program

The definition moves through the data bit by bit, and keeps the levels in lists. Our reader
has many bits at once in one number with 64 bits, looks several bools up in a table, and writes
levels to their places. The program here stands between both: `bool` reads one bool, `step` one
level, and `blocks` those of a macroblock.

`Bools`, `Blocks` and `Macroblocks` say that it gives what the definition says, for all data
where the definition has a result. `Words` and `Filled` say that the number with 64 bits stands
for the same state, however many bits are in it. `LastBools` and `FilledShort` are about the last
bools before there are none. All of them are proven below. That one step of the
C code is one step of this program is not a part of this file. -/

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

/-- As long as the definition can go on, all 8 bits of the value are in the data, and the 1 is behind
    them. So something is left below the first byte of the word. Otherwise the reader in C says that
    data is missing, and refuses the file. -/
def Left : Prop :=
  ∀ (data : File) (c : Coder) (n : Nat), n ≤ 55 → word data c n % 2 ^ 56 ≠ 0

/-- `fill()` and `add_bits()` in C: k more bits behind those that are there -/
def Filled : Prop :=
  ∀ (data : File) (c : Coder) (n k : Nat), n + k ≤ 55 →
    word data c n + (2 * bitsAt data (c.bit + n) k + 1) * 2 ^ (55 - n - k) = word data c (n + k) + 2 ^ (55 - n)

/-- The word if the last bools have moved it d places further than there were bits. The value has
    these d bits of the data, but the word doesn't. -/
def Short (data : File) (c : Coder) (d w : Nat) : Prop :=
  d ≤ c.bit ∧ c.value % 2 ^ d = bitsAt data (c.bit - d) d ∧ w = (2 * (c.value / 2 ^ d) + 1) * 2 ^ (55 + d)

/-- If at least one bit is there, then a bool that uses up all of them is still right, and so is a
    sign behind it: the range is a multiple of a power of two then. The tables rely on this. They
    look at 24 bits or more, and a level up to 4 moves them by 31 places at most. -/
def LastBools : Prop :=
  ∀ (data : File) (c : Coder) (p n : Nat), p < 256 → c.good → 1 ≤ n → n ≤ 55 →
    let next := (bool data p c).2
    let (_, range, w) := wordBool p c.range (word data c n)
    let (b, after) := bool data 128 next
    let (negative, half, last) := wordBool 128 range w
    c.bit + n ≤ next.bit → Short data next (next.bit - (c.bit + n)) w ∧
      negative = b ∧ half = after.range ∧ Short data after (after.bit - (c.bit + n)) last

/-- `Filled` for such a word -/
def FilledShort : Prop :=
  ∀ (data : File) (c : Coder) (d k w : Nat), Short data c d w → d ≤ k → k ≤ 55 →
    w + (2 * bitsAt data (c.bit - d) k + 1) * 2 ^ (55 + d - k) = word data c (k - d) + 2 ^ (55 + d)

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

/- ---- Proofs: bools ---- -/

open Jpeg.Places (bit_small)

theorem bitsAt_add (data : File) (i n k : Nat) : bitsAt data i (n + k) = bitsAt data i n * 2 ^ k + bitsAt data (i + n) k := by
  induction k with
  | zero => simp [bitsAt]
  | succ k ih =>
    rw [← Nat.add_assoc, bitsAt, ih, bitsAt, Nat.pow_succ, Nat.add_assoc i n k]
    grind

theorem bitsAt_less (data : File) (i n : Nat) : bitsAt data i n < 2 ^ n := by
  induction n with
  | zero => simp [bitsAt]
  | succ n ih =>
    have := bit_small data (i + n)
    rw [bitsAt, Nat.pow_succ]
    omega

theorem moves_more (r : Nat) (h : 1 ≤ r) (h2 : r < 128) : moves r = moves (2 * r) + 1 := by
  have a : (2 * r).log2 = r.log2 + 1 := Nat.log2_two_mul (by omega)
  have b : r.log2 < 7 := (Nat.log2_lt (by omega)).2 (by omega)
  unfold moves
  omega

theorem moves_none (r : Nat) (h : 128 ≤ r) : moves r = 0 := by
  have : 7 ≤ r.log2 := (Nat.le_log2 (by omega)).2 (by omega)
  unfold moves
  omega

theorem moves_most (r : Nat) : moves r ≤ 7 := by unfold moves; omega

set_option maxRecDepth 8000 in
/-- An interval is as large as before after its moves. -/
theorem moved (r : Nat) (h : 1 ≤ r) (h2 : r ≤ 255) : 128 ≤ r * 2 ^ moves r ∧ r * 2 ^ moves r ≤ 255 := by
  have : ∀ r, r < 256 → 1 ≤ r → 128 ≤ r * 2 ^ moves r ∧ r * 2 ^ moves r ≤ 255 := by decide
  exact this r (by omega) h

theorem double_eq (n : Nat) (d : Decoder) (h : 1 ≤ d.range) (enough : 128 ≤ d.range * 2 ^ n) :
    Decoder.double n d = { d with used := d.used + moves d.range, range := d.range * 2 ^ moves d.range,
                                  value := d.value * 2 ^ moves d.range + bitsAt d.data d.used (moves d.range) } := by
  induction n generalizing d with
  | zero =>
    have := moves_none d.range (by omega)
    simp [Decoder.double, this, bitsAt]
  | succ n ih =>
    unfold Decoder.double
    split
    · next less =>
      rw [ih _ (by simp; omega) (by simp; rw [Nat.pow_succ] at enough; grind)]
      have m := moves_more d.range h less
      have first := bitsAt_add d.data d.used 1 (moves (2 * d.range))
      simp only [Decoder.shift]
      rw [m, Nat.add_comm (moves (2 * d.range)) 1, first]
      simp only [bitsAt, Nat.mul_zero, Nat.zero_add, Nat.add_zero]
      congr 1
      · omega
      · rw [Nat.pow_add]; grind
      · rw [Nat.pow_add]; grind
    · next less =>
      have := moves_none d.range (by omega)
      simp [this, bitsAt]

theorem split_less (range p : Nat) (h : 128 ≤ range) (hp : p < 256) : 1 ≤ split range p ∧ split range p < range := by
  unfold split
  have : (range - 1) * p / 256 < range - 1 := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    exact Nat.mul_lt_mul_of_pos_left hp (by omega)
  omega

/-- The state behind a bool is a good one again. -/
theorem bool_good (data : File) (p : Nat) (c : Coder) (hp : p < 256) (g : c.good) : (bool data p c).2.good := by
  obtain ⟨low, high, inside⟩ := g
  have s := split_less c.range p low hp
  have key : ∀ r v, 1 ≤ r → r ≤ 255 → v < r → ({ bit := c.bit + moves r, range := r * 2 ^ moves r, value := v * 2 ^ moves r + bitsAt data c.bit (moves r) } : Coder).good := by
    intro r v h1 h2 h3
    have m := moved r h1 h2
    refine ⟨m.1, m.2, ?_⟩
    have b := bitsAt_less data c.bit (moves r)
    have : (v + 1) * 2 ^ moves r ≤ r * 2 ^ moves r := Nat.mul_le_mul_right _ h3
    simp only
    rw [Nat.add_mul] at this
    omega
  unfold bool
  by_cases one : split c.range p ≤ c.value
  · simpa [one] using key (c.range - split c.range p) (c.value - split c.range p) (by omega) (by omega) (by omega)
  · simpa [one] using key (split c.range p) c.value (by omega) (by omega) (by omega)

theorem bools : Bools := by
  intro d e p b hp g h
  have good := bool_good d.data p (coderOf d) hp g
  obtain ⟨low, high, inside⟩ := g
  simp only [coderOf] at low high inside
  have s := split_less d.range p low hp
  have pow : (2 : Nat) ^ 7 = 128 := by decide
  unfold readBool at h
  cases hc : d.complete with
  | error f => simp [hc, bind, Except.bind] at h
  | ok _ =>
    simp only [hc, bind, Except.bind] at h
    rw [show 1 + (d.range - 1) * p / 256 = split d.range p from rfl] at h
    have both : bool d.data p (coderOf d) = (b, coderOf e) ∧ e.data = d.data := by
      by_cases one : split d.range p ≤ d.value
      · simp only [show ¬d.value < split d.range p by omega, ite_false, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [double_eq 7 _ (by simp; omega) (by simp only [pow]; omega)]
        simp [bool, coderOf, one]
      · simp only [show d.value < split d.range p by omega, ite_true, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [double_eq 7 _ (by simp; omega) (by simp only [pow]; omega)]
        simp [bool, coderOf, one]
    rw [both.1] at good
    exact ⟨both.1, good, both.2⟩

theorem filled : Filled := by
  intro data c n k h
  unfold word
  rw [bitsAt_add, Nat.pow_add, show 55 - n = (55 - n - k) + k by omega, Nat.pow_add, show 55 - (n + k) = 55 - n - k by omega,
    show 55 - n - k + k - k = 55 - n - k by omega]
  grind

/-- The value is in the highest byte of the word. -/
theorem word_eq (data : File) (c : Coder) (n : Nat) (h : n ≤ 55) :
    word data c n = c.value * 2 ^ 56 + (2 * bitsAt data c.bit n + 1) * 2 ^ (55 - n) ∧ (2 * bitsAt data c.bit n + 1) * 2 ^ (55 - n) < 2 ^ 56 := by
  have all : (2 : Nat) ^ 56 = 2 * 2 ^ n * 2 ^ (55 - n) := by rw [Nat.mul_assoc, ← Nat.pow_add, show n + (55 - n) = 55 by omega]
  have less := bitsAt_less data c.bit n
  constructor
  · unfold word; rw [all]; grind
  · rw [all]; exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)

theorem words : Words := by
  intro data c p n hp g hn
  have good := bool_good data p c hp g
  obtain ⟨low, high, inside⟩ := g
  have s := split_less c.range p low hp
  obtain ⟨eq, rest⟩ := word_eq data c n hn
  have key : ∀ (r v : Nat) (next : Coder), next = { bit := c.bit + moves r, range := r * 2 ^ moves r, value := v * 2 ^ moves r + bitsAt data c.bit (moves r) } → next.good →
      next.bit ≤ c.bit + n → (v * 2 ^ 56 + (2 * bitsAt data c.bit n + 1) * 2 ^ (55 - n)) * 2 ^ moves r % 2 ^ 64 = word data next (c.bit + n - next.bit) := by
    intro r v next is good fits
    subst is
    simp only at fits ⊢
    have m : moves r ≤ n := by omega
    rw [show c.bit + n - (c.bit + moves r) = n - moves r by omega]
    have w := word_eq data { bit := c.bit + moves r, range := r * 2 ^ moves r, value := v * 2 ^ moves r + bitsAt data c.bit (moves r) } (n - moves r) (by omega)
    have small := good.2.2
    have top := good.2.1
    have same : (v * 2 ^ 56 + (2 * bitsAt data c.bit n + 1) * 2 ^ (55 - n)) * 2 ^ moves r =
        word data { bit := c.bit + moves r, range := r * 2 ^ moves r, value := v * 2 ^ moves r + bitsAt data c.bit (moves r) } (n - moves r) := by
      have parts := bitsAt_add data c.bit (moves r) (n - moves r)
      rw [show moves r + (n - moves r) = n by omega] at parts
      unfold word
      simp only
      rw [parts, show 55 - (n - moves r) = (55 - n) + moves r by omega, show (2 : Nat) ^ 56 = 2 * 2 ^ (n - moves r) * 2 ^ moves r * 2 ^ (55 - n) by
        rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add, show n - moves r + (moves r + (55 - n)) = 55 by omega], Nat.pow_add]
      grind
    rw [same]
    apply Nat.mod_eq_of_lt
    simp only at small top w
    rw [w.1]
    have := w.2
    omega
  simp only [bool] at good ⊢
  unfold wordBool
  by_cases one : split c.range p ≤ c.value
  · have : split c.range p * 2 ^ 56 ≤ word data c n := by rw [eq]; omega
    simp only [one, this, decide_true, ite_true] at good ⊢
    refine ⟨trivial, trivial, fun fits => ?_⟩
    rw [← key (c.range - split c.range p) (c.value - split c.range p) _ rfl good fits, eq]
    congr 2
    rw [Nat.sub_mul]
    omega
  · have : ¬split c.range p * 2 ^ 56 ≤ word data c n := by rw [eq]; omega
    simp only [one, this, decide_false, ite_false] at good ⊢
    refine ⟨trivial, trivial, fun fits => ?_⟩
    rw [← key (split c.range p) c.value _ rfl good fits, eq]

theorem left : Left := by
  intro data c n h zero
  have parts : 2 ^ 56 = 2 ^ (55 - n) * (2 * 2 ^ n) := by
    rw [Nat.mul_comm 2, ← Nat.pow_succ, ← Nat.pow_add]
    congr 1
    omega
  have all := Nat.dvd_of_mod_eq_zero zero
  rw [word, parts, Nat.mul_comm _ (2 ^ (55 - n))] at all
  have even := Nat.dvd_trans (Nat.dvd_mul_right 2 (2 ^ n)) (Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos _) all)
  omega

theorem filled_short : FilledShort := by
  intro data c d k w ⟨hd, low, eq⟩ h1 h2
  subst eq
  have parts := bitsAt_add data (c.bit - d) d (k - d)
  rw [show d + (k - d) = k by omega, show c.bit - d + d = c.bit by omega, ← low] at parts
  have value := Nat.div_add_mod c.value (2 ^ d)
  unfold word
  rw [parts, show 55 - (k - d) = 55 + d - k by omega, show (2 : Nat) ^ (55 + d) = 2 ^ d * 2 ^ (k - d) * 2 ^ (55 + d - k) by
    rw [← Nat.pow_add, ← Nat.pow_add, show d + (k - d) + (55 + d - k) = 55 + d by omega]]
  generalize c.value / 2 ^ d = q at *
  generalize c.value % 2 ^ d = r at *
  rw [← value]
  grind

set_option maxRecDepth 8000 in
/-- A sign splits an even range into halves, so it moves the bits by one place. -/
theorem sign_half (range : Nat) (h : 128 ≤ range) (h2 : range ≤ 255) (even : 2 ∣ range) :
    split range 128 = range / 2 ∧ range - range / 2 = range / 2 ∧ moves (range / 2) = 1 := by
  have : ∀ r, r < 256 → 128 ≤ r → 2 ∣ r → split r 128 = r / 2 ∧ r - r / 2 = r / 2 ∧ moves (r / 2) = 1 := by decide
  exact this range (by omega) h even

theorem short_sign (data : File) (c : Coder) (d w : Nat) (g : c.good) (_ : d ≤ 7) (many : 2 ^ (d + 1) ∣ c.range) (s : Short data c d w) :
    let (b, after) := bool data 128 c
    let (negative, half, last) := wordBool 128 c.range w
    negative = b ∧ half = after.range ∧ after.bit = c.bit + 1 ∧ Short data after (d + 1) last := by
  have good := bool_good data 128 c (by omega) g
  obtain ⟨low, high, inside⟩ := g
  obtain ⟨hb, bits, eq⟩ := s
  obtain ⟨k, hk⟩ := many
  have even : 2 ∣ c.range := ⟨2 ^ d * k, by rw [hk, Nat.pow_succ]; grind⟩
  obtain ⟨s1, s2, s3⟩ := sign_half c.range low high even
  have twice : c.range = 2 * (2 ^ d * k) := by rw [hk, Nat.pow_succ]; grind
  have half : c.range / 2 = 2 ^ d * k := by omega
  have pos : 0 < 2 ^ d := Nat.two_pow_pos d
  have p55 : (2 : Nat) ^ (55 + d) = 2 ^ 55 * 2 ^ d := Nat.pow_add ..
  -- The word compares like the value.
  have same : split c.range 128 * 2 ^ 56 ≤ w ↔ split c.range 128 ≤ c.value := by
    rw [s1, half, eq, p55, show 2 ^ d * k * 2 ^ 56 = (2 * k) * (2 ^ 55 * 2 ^ d) by grind, Nat.mul_le_mul_right_iff (by omega), Nat.mul_comm (2 ^ d) k, ← Nat.le_div_iff_mul_le pos]
    omega
  -- What is left behind it, for both halves
  have key : ∀ v u : Nat, v < 2 ^ d * k → c.value = u * 2 ^ d + v →
      Short data { bit := c.bit + 1, range := c.range / 2 * 2 ^ 1, value := v * 2 ^ 1 + bitsAt data c.bit 1 } (d + 1) ((2 * (v / 2 ^ d) + 1) * 2 ^ (55 + d) * 2 ^ 1 % 2 ^ 64) := by
    intro v u less is
    have mods : c.value % 2 ^ d = v % 2 ^ d := by rw [is, Nat.add_comm, Nat.add_mul_mod_self_right]
    have next : bitsAt data (c.bit - d) (d + 1) = bitsAt data (c.bit - d) d * 2 + bitsAt data c.bit 1 := by
      rw [bitsAt_add, show c.bit - d + d = c.bit by omega]
    have b2 := bitsAt_less data c.bit 1
    have quotient : (v * 2 ^ 1 + bitsAt data c.bit 1) / 2 ^ (d + 1) = v / 2 ^ d := by
      rw [show (2 : Nat) ^ (d + 1) = 2 * 2 ^ d by rw [Nat.pow_succ, Nat.mul_comm], ← Nat.div_div_eq_div_mul]
      congr 1
      omega
    refine ⟨by simp only; omega, ?_, ?_⟩
    · simp only
      rw [show c.bit + 1 - (d + 1) = c.bit - d by omega, next, ← bits, mods, show (2 : Nat) ^ (d + 1) = 2 * 2 ^ d by rw [Nat.pow_succ, Nat.mul_comm], Nat.mod_mul,
        show (v * 2 ^ 1 + bitsAt data c.bit 1) / 2 = v by omega]
      omega
    · simp only
      rw [quotient, Nat.mul_assoc, ← Nat.pow_add, show 55 + d + 1 = 55 + (d + 1) by omega]
      apply Nat.mod_eq_of_lt
      have small : v / 2 ^ d < k := by rw [Nat.div_lt_iff_lt_mul pos, Nat.mul_comm]; exact less
      have top : k * 2 ^ (d + 1) ≤ 255 := by rw [Nat.mul_comm, ← hk]; exact high
      calc (2 * (v / 2 ^ d) + 1) * 2 ^ (55 + (d + 1)) < (2 * k) * 2 ^ (55 + (d + 1)) := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
        _ = k * 2 ^ (d + 1) * 2 ^ 56 := by rw [Nat.pow_add 2 55]; grind
        _ ≤ 255 * 2 ^ 56 := Nat.mul_le_mul_right _ top
        _ < 2 ^ 64 := by decide
  rw [s1] at same
  unfold bool wordBool
  simp only [s1]
  have swap := Nat.mul_comm (2 ^ d) k
  by_cases one : c.range / 2 ≤ c.value
  · simp only [one, same.2 one, decide_true, ite_true, s2, s3]
    refine ⟨trivial, trivial, trivial, ?_⟩
    have := key (c.value - c.range / 2) k (by omega) (by omega)
    have q : c.value / 2 ^ d = (c.value - 2 ^ d * k) / 2 ^ d + k := by
      rw [half] at one
      conv => lhs; rw [show c.value = c.value - 2 ^ d * k + 2 ^ d * k by omega]
      rw [Nat.add_mul_div_left _ _ pos]
    have less : w - c.range / 2 * 2 ^ 56 = (2 * ((c.value - c.range / 2) / 2 ^ d) + 1) * 2 ^ (55 + d) := by
      rw [eq, half, p55, q, show (2 * ((c.value - 2 ^ d * k) / 2 ^ d + k) + 1) * (2 ^ 55 * 2 ^ d) =
        (2 * ((c.value - 2 ^ d * k) / 2 ^ d) + 1) * (2 ^ 55 * 2 ^ d) + 2 ^ d * k * 2 ^ 56 by grind]
      omega
    rw [less]
    exact this
  · simp only [one, mt same.1 one, decide_false, ite_false, s3]
    refine ⟨trivial, trivial, trivial, ?_⟩
    have := key c.value 0 (by omega) (by omega)
    rw [← eq] at this
    exact this

theorem last_bools : LastBools := by
  intro data c p n hp g h1 hn
  have good := bool_good data p c hp g
  obtain ⟨low, high, inside⟩ := g
  have s := split_less c.range p low hp
  obtain ⟨eq, rest⟩ := word_eq data c n hn
  have key : ∀ (r v : Nat) (next : Coder), next = { bit := c.bit + moves r, range := r * 2 ^ moves r, value := v * 2 ^ moves r + bitsAt data c.bit (moves r) } → next.good →
      c.bit + n ≤ next.bit → 2 ^ (next.bit - (c.bit + n) + 1) ∣ next.range ∧
        Short data next (next.bit - (c.bit + n)) ((v * 2 ^ 56 + (2 * bitsAt data c.bit n + 1) * 2 ^ (55 - n)) * 2 ^ moves r % 2 ^ 64) := by
    intro r v next is good far
    subst is
    simp only at far ⊢
    have most := moves_most r
    obtain ⟨d, hd⟩ : ∃ d, moves r = n + d := ⟨moves r - n, by omega⟩
    have small : v * 2 ^ (n + d) + bitsAt data c.bit (n + d) < 256 := by have := good.2.2; have := good.2.1; simp only [hd] at *; omega
    rw [hd, show c.bit + (n + d) - (c.bit + n) = d by omega]
    have less := bitsAt_less data (c.bit + n) d
    have parts := bitsAt_add data c.bit n d
    have value : v * 2 ^ (n + d) + bitsAt data c.bit (n + d) = (v * 2 ^ n + bitsAt data c.bit n) * 2 ^ d + bitsAt data (c.bit + n) d := by
      rw [parts, Nat.pow_add]; grind
    have quotient : (v * 2 ^ (n + d) + bitsAt data c.bit (n + d)) / 2 ^ d = v * 2 ^ n + bitsAt data c.bit n := by
      rw [value, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos d), Nat.div_eq_of_lt less, Nat.zero_add]
    refine ⟨⟨r * 2 ^ (n - 1), ?_⟩, by simp only; omega, ?_, ?_⟩
    · rw [Nat.mul_comm (2 ^ (d + 1)), Nat.mul_assoc, ← Nat.pow_add, show n - 1 + (d + 1) = n + d by omega]
    · simp only
      rw [show c.bit + (n + d) - d = c.bit + n by omega, value, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt less]
    · simp only
      rw [quotient]
      have same : (v * 2 ^ 56 + (2 * bitsAt data c.bit n + 1) * 2 ^ (55 - n)) * 2 ^ (n + d) = (2 * (v * 2 ^ n + bitsAt data c.bit n) + 1) * 2 ^ (55 + d) := by
        rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add, show 55 - n + (n + d) = 55 + d by omega,
          show 56 + (n + d) = n + 1 + (55 + d) by omega, Nat.pow_add 2 (n + 1), Nat.pow_succ]
        grind
      rw [same]
      apply Nat.mod_eq_of_lt
      rw [value] at small
      have all : (256 : Nat) = 2 ^ (8 - d) * 2 ^ d := by rw [← Nat.pow_add, show 8 - d + d = 8 by omega]
      have q : v * 2 ^ n + bitsAt data c.bit n < 2 ^ (8 - d) := by
        have : (v * 2 ^ n + bitsAt data c.bit n) * 2 ^ d < 2 ^ (8 - d) * 2 ^ d := by omega
        exact Nat.lt_of_mul_lt_mul_right this
      calc (2 * (v * 2 ^ n + bitsAt data c.bit n) + 1) * 2 ^ (55 + d) < (2 * 2 ^ (8 - d)) * 2 ^ (55 + d) := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
        _ = 2 ^ 64 := by rw [Nat.mul_assoc, ← Nat.pow_add, show 8 - d + (55 + d) = 63 by omega]
  -- The first bool, and then the sign
  have both : ∀ (r v : Nat) (next : Coder), next = { bit := c.bit + moves r, range := r * 2 ^ moves r, value := v * 2 ^ moves r + bitsAt data c.bit (moves r) } → next.good →
      let w := (v * 2 ^ 56 + (2 * bitsAt data c.bit n + 1) * 2 ^ (55 - n)) * 2 ^ moves r % 2 ^ 64
      let (b, after) := bool data 128 next
      let (negative, half, last) := wordBool 128 next.range w
      c.bit + n ≤ next.bit → Short data next (next.bit - (c.bit + n)) w ∧ negative = b ∧ half = after.range ∧ Short data after (after.bit - (c.bit + n)) last := by
    intro r v next is good w far
    obtain ⟨many, short⟩ := key r v next is good far
    have most : next.bit ≤ c.bit + 7 := by have := moves_most r; rw [is]; simp only; omega
    obtain ⟨a, h, bit, d⟩ := short_sign data next _ _ good (by omega) many short
    refine ⟨short, a, h, ?_⟩
    rw [bit, show next.bit + 1 - (c.bit + n) = next.bit - (c.bit + n) + 1 by omega]
    exact d
  simp only [bool] at good
  by_cases one : split c.range p ≤ c.value
  · have : split c.range p * 2 ^ 56 ≤ word data c n := by rw [eq]; omega
    simp only [one, decide_true, ite_true] at good
    have all := both (c.range - split c.range p) (c.value - split c.range p) _ rfl good
    have w : word data c n - split c.range p * 2 ^ 56 = (c.value - split c.range p) * 2 ^ 56 + (2 * bitsAt data c.bit n + 1) * 2 ^ (55 - n) := by
      rw [eq, Nat.sub_mul]; omega
    have first : (bool data p c).2 = ⟨c.bit + moves (c.range - split c.range p), (c.range - split c.range p) * 2 ^ moves (c.range - split c.range p),
        (c.value - split c.range p) * 2 ^ moves (c.range - split c.range p) + bitsAt data c.bit (moves (c.range - split c.range p))⟩ := by simp [bool, one]
    have word_first : wordBool p c.range (word data c n) = (true, (c.range - split c.range p) * 2 ^ moves (c.range - split c.range p),
        ((c.value - split c.range p) * 2 ^ 56 + (2 * bitsAt data c.bit n + 1) * 2 ^ (55 - n)) * 2 ^ moves (c.range - split c.range p) % 2 ^ 64) := by
      simp only [wordBool, this, decide_true, ite_true, w]
    simp only [first, word_first]
    exact all
  · have : ¬split c.range p * 2 ^ 56 ≤ word data c n := by rw [eq]; omega
    simp only [one, decide_false, Bool.false_eq_true, ite_false] at good
    have all := both (split c.range p) c.value _ rfl good
    have first : (bool data p c).2 = ⟨c.bit + moves (split c.range p), split c.range p * 2 ^ moves (split c.range p),
        c.value * 2 ^ moves (split c.range p) + bitsAt data c.bit (moves (split c.range p))⟩ := by simp [bool, one]
    have word_first : wordBool p c.range (word data c n) = (false, split c.range p * 2 ^ moves (split c.range p),
        (c.value * 2 ^ 56 + (2 * bitsAt data c.bit n + 1) * 2 ^ (55 - n)) * 2 ^ moves (split c.range p) % 2 ^ 64) := by
      simp only [wordBool, this, decide_false, Bool.false_eq_true, ite_false]
      rw [eq]
    simp only [first, word_first]
    exact all

/- ---- Proofs: a block ---- -/

/-- What the definition does with a bool, and the program with the same one -/
theorem step_ok {data : File} {q : Nat} {Y : Bool → Reader β} {d e : Decoder} {a : β} (hq : q < 256) (g : (coderOf d).good) (hd : d.data = data)
    (h : (readBool q >>= Y) d = .ok (a, e)) :
    ∃ b n, Y b n = .ok (a, e) ∧ bool data q (coderOf d) = (b, coderOf n) ∧ (coderOf n).good ∧ n.data = data := by
  subst hd
  simp only [bind, StateT.bind, Except.bind] at h
  cases hr : readBool q d with
  | error f => simp [hr] at h
  | ok r =>
    obtain ⟨b, n⟩ := r
    simp only [hr] at h
    have := bools d n q b hq g hr
    exact ⟨b, n, h, this.1, this.2.1, this.2.2⟩

theorem extra_ok {data : File} (probs : List Nat) {Y : Nat → Reader β} {d e : Decoder} {a : β} (hq : ∀ q ∈ probs, q < 256) (g : (coderOf d).good)
    (hd : d.data = data) (h : (readBits probs >>= Y) d = .ok (a, e)) :
    ∃ x n, Y x n = .ok (a, e) ∧ (∀ found, extra data probs found (coderOf d) = (found * 2 ^ probs.length + x, coderOf n)) ∧ (coderOf n).good ∧ n.data = data := by
  induction probs generalizing Y d with
  | nil => exact ⟨0, d, by simpa [readBits] using h, by simp [extra], g, hd⟩
  | cons p rest ih =>
    rw [readBits, bind_assoc] at h
    obtain ⟨b, n, h, eq, g, hd⟩ := step_ok (hq p (by simp)) g hd h
    rw [bind_assoc] at h
    obtain ⟨x, n, h, all, g, hd⟩ := ih (fun q m => hq q (by simp [m])) g hd h
    refine ⟨_, n, by simpa using h, ?_, g, hd⟩
    intro found
    simp only [extra, eq, all, List.length_cons, Nat.pow_succ]
    congr 1
    grind

/-- `step` without the places: a level, or none -/
def level (data : File) (p : Array Nat) (afterZero : Bool) (c : Coder) : Option Int × Coder :=
  let (goesOn, c) := if afterZero then (true, c) else bool data p[0]! c
  if !goesOn then (none, c)
  else
    let (isLevel, c) := bool data p[1]! c
    if !isLevel then (some 0, c)
    else
      let (n, c) := size data p c
      let (negative, c) := bool data 128 c
      (some (if negative then -n else n), c)

/-- What the definition does behind a token of a level that isn't 0 -/
theorem value_ok {data : File} {base : Nat} (probs : List Nat) {d e : Decoder} {a : Option Int} (hq : ∀ q ∈ probs, q < 256) (some_base : 1 ≤ base)
    (g : (coderOf d).good) (hd : d.data = data)
    (h : (readBits probs >>= fun x => if base + x = 0 then pure (some 0) else flag >>= fun b => pure (some (if b then -((base + x : Nat) : Int) else ((base + x : Nat) : Int)))) d = .ok (a, e)) :
    (let (x, c) := extra data probs 0 (coderOf d)
     let (negative, c) := bool data 128 c
     ((some (if negative then -((base + x : Nat) : Int) else ((base + x : Nat) : Int)) : Option Int), c)) = (a, coderOf e) ∧ (coderOf e).good ∧ e.data = data := by
  obtain ⟨x, n, h, all, g, hd⟩ := extra_ok probs hq g hd h
  rw [ite_eq_right (by omega)] at h
  obtain ⟨b, n, h, eq, g, hd⟩ := step_ok (by omega) g hd h
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  simp [all, eq, g, hd]

theorem level_ok {data : File} {p : Array Nat} (hp : ∀ i : Nat, p[i]! < 256) {afterZero : Bool} {d e : Decoder} {a : Option Int} (g : (coderOf d).good) (hd : d.data = data)
    (h : readLevel p afterZero d = .ok (a, e)) :
    level data p afterZero (coderOf d) = (a, coderOf e) ∧ (coderOf e).good ∧ e.data = data := by
  have rest : ∀ {d : Decoder}, (coderOf d).good → d.data = data →
      (coeffTreeWithoutEob.read p >>= fun t => match t with
        | .eob => pure none
        | .value base extra => readBits extra >>= fun x => if base + x = 0 then pure (some 0) else flag >>= fun b => pure (some (if b then -((base + x : Nat) : Int) else ((base + x : Nat) : Int)))) d = .ok (a, e) →
      level data p true (coderOf d) = (a, coderOf e) ∧ (coderOf e).good ∧ e.data = data := by
    intro d g hd h
    simp only [coeffTreeWithoutEob, Tree.read, bind_assoc] at h
    obtain ⟨b1, n, h, e1, g, hd⟩ := step_ok (hp 1) g hd h
    cases b1
    · simp only [Bool.false_eq_true, ite_false, pure] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [level, e1, g, hd]
    simp only [ite_true, bind_assoc] at h
    obtain ⟨b2, n, h, e2, g, hd⟩ := step_ok (hp 2) g hd h
    cases b2
    · simp only [Bool.false_eq_true, ite_false, pure_bind] at h
      simp [level, size, *]
      have v := value_ok [] (by simp) (by omega) g hd h
      simp [extra] at v
      exact v
    simp only [ite_true, bind_assoc] at h
    obtain ⟨b3, n, h, e3, g, hd⟩ := step_ok (hp 3) g hd h
    cases b3
    · simp only [Bool.false_eq_true, ite_false, bind_assoc] at h
      obtain ⟨b4, n, h, e4, g, hd⟩ := step_ok (hp 4) g hd h
      cases b4
      · simp only [Bool.false_eq_true, ite_false, pure_bind] at h
        simp [level, size, *]
        have v := value_ok [] (by simp) (by omega) g hd h
        simp [extra] at v
        exact v
      simp only [ite_true, bind_assoc] at h
      obtain ⟨b5, n, h, e5, g, hd⟩ := step_ok (hp 5) g hd h
      cases b5 <;> simp only [Bool.false_eq_true, ite_false, ite_true, pure_bind] at h
      · simp [level, size, extra, *]
        have v := value_ok [] (by simp) (by omega) g hd h
        simp [extra] at v
        exact v
      · simp [level, size, extra, *]
        have v := value_ok [] (by simp) (by omega) g hd h
        simp [extra] at v
        exact v
    simp only [ite_true, bind_assoc] at h
    obtain ⟨b6, n, h, e6, g, hd⟩ := step_ok (hp 6) g hd h
    cases b6
    · simp only [Bool.false_eq_true, ite_false, bind_assoc] at h
      obtain ⟨b7, n, h, e7, g, hd⟩ := step_ok (hp 7) g hd h
      cases b7 <;> simp only [Bool.false_eq_true, ite_false, ite_true, pure_bind] at h
      · simp [level, size, extra, *]
        have v := value_ok _ (by simp) (by omega) g hd h
        simp [extra] at v
        exact v
      · simp [level, size, extra, *]
        have v := value_ok _ (by simp) (by omega) g hd h
        simp [extra] at v
        exact v
    simp only [ite_true, bind_assoc] at h
    obtain ⟨b8, n, h, e8, g, hd⟩ := step_ok (hp 8) g hd h
    cases b8
    · simp only [Bool.false_eq_true, ite_false, bind_assoc] at h
      obtain ⟨b9, n, h, e9, g, hd⟩ := step_ok (hp 9) g hd h
      cases b9 <;> simp only [Bool.false_eq_true, ite_false, ite_true, pure_bind] at h
      · simp [level, size, extra, *]
        have v := value_ok _ (by simp) (by omega) g hd h
        simp [extra] at v
        exact v
      · simp [level, size, extra, *]
        have v := value_ok _ (by simp) (by omega) g hd h
        simp [extra] at v
        exact v
    · simp only [ite_true, bind_assoc] at h
      obtain ⟨b9, n, h, e9, g, hd⟩ := step_ok (hp 10) g hd h
      cases b9 <;> simp only [Bool.false_eq_true, ite_false, ite_true, pure_bind] at h
      · simp [level, size, extra, *]
        have v := value_ok _ (by simp) (by omega) g hd h
        simp [extra] at v
        exact v
      · simp [level, size, extra, *]
        have v := value_ok _ (by simp) (by omega) g hd h
        simp [extra] at v
        exact v
  unfold readLevel at h
  cases afterZero
  · simp only [Bool.false_eq_true, ite_false, coeffTree, Tree.read, bind_assoc] at h
    obtain ⟨b, n, h, e0, g, hd⟩ := step_ok (hp 0) g hd h
    cases b
    · simp only [Bool.false_eq_true, ite_false, pure] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [level, e0, g, hd]
    · simp only [ite_true] at h
      have := rest g hd h
      simpa [level, e0] using this
  · simp only [ite_true] at h
    exact rest g hd h

theorem after_step (probs : Array (Array (Array Nat))) (data : File) (s : State) (n : Nat) :
    after probs data s (n + 1) = after probs data (step probs data s) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [after, ih, after]

theorem after_end (probs : Array (Array (Array Nat))) (data : File) (s : State) (h : s.status = .complete) (n : Nat) : after probs data s n = s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [after, ih, step, ite_eq_left (by simp [h])]

/-- `step` with `level` -/
theorem step_level (probs : Array (Array (Array Nat))) (data : File) (s : State) (h : s.status = .running) (less : s.place < 16) :
    step probs data s = match level data probs[coeffBands[s.place]!]![s.context]! s.afterZero s.coder with
      | (none, c) => { s with status := .complete, coder := c }
      | (some x, c) => { s with
          coder := c, place := s.place + 1, context := min x.natAbs 2, afterZero := x = 0
          levels := if x = 0 then s.levels else set s.levels zigzag[s.place]! x } := by
  have sizes : ∀ c, 1 ≤ (size data probs[coeffBands[s.place]!]![s.context]! c).1 := by
    intro c
    unfold size
    repeat' split
    all_goals simp_all
    all_goals omega
  rw [step, ite_eq_right (by simp [h]), ite_eq_right (by omega)]
  unfold level
  simp only
  generalize (if s.afterZero = true then (true, s.coder) else bool data probs[coeffBands[s.place]!]![s.context]![0]! s.coder) = r
  obtain ⟨goesOn, c⟩ := r
  cases goesOn
  · rfl
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  generalize bool data probs[coeffBands[s.place]!]![s.context]![1]! c = r
  obtain ⟨isLevel, c⟩ := r
  cases isLevel
  · simp
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  have := sizes c
  generalize size data probs[coeffBands[s.place]!]![s.context]! c = r at this ⊢
  obtain ⟨n, c⟩ := r
  simp only at this ⊢
  generalize bool data 128 c = r
  obtain ⟨negative, c⟩ := r
  cases negative
  · have zero : (n : Int) ≠ 0 := by omega
    simp [show n ≠ 0 by omega]
  · have zero : -(n : Int) ≠ 0 := by omega
    simp [zero]

theorem zigzag_inj : ∀ i, i < 16 → ∀ j, j < 16 → zigzag[i]! = zigzag[j]! → i = j := by decide

theorem levels_ok {probs : Array (Array (Array Nat))} (hp : small probs) {data : File} (n : Nat) (hn : n ≤ 16) {context : Nat} {afterZero : Bool} {d e : Decoder} {levels : Levels}
    (g : (coderOf d).good) (hd : d.data = data) (h : readLevels probs n context afterZero d = .ok (levels, e)) (s : State)
    (running : s.status = .running) (coder : s.coder = coderOf d) (place : s.place = 16 - n) (hc : s.context = context) (hz : s.afterZero = afterZero)
    (rest : ∀ j, s.place ≤ j → j < 16 → s.levels zigzag[j]! = 0) :
    let t := after probs data s (n + 1)
    t.status = .complete ∧ t.coder = coderOf e ∧ (coderOf e).good ∧ e.data = data ∧ t.place = s.place + levels.length ∧
      ∀ j, j < 16 → t.levels zigzag[j]! = if j < s.place then s.levels zigzag[j]! else levels.getD (j - s.place) 0 := by
  induction n generalizing context afterZero d levels s with
  | zero =>
    cases afterZero
    · simp only [readLevels, rule, Bool.not_false, ite_true, bind, StateT.bind, Except.bind, liftM, monadLift, MonadLift.monadLift, StateT.lift, pure, StateT.pure, Except.pure,
        Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have : step probs data s = { s with status := .complete } := by
        rw [step, ite_eq_right (by simp [running]), ite_eq_left (by omega)]
        simp [hz]
      simp only [after, this]
      refine ⟨by simp, coder, g, hd, by simp, fun j hj => ?_⟩
      rw [ite_eq_left (by omega)]
    · simp [readLevels, rule, bind, StateT.bind, Except.bind, liftM, monadLift, MonadLift.monadLift, StateT.lift] at h
  | succ n ih =>
    rw [readLevels] at h
    simp only [bind, StateT.bind, Except.bind] at h
    have index : 15 - n = s.place := by omega
    rw [index] at h
    cases hl : readLevel probs[coeffBands[s.place]!]![context]! afterZero d with
    | error f => simp [hl] at h
    | ok r =>
      obtain ⟨x, m⟩ := r
      simp only [hl] at h
      have one := level_ok (fun i => hp _ _ i) g hd hl
      have go := step_level probs data s running (by omega)
      rw [hc, hz, coder, one.1] at go
      rw [after_step]
      cases x with
      | none =>
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only at go
        rw [go, after_end _ _ _ rfl]
        refine ⟨rfl, rfl, one.2.1, one.2.2, by simp, fun j hj => ?_⟩
        by_cases less : j < s.place
        · simp [less]
        · simpa [less] using rest j (by omega) hj
      | some x =>
        simp only [StateT.bind, bind, Except.bind] at h go
        cases hr : readLevels probs n (min x.natAbs 2) (decide (x = 0)) m with
        | error f => simp [hr] at h
        | ok r =>
          obtain ⟨others, o⟩ := r
          simp only [hr, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have next := ih (by omega) one.2.1 one.2.2 hr (step probs data s) (by rw [go]; exact running) (by rw [go]) (by rw [go]; simp only; omega) (by rw [go]) (by rw [go]) (by
            intro j h1 h2
            rw [go] at h1 ⊢
            simp only at h1 ⊢
            have other : zigzag[j]! ≠ zigzag[s.place]! := fun same => by
              have := zigzag_inj j h2 s.place (by omega) same
              omega
            split
            · exact rest j (by omega) h2
            · simpa [set, other] using rest j (by omega) h2)
          refine ⟨next.1, next.2.1, next.2.2.1, next.2.2.2.1, ?_, fun j hj => ?_⟩
          · rw [next.2.2.2.2.1, go]; simp only [List.length_cons]; omega
          · rw [next.2.2.2.2.2 j hj, go]
            simp only
            by_cases less : j < s.place
            · have other : zigzag[j]! ≠ zigzag[s.place]! := fun same => by
                have := zigzag_inj j hj s.place (by omega) same
                omega
              rw [ite_eq_left (by omega), ite_eq_left less]
              split
              · rfl
              · simp [set, other]
            · by_cases same : j = s.place
              · subst same
                rw [ite_eq_left (show s.place < s.place + 1 by omega), ite_eq_right (show ¬s.place < s.place by omega)]
                simp only [Nat.sub_self, List.getD_cons_zero]
                split
                · next zero => rw [rest _ (by omega) hj, zero]
                · simp [set]
              · rw [ite_eq_right (by omega), ite_eq_right (by omega), show j - s.place = (j - (s.place + 1)) + 1 by omega, List.getD_cons_succ]

theorem place_found : ∀ i, i < 16 → ∃ j, j < 16 ∧ zigzag[j]! = i ∧ (List.range 16).find? (zigzag[·]! = i) = some j := by decide

theorem blocks_right : Blocks := by
  intro probs d e first context levels hp g hf _ h
  have := levels_ok hp (16 - first) (by omega) g rfl h (begin (coderOf d) first context) rfl rfl (by simp [begin]; omega) rfl rfl (by simp [begin])
  obtain ⟨status, coder, good, same, place, found⟩ := this
  have enough : after probs d.data (begin (coderOf d) first context) 17 = after probs d.data (begin (coderOf d) first context) (16 - first + 1) := by
    have : first = 0 ∨ first = 1 := by omega
    rcases this with rfl | rfl
    · rfl
    · exact (congrArg (step probs d.data) rfl).trans (by rw [step, ite_eq_left (by simp [status])])
  simp only [enough]
  refine ⟨status, coder, good, same, place, fun i hi => ?_⟩
  obtain ⟨j, hj, rfl, at_j⟩ := place_found i hi
  rw [found j hj, placed, at_j]
  simp [begin]

/- ---- Proofs: a macroblock ---- -/

/-- The levels in these arrays, or none outside of the frame -/
def outside (squares : Option (Array Levels)) (k : Nat) : Levels := (squares.map (·[k]!)).getD []

theorem get_push (known : Array Levels) (x : Levels) (i : Nat) :
    (known.push x)[i]! = if i = known.size then x else known[i]! := by
  by_cases last : i = known.size
  · simp [last]
  · simp [last, getElem!_def, Array.getElem?_push]

/-- What is known after the first blocks of a plane: the program has the same levels as the definition, and all other blocks
    are as before. -/
structure Plane (first base m : Nat) (known : Array Levels) (before now : Found) : Prop where
  complete : now.status = .complete
  size : known.size = m
  full : ∀ i, i < m → now.full (base + i) = !known[i]!.isEmpty
  levels : ∀ i, i < m → ∀ k, k < 16 → now.levels (base + i) k = placed first known[i]! k
  others : ∀ j, (j < base ∨ base + m ≤ j) → now.full j = before.full j ∧ now.levels j = before.levels j

/-- One block, if the definition reads the levels of the same one -/
theorem block_ok {probs : Array (Array (Array (Array Nat)))} (hp : ∀ k : Nat, small probs[k]!) {data : File} {hasY2 : Bool} {above left : Nat → Bool} {f : Found} {i first : Nat}
    (status : f.status = .complete) (there : ¬(i = 0 ∧ (!hasY2) = true)) (hf : (if hasY2 = true ∧ 1 ≤ i ∧ i < 17 then 1 else 0) = first) {a l : Levels}
    (ha : (if (blockAbove i).1 then f.full else above) (blockAbove i).2 = !a.isEmpty) (hl : (if (blockLeft i).1 then f.full else left) (blockLeft i).2 = !l.isEmpty)
    {d e : Decoder} {levels : Levels} (g : (coderOf d).good) (hd : d.data = data) (coder : f.coder = coderOf d)
    (h : readLevels probs[kindOf hasY2 i]! (16 - first) (firstContext a l) false d = .ok (levels, e)) :
    let t := block probs data hasY2 above left f i
    t.status = .complete ∧ t.coder = coderOf e ∧ (coderOf e).good ∧ e.data = data ∧ t.full i = !levels.isEmpty ∧ (∀ k, k < 16 → t.levels i k = placed first levels k) ∧
      ∀ j, j ≠ i → t.full j = f.full j ∧ t.levels j = f.levels j := by
  subst hd
  have small_first : first ≤ 1 := by rw [← hf]; split <;> omega
  have context : firstContext a l ≤ 2 := by
    unfold firstContext
    cases a.isEmpty <;> cases l.isEmpty <;> decide
  have r := blocks_right probs[kindOf hasY2 i]! d e first (firstContext a l) levels (hp _) g small_first context h
  simp only at r
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := r
  have same : ((if (blockAbove i).1 then f.full else above) (blockAbove i).2).toNat + ((if (blockLeft i).1 then f.full else left) (blockLeft i).2).toNat = firstContext a l := by
    rw [ha, hl]; rfl
  unfold block
  rw [ite_eq_right (by simp [status] at there ⊢; exact there)]
  simp only [hf, same, coder]
  refine ⟨r1, r2, r3, r4, ?_, ?_, ?_⟩
  · simp only [ite_true, r5]
    cases levels <;> simp
  · intro k hk
    simpa using r6 k hk
  · intro j hj
    simp [hj]

theorem plane_ok {probs : Array (Array (Array (Array Nat)))} (hp : ∀ k : Nat, small probs[k]!) {data : File} {hasY2 : Bool} {above left : Nat → Bool} {q : Array (Array (Array Nat))}
    {base n first : Nat} {aboves lefts : Option (Array Levels)} (hb : 1 ≤ base) (hn : 1 ≤ n)
    (kind : ∀ i, i < n * n → probs[kindOf hasY2 (base + i)]! = q) (start : ∀ i, i < n * n → (if hasY2 = true ∧ 1 ≤ base + i ∧ base + i < 17 then 1 else 0) = first)
    (up : ∀ i, i < n * n → blockAbove (base + i) = if i < n then (false, base + (i + n * (n - 1))) else (true, base + (i - n)))
    (side : ∀ i, i < n * n → blockLeft (base + i) = if i % n = 0 then (false, base + (i + n - 1)) else (true, base + (i - 1)))
    (hA : ∀ i, i < n * n → above (base + i) = !(outside aboves i).isEmpty) (hL : ∀ i, i < n * n → left (base + i) = !(outside lefts i).isEmpty)
    {f : Found} (status : f.status = .complete) {d : Decoder} (g : (coderOf d).good) (hd : d.data = data) (coder : f.coder = coderOf d) (m : Nat) (hm : m ≤ n * n)
    {e : Decoder} {known : Array Levels}
    (h : ((List.range m).foldlM (init := (#[] : Array Levels)) (fun known i => do
      return known.push (← readLevels q (16 - first) (firstContext (if i < n then outside aboves (i + n * (n - 1)) else known[i - n]!) (if i % n = 0 then outside lefts (i + n - 1) else known[i - 1]!)) false)) : Reader (Array Levels)) d = .ok (known, e)) :
    let t := (List.range m).foldl (fun f i => block probs data hasY2 above left f (base + i)) f
    Plane first base m known f t ∧ t.coder = coderOf e ∧ (coderOf e).good ∧ e.data = data := by
  induction m generalizing known e with
  | zero =>
    simp only [List.range_zero, List.foldlM_nil, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨⟨status, rfl, by simp, by simp, fun _ _ => ⟨rfl, rfl⟩⟩, coder, g, hd⟩
  | succ m ih =>
    rw [List.range_succ, List.foldlM_append] at h
    simp only [bind, StateT.bind, Except.bind] at h
    split at h
    · simp at h
    next r hr =>
    obtain ⟨old, o⟩ := r
    obtain ⟨p, coder2, g2, hd2⟩ := ih (by omega) hr
    simp only [List.foldlM_cons, List.foldlM_nil, bind, StateT.bind, Except.bind] at h
    split at h
    · simp at h
    next r hr2 =>
    split at hr2
    · simp at hr2
    next r3 hr3 =>
    obtain ⟨levels, o2⟩ := r3
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq] at hr2
    subst hr2
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    generalize (List.range m).foldl (fun f i => block probs data hasY2 above left f (base + i)) f = now at p coder2 ⊢
    rw [← kind m (by omega)] at hr3
    have ha : (if (blockAbove (base + m)).1 then now.full else above) (blockAbove (base + m)).2 =
        !(if m < n then outside aboves (m + n * (n - 1)) else old[m - n]!).isEmpty := by
      rw [up m (by omega)]
      by_cases top : m < n
      · have : m + n * (n - 1) < n * n := by
          obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
          simp only [Nat.add_sub_cancel, Nat.mul_add, Nat.mul_one]
          omega
        simpa [top] using hA _ this
      · simpa [top] using p.full (m - n) (by omega)
    have hl : (if (blockLeft (base + m)).1 then now.full else left) (blockLeft (base + m)).2 =
        !(if m % n = 0 then outside lefts (m + n - 1) else old[m - 1]!).isEmpty := by
      rw [side m (by omega)]
      by_cases edge : m % n = 0
      · have : m + n - 1 < n * n := by
          obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero edge
          have : k < n := by
            have : n * k < n * n := by omega
            exact Nat.lt_of_mul_lt_mul_left this
          have : n * (k + 1) ≤ n * n := Nat.mul_le_mul_left n this
          rw [Nat.mul_add] at this
          omega
        simpa [edge] using hL _ this
      · have : m ≠ 0 := fun zero => edge (by simp [zero])
        simpa [edge] using p.full (m - 1) (by omega)
    have b := block_ok hp p.complete (by omega) (start m (by omega)) ha hl g2 hd2 coder2 hr3
    simp only at b
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := b
    refine ⟨⟨b1, by simp [p.size], ?_, ?_, ?_⟩, b2, b3, b4⟩
    · intro i hi
      rw [get_push, p.size]
      by_cases last : i = m
      · subst last; simpa using b5
      · rw [(b7 (base + i) (by omega)).1, p.full i (by omega)]; simp [last]
    · intro i hi k hk
      rw [get_push, p.size]
      by_cases last : i = m
      · subst last; simpa using b6 k hk
      · rw [(b7 (base + i) (by omega)).2, p.levels i (by omega) k hk]; simp [last]
    · intro j hj
      have := b7 j (by omega)
      have old := p.others j (by omega)
      exact ⟨this.1.trans old.1, this.2.trans old.2⟩

theorem placed_none (first k : Nat) : placed first [] k = 0 := by
  unfold placed
  cases (List.range 16).find? (zigzag[·]! = k) <;> simp

theorem full_y (r : Option Residue) (y2 : Levels) (i : Nat) (h : i < 16) : fullIn r y2 (1 + i) = !(outside (r.map (·.y)) i).isEmpty := by
  cases r <;> simp [fullIn, Residue.block, outside, Residue.empty, show 1 + i < 17 by omega, show 1 + i - 1 = i by omega, h]

theorem full_u (r : Option Residue) (y2 : Levels) (i : Nat) (h : i < 4) : fullIn r y2 (17 + i) = !(outside (r.map (·.u)) i).isEmpty := by
  cases r <;> simp [fullIn, Residue.block, outside, Residue.empty, show ¬17 + i < 17 by omega, show 17 + i < 21 by omega, show 17 + i - 17 = i by omega, h]

theorem full_v (r : Option Residue) (y2 : Levels) (i : Nat) (h : i < 4) : fullIn r y2 (21 + i) = !(outside (r.map (·.v)) i).isEmpty := by
  cases r <;> simp [fullIn, Residue.block, outside, Residue.empty, show ¬21 + i < 17 by omega, show ¬21 + i < 21 by omega, show 21 + i - 21 = i by omega, h]

theorem all_blocks : List.range 25 = 0 :: ((List.range 16).map (1 + ·) ++ (List.range 4).map (17 + ·) ++ (List.range 4).map (21 + ·)) := by decide

theorem macroblocks_right : Macroblocks := by
  intro probs d e hasY2 above left aboveY2 leftY2 r hp g h
  generalize same : d.data = data
  unfold residualData at h
  simp only [bind, StateT.bind, Except.bind] at h
  split at h
  · simp at h
  next r0 h0 =>
  obtain ⟨y2, d0⟩ := r0
  simp only at h
  split at h
  · simp at h
  next r1 h1 =>
  obtain ⟨y, d1⟩ := r1
  simp only at h
  split at h
  · simp at h
  next r2 h2 =>
  obtain ⟨u, d2⟩ := r2
  simp only at h
  split at h
  · simp at h
  next r3 h3 =>
  obtain ⟨v, d3⟩ := r3
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  unfold blocks
  rw [all_blocks]
  simp only [List.foldl_cons, List.foldl_append, List.foldl_map]
  -- Y2
  have first : let t := block probs data hasY2 (fullIn above aboveY2) (fullIn left leftY2) { status := .complete, coder := coderOf d, full := fun _ => false, levels := fun _ _ => 0 } 0
      t.status = .complete ∧ t.coder = coderOf d0 ∧ (coderOf d0).good ∧ d0.data = data ∧ t.full 0 = !(y2.getD []).isEmpty ∧ ∀ k, k < 16 → t.levels 0 k = placed 0 (y2.getD []) k := by
    cases hasY2
    · simp only [given, Bool.false_eq_true, ite_false, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
      obtain ⟨rfl, rfl⟩ := h0
      simp [block, placed_none, g, same]
    · simp only [given, ite_true, Functor.map, StateT.map, bind, Except.bind] at h0
      split at h0
      · simp at h0
      next r hr =>
      obtain ⟨levels, o⟩ := r
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
      obtain ⟨rfl, rfl⟩ := h0
      have := block_ok (i := 0) (first := 0) (above := fullIn above aboveY2) (left := fullIn left leftY2) (hasY2 := true) (a := aboveY2) (l := leftY2)
        (f := { status := .complete, coder := coderOf d, full := fun _ => false, levels := fun _ _ => 0 }) hp rfl (by simp) (by simp) rfl rfl g same rfl hr
      exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2.1⟩
  generalize block probs data hasY2 (fullIn above aboveY2) (fullIn left leftY2) _ 0 = f0 at first ⊢
  obtain ⟨s0, c0, g0, e0, full0, levels0⟩ := first
  -- Y
  have p1 := plane_ok (above := fullIn above aboveY2) (left := fullIn left leftY2) (hasY2 := hasY2) (base := 1) (n := 4) (first := if hasY2 then 1 else 0) (q := probs[if hasY2 then 0 else 3]!)
    (aboves := above.map (·.y)) (lefts := left.map (·.y)) hp (by omega) (by omega) (by intro i hi; simp [kindOf, show ¬17 ≤ 1 + i by omega])
    (by intro i hi; simp [show 1 + i < 17 by omega]) (by decide) (by decide) (full_y above aboveY2) (full_y left leftY2) s0 g0 e0 c0 (4 * 4) (by omega) h1
  simp only at p1
  generalize (List.range 16).foldl _ f0 = f1 at p1 ⊢
  obtain ⟨p1, c1, g1, e1⟩ := p1
  -- U
  have p2 := plane_ok (above := fullIn above aboveY2) (left := fullIn left leftY2) (hasY2 := hasY2) (base := 17) (n := 2) (first := 0) (q := probs[2]!)
    (aboves := above.map (·.u)) (lefts := left.map (·.u)) hp (by omega) (by omega) (by intro i hi; simp [kindOf])
    (by intro i hi; simp) (by decide) (by decide) (full_u above aboveY2) (full_u left leftY2) p1.complete g1 e1 c1 (2 * 2) (by omega) h2
  simp only at p2
  generalize (List.range 4).foldl _ f1 = f2 at p2 ⊢
  obtain ⟨p2, c2, g2, e2⟩ := p2
  -- V
  have p3 := plane_ok (above := fullIn above aboveY2) (left := fullIn left leftY2) (hasY2 := hasY2) (base := 21) (n := 2) (first := 0) (q := probs[2]!)
    (aboves := above.map (·.v)) (lefts := left.map (·.v)) hp (by omega) (by omega) (by intro i hi; simp [kindOf, show 17 ≤ 21 + i by omega])
    (by intro i hi; simp [show ¬21 + i < 17 by omega]) (by decide) (by decide) (full_v above aboveY2) (full_v left leftY2) p2.complete g2 e2 c2 (2 * 2) (by omega) h3
  simp only at p3
  generalize (List.range 4).foldl _ f2 = f3 at p3 ⊢
  obtain ⟨p3, c3, g3, e3⟩ := p3
  refine ⟨p3.complete, c3, g3, e3, ?_⟩
  intro i hi
  have parts : i = 0 ∨ (∃ k, k < 16 ∧ i = 1 + k) ∨ (∃ k, k < 4 ∧ i = 17 + k) ∨ ∃ k, k < 4 ∧ i = 21 + k := by
    by_cases a : i = 0
    · exact .inl a
    by_cases b : i < 17
    · exact .inr (.inl ⟨i - 1, by omega, by omega⟩)
    by_cases c : i < 21
    · exact .inr (.inr (.inl ⟨i - 17, by omega, by omega⟩))
    · exact .inr (.inr (.inr ⟨i - 21, by omega, by omega⟩))
  rcases parts with rfl | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
  · rw [(p3.others 0 (by omega)).1, (p2.others 0 (by omega)).1, (p1.others 0 (by omega)).1, (p3.others 0 (by omega)).2, (p2.others 0 (by omega)).2, (p1.others 0 (by omega)).2]
    exact ⟨by simpa [Residue.block] using full0, fun k hk => by simpa [Residue.block] using levels0 k hk⟩
  · rw [(p3.others _ (by omega)).1, (p2.others _ (by omega)).1, (p3.others _ (by omega)).2, (p2.others _ (by omega)).2]
    refine ⟨?_, fun j hj => ?_⟩
    · simpa [Residue.block, show 1 + k ≠ 0 by omega, show 1 + k < 17 by omega] using p1.full k hk
    · simpa [Residue.block, show 1 + k ≠ 0 by omega, show 1 + k < 17 by omega] using p1.levels k hk j hj
  · rw [(p3.others _ (by omega)).1, (p3.others _ (by omega)).2]
    refine ⟨?_, fun j hj => ?_⟩
    · simpa [Residue.block, show 17 + k ≠ 0 by omega, show ¬17 + k < 17 by omega, show 17 + k < 21 by omega] using p2.full k hk
    · simpa [Residue.block, show 17 + k ≠ 0 by omega, show ¬17 + k < 17 by omega, show 17 + k < 21 by omega] using p2.levels k hk j hj
  · refine ⟨?_, fun j hj => ?_⟩
    · simpa [Residue.block, show 21 + k ≠ 0 by omega, show ¬21 + k < 17 by omega, show ¬21 + k < 21 by omega] using p3.full k hk
    · simpa [Residue.block, show 21 + k ≠ 0 by omega, show ¬21 + k < 17 by omega, show ¬21 + k < 21 by omega] using p3.levels k hk j hj

/-- info: 'Kotsubu.Spec.Vp8.Places.bools' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bools

/-- info: 'Kotsubu.Spec.Vp8.Places.words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms words

/-- info: 'Kotsubu.Spec.Vp8.Places.filled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms filled

/-- info: 'Kotsubu.Spec.Vp8.Places.blocks_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms blocks_right

/-- info: 'Kotsubu.Spec.Vp8.Places.last_bools' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms last_bools

/-- info: 'Kotsubu.Spec.Vp8.Places.filled_short' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms filled_short

/-- info: 'Kotsubu.Spec.Vp8.Places.macroblocks_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms macroblocks_right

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
