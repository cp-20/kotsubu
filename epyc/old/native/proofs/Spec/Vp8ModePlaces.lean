import Spec.Vp8Places

/-! # The modes read from the first partition of a VP8 key frame

`nextModes` has the numbers and the two edges of vp8/decoder.c. It uses the same
arithmetic decoder as the program for levels. `readModes` keeps the bottom edges
from one row to the next. `surely` reads the same small squares with the word
of 64 bits in C, where there is room to load four bytes at once.

The claims below concern successful reads of the definition. They do not say
what to do with a damaged file. -/

namespace Kotsubu.Spec.Vp8.Places

open Jpeg.Places (bitsAt)

/-- The order in the prediction code and in vp8_mode_probs. The three modes
    after HE have another order in the RFC. -/
def smallNumber : BMode → Nat
  | .dc => 0
  | .tm => 1
  | .ve => 2
  | .he => 3
  | .rd => 4
  | .vr => 5
  | .ld => 6
  | .vl => 7
  | .hd => 8
  | .hu => 9

def modeNumber (m : MbMode) : Nat := smallNumber m.context

/-- Both subscripts are in the order of the C table. -/
def modeProbs (up side : Nat) : Array Nat :=
  let index := #[0, 1, 2, 3, 5, 6, 4, 7, 8, 9]
  kfBmodeProbs[index[up % 16]!]![index[side % 16]!]!

def bottom (modes : Array BMode) : Array Nat := (modes.extract 12 16).map smallNumber

def rightEdge (modes : Array BMode) : Array Nat :=
  #[3, 7, 11, 15].map fun i => smallNumber modes[i]!

def dcEdge : Array Nat := #[0, 0, 0, 0]

def upOf (above : Option MbHeader) : Array Nat := (above.map fun m => bottom m.bModes).getD dcEdge

def sideOf (left : Option MbHeader) : Array Nat := (left.map fun m => rightEdge m.bModes).getD dcEdge

/-- The mode of one small square. On the fast path `more` loads bits before the
    first four decisions and before the remaining two or three. -/
def nextSmall (read : Nat → σ → Bool × σ) (more : σ → σ) (p : Nat → Nat) (s : σ) : Nat × σ :=
  let (b, s) := read (p 0) (more s)
  if !b then (0, s) else
  let (b, s) := read (p 1) s
  if !b then (1, s) else
  let (b, s) := read (p 2) s
  if !b then (2, s) else
  let (b, s) := read (p 3) s
  if !b then
    let (b, s) := read (p 4) (more s)
    if !b then (3, s) else
    let (b, s) := read (p 5) s
    (if b then 5 else 4, s)
  else
    let (b, s) := read (p 6) (more s)
    if !b then (6, s) else
    let (b, s) := read (p 7) s
    if !b then (7, s) else
    let (b, s) := read (p 8) s
    (if b then 9 else 8, s)

structure Squares where
  up : Array Nat
  side : Array Nat
  small : Array Nat := #[]
  deriving DecidableEq, Repr

/-- `read_small_modes` replaces the two neighbours after every square. -/
def readSmall (data : File) (up side : Array Nat) (c : Coder) : Squares × Coder :=
  (List.range 16).foldl (init := (Squares.mk up side #[], c)) fun (m, c) i =>
    let x := i % 4
    let y := i / 4
    let p := modeProbs m.up[x]! m.side[y]!
    let (v, c) := nextSmall (bool data) id (p[·]!) c
    (⟨m.up.set! x v, m.side.set! y v, m.small.push v⟩, c)

def squaresOf (modes : Array BMode) : Squares :=
  ⟨bottom modes, rightEdge modes, modes.map smallNumber⟩

def neighboursFit (above left : Option MbHeader) : Prop :=
  (∀ m ∈ above, m.bModes.size = 16) ∧ (∀ m ∈ left, m.bModes.size = 16)

/-- For every successful read of 16 small modes, including at the top and left
    edges of the picture, the program gives all 16, both edges and the next state. -/
def SmallModes : Prop :=
  ∀ (above left : Option MbHeader) (d e : Decoder) (ms : Array BMode),
    neighboursFit above left → (coderOf d).good → readBModes above left d = .ok (ms, e) →
    readSmall d.data (upOf above) (sideOf left) (coderOf d) = (squaresOf ms, coderOf e) ∧
    ms.size = 16 ∧ (coderOf e).good ∧ e.data = d.data

/- ---- The word of 64 bits ---- -/

/-- `pos` is the next byte, counted from the beginning of this partition. -/
structure Buffer where
  pos : Nat
  range : Nat
  value : Nat
  deriving DecidableEq, Repr

/-- The word contains the value of the arithmetic decoder, the bits of the data
    up to `pos`, and a 1. There is no requirement to load all the bits that fit. -/
abbrev Holds (data : File) (c : Coder) (b : Buffer) : Prop :=
  b.pos ≤ data.size ∧ c.bit ≤ 8 * b.pos ∧ 8 * b.pos ≤ c.bit + 55 ∧
  b.range = c.range ∧ b.value = word data c (8 * b.pos - c.bit)

def moreBits (data : File) (b : Buffer) : Buffer :=
  if b.value % 2 ^ 32 ≠ 0 then b else
  let zeros := if b.value = 0 then 64 else (b.value &&& (2 ^ 64 - b.value)).log2
  let next := bitsAt data (8 * b.pos) 32
  { b with pos := b.pos + 4, value := b.value + (2 * next + 1) * 2 ^ (zeros - 32) - 2 ^ zeros }

def bufferedBool (p : Nat) (b : Buffer) : Bool × Buffer :=
  let (one, range, value) := wordBool p b.range b.value
  (one, { b with range, value })

/-- The first eight probabilities come from one little-endian load. -/
def packedProbs (p : Array Nat) : Nat → Nat :=
  let chances := (p.extract 0 8).foldr (fun byte w => byte + 256 * w) 0
  fun i => if i = 8 then p[8]! else chances / 256 ^ i % 256

/-- A single square, even with probabilities that take seven bits at each
    decision. The fourth decision can move the word past its last loaded bit. -/
def FastSquare : Prop :=
  ∀ (data : File) (p : Array Nat) (c : Coder) (b : Buffer),
    p.size = 9 → (∀ v ∈ p, v < 256) → c.good → Holds data c b → b.pos + 8 ≤ data.size →
    let (v, next) := nextSmall (bool data) id (p[·]!) c
    let (m, last) := nextSmall bufferedBool (moreBits data) (packedProbs p) b
    m = v ∧ Holds data next last ∧ b.pos ≤ last.pos ∧ last.pos ≤ b.pos + 8 ∧ next.bit ≤ c.bit + 7 * 7

/-- `small_modes_surely` keeps the mode on the left in a local variable until
    the end of the row. -/
def surely (data : File) (up side : Array Nat) (b : Buffer) : Squares × Buffer :=
  (List.range 4).foldl (init := (Squares.mk up side #[], b)) fun (m, b) y =>
    let (m, mode, b) := (List.range 4).foldl (init := (m, m.side[y]! % 16, b)) fun (m, mode, b) x =>
      let p := modeProbs m.up[x]! mode
      let (v, b) := nextSmall bufferedBool (moreBits data) (packedProbs p) b
      ({ m with up := m.up.set! x v, small := m.small.push v }, v, b)
    ({ m with side := m.side.set! y mode }, b)

def edgeFits (edge : Array Nat) : Prop := edge.size = 4 ∧ ∀ v ∈ edge, v < 10

/-- When `next_modes` takes the fast path, it can replace `readSmall`. The word
    at the end must represent the same state for the following color mode. -/
def FastModes : Prop :=
  ∀ (data : File) (up side : Array Nat) (c : Coder) (b : Buffer),
    edgeFits up → edgeFits side → c.good → Holds data c b → b.pos + 140 ≤ data.size →
    let (slow, next) := readSmall data up side c
    let (fast, last) := surely data up side b
    fast = slow ∧ Holds data next last ∧ b.pos ≤ last.pos ∧ next.bit ≤ c.bit + 16 * 9 * 7

/- ---- A macroblock and a row ---- -/

/-- Only two parts of the frame header matter here. An absent probability
    stands for a flag of zero in the reader. -/
structure ModeProbs where
  segments : Option (Array Nat)
  skip : Option Nat
  deriving DecidableEq, Repr

def modeProbsOf (h : Header) : ModeProbs := ⟨h.segmentation.probs, h.probSkipFalse⟩

def ModeProbs.valid (p : ModeProbs) : Prop :=
  (∀ a ∈ p.segments, a.size = 3 ∧ ∀ v ∈ a, v < 256) ∧ (∀ v ∈ p.skip, v < 256)

structure Modes where
  segment : Nat
  skipped : Bool
  brightness : Nat
  color : Nat
  /-- Only with brightness 10 does C write or use these places. -/
  small : Array Nat
  deriving DecidableEq, Repr

def modesOf (m : MbHeader) : Modes :=
  { segment := m.segment, skipped := m.skip, brightness := (m.yMode.map modeNumber).getD 10
    color := modeNumber m.uvMode, small := if m.yMode.isNone then m.bModes.map smallNumber else #[] }

structure Neighbours where
  up : Array Nat
  side : Array Nat
  next : Modes
  deriving DecidableEq, Repr

def neighboursOf (m : MbHeader) : Neighbours :=
  ⟨bottom m.bModes, rightEdge m.bModes, modesOf m⟩

def nextSegment (data : File) (probs : Option (Array Nat)) (c : Coder) : Nat × Coder :=
  match probs with
  | none => (0, c)
  | some p =>
    let (high, c) := bool data p[0]! c
    let (low, c) := bool data (if high then p[2]! else p[1]!) c
    (2 * high.toNat + low.toNat, c)

def nextColor (data : File) (c : Coder) : Nat × Coder :=
  let (b, c) := bool data 142 c
  if !b then (0, c) else
  let (b, c) := bool data 114 c
  if !b then (2, c) else
  let (b, c) := bool data 183 c
  (if b then 1 else 3, c)

def nextModes (p : ModeProbs) (data : File) (up side : Array Nat) (c : Coder) : Neighbours × Coder :=
  let (segment, c) := nextSegment data p.segments c
  let (skipped, c) := match p.skip with
    | none => (false, c)
    | some chance => bool data chance c
  let (large, c) := bool data 145 c
  let (brightness, squares, c) :=
    if large then
      let (b, c) := bool data 156 c
      let (bit, c) := bool data (if b then 128 else 163) c
      let v := if b then (if bit then 1 else 3) else (if bit then 2 else 0)
      (v, Squares.mk (.replicate 4 v) (.replicate 4 v) #[], c)
    else
      (10, readSmall data up side c)
  let (color, c) := nextColor data c
  (⟨squares.up, squares.side, ⟨segment, skipped, brightness, color, squares.small⟩⟩, c)

/-- The segment, skip flag, all predictions, both edges and the next coder. -/
def NextModes : Prop :=
  ∀ (h : Header) (above left : Option MbHeader) (d e : Decoder) (m : MbHeader),
    (modeProbsOf h).valid → neighboursFit above left → (coderOf d).good →
    macroblockHeader h above left d = .ok (m, e) →
    nextModes (modeProbsOf h) d.data (upOf above) (sideOf left) (coderOf d) = (neighboursOf m, coderOf e) ∧
    m.bModes.size = 16 ∧ m.segment < 4 ∧ (coderOf e).good ∧ e.data = d.data

/-- C keeps `above` from one row to the next. Collect all the `next` fields
    that it gives to the reader of levels, in the order it sees them. -/
structure Rows where
  above : Array (Array Nat)
  modes : Array Modes := #[]
  deriving DecidableEq, Repr

def readModes (p : ModeProbs) (data : File) (r : Rows) (c : Coder) : Rows × Coder :=
  let (r, _, c) := (List.range r.above.size).foldl (init := (r, dcEdge, c)) fun (r, side, c) x =>
    let (m, c) := nextModes p data r.above[x]! side c
    ({ above := r.above.set! x m.up, modes := r.modes.push m.next }, m.side, c)
  (r, c)

def readRows (p : ModeProbs) (data : File) (w h : Nat) (c : Coder) : Rows × Coder :=
  (List.range h).foldl (init := (Rows.mk (.replicate w dcEdge) #[], c)) fun (r, c) _ => readModes p data r c

def rowsOf (w : Nat) (ms : Array MbHeader) : Rows :=
  { above := (ms.extract (ms.size - w) ms.size).map fun m => bottom m.bModes
    modes := ms.map modesOf }

/-- All calls of `read_modes`, starting with zeroes above and starting each row
    with zeroes on the left. This also checks the edges left by the last row. -/
def ModeRows : Prop :=
  ∀ (header : Header) (w h : Nat) (d e : Decoder) (ms : Array MbHeader),
    0 < w → 0 < h → (modeProbsOf header).valid → (coderOf d).good →
    macroblockHeaders header w h d = .ok (ms, e) →
    readRows (modeProbsOf header) d.data w h (coderOf d) = (rowsOf w ms, coderOf e) ∧
    ms.size = w * h ∧ (coderOf e).good ∧ e.data = d.data

end Kotsubu.Spec.Vp8.Places
