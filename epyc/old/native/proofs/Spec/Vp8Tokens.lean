import Spec.Vp8Modes

/-! # The levels of a macroblock (RFC 6386, 13)

What the prediction misses is stored as levels: 16 for each subblock, one for
each pattern of a transform. A macroblock without B_PRED has another 16 levels,
called Y2. They stand for the first levels of its 16 subblocks of Y, which are
missing there. Tokens store levels in the zigzag order, and stop behind the last
one that isn't 0. -/

namespace Kotsubu.Spec.Vp8

/-- `dct_token` (13.2) -/
inductive Token where
  /-- `dct_eob`: all other levels are 0. -/
  | eob
  /-- The absolute value of a level: this number and an offset, whose bits have
      these probabilities (`DCTextra`) -/
  | value (base : Nat) (extra : List Nat)
  deriving DecidableEq

/-- `coeff_tree` without its first node (13.2) -/
def coeffTreeWithoutEob : Tree Token :=
  .node 1 (.leaf (.value 0 [])) <| .node 2 (.leaf (.value 1 [])) <| .node 3
    (.node 4 (.leaf (.value 2 [])) (.node 5 (.leaf (.value 3 [])) (.leaf (.value 4 []))))
    (.node 6
      (.node 7 (.leaf (.value 5 [159])) (.leaf (.value 7 [165, 145])))
      (.node 8
        (.node 9 (.leaf (.value 11 [173, 148, 140])) (.leaf (.value 19 [176, 155, 140, 135])))
        (.node 10 (.leaf (.value 35 [180, 157, 141, 134, 130]))
          (.leaf (.value 67 [254, 254, 243, 230, 196, 177, 153, 140, 133, 130, 129])))))

/-- `coeff_tree` (13.2) -/
def coeffTree : Tree Token := .node 0 (.leaf .eob) coeffTreeWithoutEob

/-- The first number of each token, as in the RFC's comments: 0 to 4, and then
    `dct_cat1` to `dct_cat6` -/
def Token.first : Token → Option Nat
  | .eob => none
  | .value base _ => some base

#guard (coeffTree.codes.map fun (code, token) => (code, token.first)) == [("0", none), ("10", some 0), ("110", some 1),
  ("11100", some 2), ("111010", some 3), ("111011", some 4), ("111100", some 5), ("111101", some 7),
  ("1111100", some 11), ("1111101", some 19), ("1111110", some 35), ("1111111", some 67)]
-- Each token starts where the one before ends.
#guard (coeffTreeWithoutEob.codes.map fun (_, token) => match token with
  | .eob => (0, 0)
  | .value base extra => (base, base + 2 ^ extra.length)) ==
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 7), (7, 11), (11, 19), (19, 35), (35, 67), (67, 67 + 2048)]

/-- `coeff_bands` (13.3) -/
def coeffBands : Array Nat := #[0, 1, 2, 3, 6, 4, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7]

/-- The place of each token in a square of 4 × 4 patterns, row by row (`zigzag` in
    20.16). It goes back and forth along the diagonals. -/
def zigzag : Array Nat := #[0, 1, 4, 8, 5, 2, 3, 6, 9, 12, 13, 10, 7, 11, 14, 15]

#guard zigzag.toList.mergeSort == List.range 16
#guard (zigzag.toList.map fun k => k % 4 + k / 4) == [0, 1, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 5, 5, 6]

/-- The levels in the order of their tokens, up to the end of a square. A square
    without levels has none. -/
abbrev Levels := List Int

/-- The next level, or none at the end of the square (13.2). There is no end after
    a level of 0. -/
def readLevel (probs : Array Nat) (afterZero : Bool) : Reader (Option Int) := do
  match ← (if afterZero then coeffTreeWithoutEob else coeffTree).read probs with
  | .eob => return none
  | .value base extra =>
    let value := base + (← readBits extra)
    if value = 0 then return some 0
    return some (if ← flag then -value else value)

/-- The levels from place 16 - n on (`residual_block()` in 19.3, 13.3). For all but
    the first one, the context is the absolute value of the one before, up to 2.

    A 0 "guarantees that a non-zero coefficient will appear later in this block"
    (13.3), so levels of 0 up to the end of a square are "malformed input" (20.16).
    Decoders differ for it: libwebp doesn't count them as levels of a macroblock if
    only Y2 has them, and the filter doesn't smooth the edges in it. -/
def readLevels (probs : Array (Array (Array Nat))) : (n context : Nat) → (afterZero : Bool) → Reader Levels
  | 0, _, afterZero => do
    rule "a level of 0 has another level behind it" (!afterZero)
    return []
  | n + 1, context, afterZero => do
    match ← readLevel probs[coeffBands[15 - n]!]![context]! afterZero with
    | none => return []
    | some level => return level :: (← readLevels probs n (min level.natAbs 2) (level = 0))

/-- The levels of a macroblock (13, `residual_data()` in 19.3) -/
structure Residue where
  /-- None if the macroblock has no Y2, because it has B_PRED -/
  y2 : Option Levels
  /-- 16 subblocks. Behind Y2, they start at place 1. -/
  y : Array Levels
  /-- 4 subblocks for each color -/
  u : Array Levels
  v : Array Levels
  deriving Inhabited

/-- Those of a skipped macroblock (13.1) -/
def Residue.empty (hasY2 : Bool) : Residue where
  y2 := if hasY2 then some [] else none
  y := .replicate 16 []
  u := .replicate 4 []
  v := .replicate 4 []

/-- The context of the first level in a subblock: how many of the two subblocks
    above and to the left have levels (13.3) -/
def firstContext (above left : Levels) : Nat := (!above.isEmpty).toNat + (!left.isEmpty).toNat

/-- The levels of n × n subblocks in a plane, row by row, from this place on (13.3).
    Above and to the left are the same planes of the neighbours. Outside of the
    frame, there are no levels. -/
def readPlane (probs : Array (Array (Array Nat))) (first n : Nat) (above left : Option (Array Levels)) :
    Reader (Array Levels) :=
  (List.range (n * n)).foldlM (init := #[]) fun known i => do
    let outside (squares : Option (Array Levels)) (k : Nat) : Levels := (squares.map (·[k]!)).getD []
    let a := if i < n then outside above (i + n * (n - 1)) else known[i - n]!
    let l := if i % n = 0 then outside left (i + n - 1) else known[i - 1]!
    return known.push (← readLevels probs (16 - first) (firstContext a l) false)

/-- `residual_data()` (19.3). The first index of the probabilities is the kind of
    plane (13.3). For Y2, the macroblocks above and to the left are the last ones
    in the column and the row which have Y2. -/
def residualData (probs : Array (Array (Array (Array Nat)))) (hasY2 : Bool) (above left : Option Residue)
    (aboveY2 leftY2 : Levels) : Reader Residue := do
  let y2 ← given hasY2 (some <$> readLevels probs[1]! 16 (firstContext aboveY2 leftY2) false) none
  let y ← readPlane probs[if hasY2 then 0 else 3]! (if hasY2 then 1 else 0) 4 (above.map (·.y)) (left.map (·.y))
  let u ← readPlane probs[2]! 0 2 (above.map (·.u)) (left.map (·.u))
  let v ← readPlane probs[2]! 0 2 (above.map (·.v)) (left.map (·.v))
  return { y2, y, u, v }

/-- The last levels of Y2 at these places -/
def lastY2 (known : Array Residue) (places : List Nat) : Levels := (places.findSome? fun i => known[i]!.y2).getD []

/-- The levels of macroblock i, after those above and to the left. A skipped one has
    none. -/
def readResidue (header : Header) (w : Nat) (mbs : Array MbHeader) (known : Array Residue) (i : Nat) :
    Reader (Array Residue) := do
  let mb := mbs[i]!
  let hasY2 := mb.yMode.isSome
  let (above, left) := neighbours w known i
  let column := (List.range (i / w)).map fun n => i - (n + 1) * w
  let row := (List.range (i % w)).map fun n => i - (n + 1)
  let residue ← given (!mb.skip)
    (residualData header.coeffProbs hasY2 above left (lastY2 known column) (lastY2 known row)) (.empty hasY2)
  return known.push residue

/-- The levels of all macroblocks. Row y is in partition y modulo their number
    (9.5). -/
def readResidues (header : Header) (w h : Nat) (mbs : Array MbHeader) (partitions : Array Decoder) :
    Read (Array Residue) := do
  let row := fun ((known, decoders) : Array Residue × Array Decoder) (y : Nat) => do
    let k := y % decoders.size
    let readRow := (List.range w).foldlM (fun known x => readResidue header w mbs known (y * w + x)) known
    let (known, decoder) ← readRow.run decoders[k]!
    return (known, decoders.set! k decoder)
  return (← (List.range h).foldlM row (#[], partitions)).1

end Kotsubu.Spec.Vp8
