import Spec.Files
import Spec.Vp8Filter

/-! # Key frames of VP8, the lossy pictures in WebP files (RFC 6386)

The parts follow the RFC: Vp8Bits.lean has the arithmetic coder (7, 8),
Vp8Header.lean the frame header (9, 19), Vp8Modes.lean the modes of macroblocks
(10, 11), Vp8Tokens.lean the levels (13), Vp8Transform.lean the steps and the
transforms (14), Vp8Predict.lean the predictions (12), and Vp8Filter.lean the
filter (15). This file puts them together. -/

namespace Kotsubu.Spec.Vp8

/- ---- Predictions and residues (14.5) ---- -/

/-- A plane while it's decoded, and its squares so far -/
structure Canvas where
  plane : Samples
  pieces : Array Piece

/-- Add a residue to the prediction of n × n samples, and put the sum at (x, y) (14.5) -/
def Canvas.draw (canvas : Canvas) (x y n : Nat) (prediction : Array Nat) (residue : Array Int) : Canvas :=
  { canvas with
    plane := (List.range (n * n)).foldl (init := canvas.plane) fun plane i =>
      plane.set (x + i % n) (y + i / n) (clamp255 (prediction[i]! + residue[i]!)) }

/-- Remember what this square is made of -/
def Canvas.note (canvas : Canvas) (number x y side : Nat) (prediction : Array Nat) (terms : List Term) : Canvas :=
  let prediction := prediction.map fun (v : Nat) => (v : Rat)
  { canvas with pieces := canvas.pieces.push { plane := number, x, y, side, prediction, terms } }

/-- The patterns of a square of 4 × 4 samples with the levels and steps of a block -/
def Block.terms (block : Block) : List Term :=
  (List.range 16).map fun k => { pattern := dctPatterns[k]!, step := block.step k, level := block.levels[k]! }

/-- The same for a macroblock with Y2 -/
def macroblockTerms (y2 : Block) (y : Array Block) : List Term :=
  (List.range 256).map fun n =>
    let (block, k) := if n < 16 then (y2, n) else (y[(n - 16) / 15]!, (n - 16) % 15 + 1)
    { pattern := macroblockPatterns[n]!, step := block.step k, level := block.levels[k]! }

/-- The brightness of the macroblock at (x, y) -/
def drawY (steps : Steps) (mb : MbHeader) (residue : Residue) (x y : Nat) (canvas : Canvas) : Read Canvas :=
  match mb.yMode with
  | some mode => do
    -- Y2 has the first number of each subblock (14.2).
    let y2 := Block.of 0 (residue.y2.getD []) steps.secondMean steps.secondWaves
    let firsts ← inverseWht y2.products
    let blocks := residue.y.map fun levels => Block.of 1 levels steps.mean steps.waves
    let squares ← (blocks.zip firsts).mapM fun (block, first) => inverseDct (block.products.set! 0 first)
    let prediction := predict canvas.plane x y 16 mode
    let all := Array.ofFn fun i : Fin 256 =>
      let column := i.val % 16
      let row := i.val / 16
      squares[4 * (row / 4) + column / 4]![4 * (row % 4) + column % 4]!
    return (canvas.draw x y 16 prediction all).note 0 x y 16 prediction (macroblockTerms y2 blocks)
  | none =>
    -- Each subblock is predicted from the ones before (12.3).
    (List.range 16).foldlM (init := canvas) fun canvas i => do
      let block := Block.of 0 residue.y[i]! steps.mean steps.waves
      let square ← inverseDct block.products
      let prediction := predictInMacroblock canvas.plane x y i mb.bModes[i]!
      let left := x + 4 * (i % 4)
      let top := y + 4 * (i / 4)
      return (canvas.draw left top 4 prediction square).note 0 left top 4 prediction block.terms

/-- The color with this number, 1 or 2, of the macroblock at (x, y) in its plane -/
def drawColor (number : Nat) (steps : Steps) (mode : MbMode) (levels : Array Levels) (x y : Nat) (canvas : Canvas) :
    Read Canvas :=
  let whole := predict canvas.plane x y 8 mode
  (List.range 4).foldlM (init := canvas) fun canvas i => do
    let block := Block.of 0 levels[i]! steps.colorMean steps.colorWaves
    let square ← inverseDct block.products
    let left := 4 * (i % 2)
    let top := 4 * (i / 2)
    let prediction := Array.ofFn fun k : Fin 16 => whole[8 * (top + k.val / 4) + left + k.val % 4]!
    return (canvas.draw (x + left) (y + top) 4 prediction square).note number (x + left) (y + top) 4 prediction
      block.terms

/- ---- The frame ---- -/

/-- A frame of w × h macroblocks, up to its last partition -/
structure Frame where
  header : Header
  w : Nat
  h : Nat
  mbs : Array MbHeader
  residues : Array Residue

/-- Decode a plane whose macroblocks have n × n samples, but don't smooth it -/
def Frame.draw (frame : Frame) (n : Nat) (one : Steps → MbHeader → Residue → (x y : Nat) → Canvas → Read Canvas) :
    Read Canvas :=
  let empty : Canvas := { plane := .make (frame.w * n) (frame.h * n) fun _ _ => 0, pieces := #[] }
  (List.range (frame.w * frame.h)).foldlM (init := empty) fun canvas i =>
    let mb := frame.mbs[i]!
    one (frame.header.steps mb.segment) mb frame.residues[i]! (n * (i % frame.w)) (n * (i / frame.w)) canvas

/-- What the filter has to know about macroblock i (15.1) -/
def Frame.filtered (frame : Frame) (i : Nat) : Filtered :=
  let mb := frame.mbs[i]!
  let residue := frame.residues[i]!
  let bPred := mb.yMode.isNone
  let hasLevels := [residue.y2.toArray, residue.y, residue.u, residue.v].any (·.any fun levels => !levels.isEmpty)
  { level := frame.header.filterLevelOf mb.segment bPred, inner := bPred || hasLevels }

/-- Smooth a plane whose macroblocks have n × n samples, and cut it to w × h samples.
    The simple filter leaves the colors alone (15.2). -/
def Frame.finish (frame : Frame) (n w h : Nat) (plane : Samples) : Grid UInt8 :=
  let mbs := Array.ofFn fun i : Fin (frame.w * frame.h) => frame.filtered i
  let simple := frame.header.simpleFilter
  let smooth := if simple && n = 8 then plane else filterPlane simple frame.header.sharpness n frame.w mbs plane
  .make w h fun x y => .ofNat (smooth.at x y)

/-- The segments that macroblocks can be in -/
def Header.segments (h : Header) : List Nat := if h.segmentation.probs.isSome then List.range 4 else [0]

/-- The filter with the largest level of all macroblocks that this header allows -/
def Header.smoothing (h : Header) : Smoothing where
  simple := h.simpleFilter
  level := (h.segments.flatMap fun s => [h.filterLevelOf s false, h.filterLevelOf s true]).foldl max 0
  sharpness := h.sharpness

/-- Read all partitions. Macroblocks cover the whole picture, so the last ones can be
    outside of it in part (9.1). -/
def readFrame (f : File) (tag : Tag) : Read Frame := do
  let w := (tag.width + 15) / 16
  let h := (tag.height + 15) / 16
  let first ← Decoder.start (← part f tagSize tag.firstPartSize)
  let (header, decoder) ← frameHeader.run first
  let (mbs, _) ← (macroblockHeaders header w h).run decoder
  let others ← tokenPartitions f (tagSize + tag.firstPartSize) header.partitions
  let residues ← readResidues header w h mbs (← others.mapM Decoder.start).toArray
  return { header, w, h, mbs, residues }

end Vp8

open Vp8 in
/-- The key frame in the data of a VP8 chunk, without alpha -/
def readVp8 (f : File) : Read Video := do
  let tag ← readTag f
  let frame ← readFrame f tag
  let y ← frame.draw 16 drawY
  let u ← frame.draw 8 fun steps mb residue => drawColor 1 steps mb.uvMode residue.u
  let v ← frame.draw 8 fun steps mb residue => drawColor 2 steps mb.uvMode residue.v
  let colorW := (tag.width + 1) / 2
  let colorH := (tag.height + 1) / 2
  return {
    w := tag.width
    h := tag.height
    y := frame.finish 16 tag.width tag.height y.plane
    u := frame.finish 8 colorW colorH u.plane
    v := frame.finish 8 colorW colorH v.plane
    alpha := none
    pieces := (y.pieces ++ u.pieces ++ v.pieces).toList
    steps := frame.header.segments.map frame.header.steps
    smoothing := frame.header.smoothing }

end Kotsubu.Spec
