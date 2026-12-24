import Spec.Files
import Spec.Vp8Filter

/-! # Key frames of VP8, the lossy pictures in WebP files (RFC 6386)

The parts follow the RFC: Vp8Bits.lean has the arithmetic coder (7, 8),
Vp8Header.lean the frame header (9, 19), Vp8Modes.lean the modes of macroblocks
(10, 11), Vp8Tokens.lean the levels (13), Vp8Transform.lean the steps and the
transforms (14), Vp8Predict.lean the predictions (12), and Vp8Filter.lean the
filter (15). This file puts them together.

The RFC says that a decoder in its section 20 defines the format, and not the
text (1). So this decoder counts wherever the text leaves a question open. -/

namespace Kotsubu.Spec.Vp8

/- ---- Predictions and residues (14.5) ---- -/

/-- A plane while it's decoded, and what was predicted for its squares of 4 × 4
    samples so far -/
structure Canvas where
  plane : Samples
  predictions : Array (Array Nat)

/-- Add a residue to the prediction of n × n samples, and put the sum at (x, y) (14.5) -/
def Canvas.draw (canvas : Canvas) (x y n : Nat) (prediction : Array Nat) (residue : Array Int) : Canvas :=
  { canvas with
    plane := (List.range (n * n)).foldl (init := canvas.plane) fun plane i =>
      plane.set (x + i % n) (y + i / n) (clamp255 (prediction[i]! + residue[i]!)) }

/-- Square i of n × n samples, whose squares of 4 × 4 are numbered row by row -/
def square (samples : Array Nat) (n i : Nat) : Array Nat :=
  Array.ofFn fun k : Fin 16 => samples[n * (4 * (i / (n / 4)) + k.val / 4) + 4 * (i % (n / 4)) + k.val % 4]!

/-- Remember a prediction of n × n samples -/
def Canvas.note (canvas : Canvas) (n : Nat) (prediction : Array Nat) : Canvas :=
  { canvas with predictions := canvas.predictions ++ (Array.range (n / 4 * (n / 4))).map (square prediction n) }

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
    return (canvas.draw x y 16 prediction all).note 16 prediction
  | none =>
    -- Each subblock is predicted from the ones before (12.3).
    (List.range 16).foldlM (init := canvas) fun canvas i => do
      let block := Block.of 0 residue.y[i]! steps.mean steps.waves
      let square ← inverseDct block.products
      let prediction := predictInMacroblock canvas.plane x y i mb.bModes[i]!
      return (canvas.draw (x + 4 * (i % 4)) (y + 4 * (i / 4)) 4 prediction square).note 4 prediction

/-- One of the colors of the macroblock at (x, y) in its plane -/
def drawColor (steps : Steps) (mode : MbMode) (levels : Array Levels) (x y : Nat) (canvas : Canvas) : Read Canvas :=
  let prediction := predict canvas.plane x y 8 mode
  (List.range 4).foldlM (init := canvas.note 8 prediction) fun canvas i => do
    let block := Block.of 0 levels[i]! steps.colorMean steps.colorWaves
    let residue ← inverseDct block.products
    return canvas.draw (x + 4 * (i % 2)) (y + 4 * (i / 2)) 4 (square prediction 8 i) residue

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
  let empty : Canvas := { plane := .make (frame.w * n) (frame.h * n) fun _ _ => 0, predictions := #[] }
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

/-- What the file says about macroblock i, with the predictions of all planes -/
def Frame.macroblock (frame : Frame) (y u v : Array (Array Nat)) (i : Nat) : Macroblock :=
  let mb := frame.mbs[i]!
  let residue := frame.residues[i]!
  let levels (first : Nat) (levels : Levels) : Array Int := (Block.of first levels 0 0).levels
  let hasY2 := mb.yMode.isSome
  { steps := frame.header.steps mb.segment
    smoothing := (frame.filtered i).level
    plain := mb.yMode = some .dc && mb.uvMode = .dc
    predictions := y.extract (16 * i) (16 * i + 16) ++ u.extract (4 * i) (4 * i + 4) ++ v.extract (4 * i) (4 * i + 4)
    levels := residue.y.map (levels (if hasY2 then 1 else 0)) ++ (residue.u ++ residue.v).map (levels 0)
    second := if hasY2 then some (levels 0 (residue.y2.getD [])) else none }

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
  let u ← frame.draw 8 fun steps mb residue => drawColor steps mb.uvMode residue.u
  let v ← frame.draw 8 fun steps mb residue => drawColor steps mb.uvMode residue.v
  let colorW := (tag.width + 1) / 2
  let colorH := (tag.height + 1) / 2
  return {
    w := tag.width
    h := tag.height
    y := frame.finish 16 tag.width tag.height y.plane
    u := frame.finish 8 colorW colorH u.plane
    v := frame.finish 8 colorW colorH v.plane
    alpha := none
    macroblocks := .make frame.w frame.h fun column row =>
      frame.macroblock y.predictions u.predictions v.predictions (row * frame.w + column)
    simple := frame.header.simpleFilter
    sharpness := frame.header.sharpness }

end Kotsubu.Spec
