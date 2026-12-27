import Spec.Vp8
import Spec.Vp8Sides
import Spec.Vp8LevelRows

/-! # From modes and levels to the samples in memory

The definition draws a whole frame, and then it smooths it. Our reader never has the whole frame: it
draws a macroblock from what it kept of its neighbours, puts it into some rows of the picture, smooths
it there, and gives rows away when nothing changes them any more. `Run` is what happened there, and
`Follows` is what CBMC and z3 say about it. Then the rows are those of the definition. -/

namespace Kotsubu.Spec.Vp8.Drawn

open Sides

/-- One of the three planes: the size of its macroblocks, and how the definition draws one -/
structure Plane where
  n : Nat
  one : Steps → MbHeader → Residue → (x y : Nat) → Canvas → Read Canvas
  shown : Video → Grid UInt8

def light : Plane := ⟨16, drawY, Video.y⟩
def blue : Plane := ⟨8, fun steps mb residue => drawColor steps mb.uvMode residue.u, Video.u⟩
def red : Plane := ⟨8, fun steps mb residue => drawColor steps mb.uvMode residue.v, Video.v⟩

/-- What our reader did with a plane. Macroblocks are numbered row by row, and x and y count from the first sample of the frame. -/
structure Run where
  /-- What it hands to the functions that draw macroblock i -/
  given : Nat → Sides
  /-- What they return, by column and row -/
  drawn : (i column row : Nat) → Nat
  /-- The picture in memory behind the first i macroblocks -/
  memory : (i x y : Nat) → Nat
  /-- The first row that is still there then -/
  first : Nat → Nat

/-- The plane that the definition would have before it draws macroblock i, if each one before is what the reader drew -/
def planeOf (n w h : Nat) (drawn : (i column row : Nat) → Nat) (i : Nat) : Samples :=
  .make (n * w) (n * h) fun x y => if y / n * w + x / n < i then drawn (y / n * w + x / n) (x % n) (y % n) else 0

/-- All that a prediction can look at is the same for macroblock i: n samples above it, n on the left, and the corner. Only small
    predictions of brightness look at the next four above. -/
def SameSides (n w i : Nat) (a b : Sides) : Prop :=
  (∀ k, k < n → a.above (i % w) k = b.above (i % w) k) ∧ (n = 16 → ∀ k, k < 4 → a.above (i % w + 1) k = b.above (i % w + 1) k) ∧
    (∀ k, k < n → a.left k = b.left k) ∧ a.corner = b.corner

/-- These are the samples of this plane next to macroblock i, as `Samples.sample` and `predictInMacroblock` see them. -/
def NextTo (n w i : Nat) (plane : Samples) (s : Sides) : Prop :=
  let x := n * (i % w)
  let y := n * (i / w)
  (∀ k : Nat, k < n → plane.sample (x + k) (y - 1) = s.above (i % w) k) ∧ (∀ k : Nat, k < n → plane.sample (x - 1) (y + k) = s.left k) ∧
    plane.sample (x - 1) (y - 1) = s.corner ∧ (n = 16 → ∀ k : Nat, k < 4 → plane.sample (min (x + n + k) (n * w - 1) : Nat) (y - 1) = s.above (i % w + 1) k)

/-- Put macroblock i there, and smooth it as the definition does. The simple filter leaves colors alone. -/
def putOne (frame : Frame) (n i : Nat) (samples : (column row : Nat) → Nat) (plane : Samples) : Samples :=
  let x := n * (i % frame.w)
  let y := n * (i / frame.w)
  let there := Smoothed.put (fun column row => samples (column - x) (row - y)) n x y plane
  if frame.header.simpleFilter && n = 8 then there else filterMacroblock frame.header.simpleFilter frame.header.sharpness n x y (frame.filtered i) there

structure Follows (p : Plane) (frame : Frame) (r : Run) : Prop where
  /-- CBMC, with the program in C: the reader hands on what it drew before, or 127 and 129. -/
  sides : ∀ i, i < frame.w * frame.h → SameSides p.n frame.w i (r.given i) (Sides.sides p.n frame.w (planeOf p.n frame.w frame.h r.drawn) i)
  /-- z3, for the functions that draw: from these samples, the modes and the levels, they make what the definition makes in any plane
      with the same samples there. CBMC: they get the modes, levels and steps of macroblock i. -/
  drawn : ∀ i, i < frame.w * frame.h → ∀ canvas next : Canvas, canvas.plane.w = p.n * frame.w → canvas.plane.h = p.n * frame.h →
    NextTo p.n frame.w i canvas.plane (r.given i) →
    p.one (frame.header.steps frame.mbs[i]!.segment) frame.mbs[i]! frame.residues[i]! (p.n * (i % frame.w)) (p.n * (i / frame.w)) canvas = .ok next →
    ∀ column row, column < p.n → row < p.n → next.plane.at (p.n * (i % frame.w) + column) (p.n * (i / frame.w) + row) = r.drawn i column row
  /-- z3, for put_smoothed(). CBMC: it gets macroblock i, its place and its settings, and between two calls no sample changes that is still there. -/
  memory : ∀ i, i < frame.w * frame.h → ∀ x y, x < p.n * frame.w → r.first (i + 1) ≤ y → y < p.n * (i / frame.w) + p.n →
    r.memory (i + 1) x y = (putOne frame p.n i (r.drawn i) (.make (p.n * frame.w) (p.n * frame.h) (r.memory i))).at x y
  /-- CBMC: rows only go away, none of them in the first row of macroblocks, and those of the whole macroblock above are there. -/
  room : (∀ i, r.first i ≤ r.first (i + 1)) ∧ ∀ i, i < frame.w * frame.h → if i / frame.w = 0 then r.first (i + 1) = 0 else r.first (i + 1) + p.n ≤ p.n * (i / frame.w)

/-- So many rows of samples are given away when `rows` rows of macroblocks are there (`rows.end` in C) -/
def finished (n h rows : Nat) : Nat := if rows = h then n * h else n * rows - n / 2

/-- For each file that the definition reads: when a row of macroblocks is done, all finished rows that are still in memory have the
    samples of the definition. -/
def SamplesRight : Prop :=
  ∀ (f : File) (t : Tag) (frame : Frame) (video : Video), readTag f = .ok t → readFrame f t = .ok frame → readVp8 f = .ok video →
    ∀ p, p = light ∨ p = blue ∨ p = red → ∀ r, Follows p frame r → ∀ rows, 0 < rows → rows ≤ frame.h →
      ∀ x y, x < (p.shown video).w → y < (p.shown video).h → r.first (rows * frame.w) ≤ y → y < finished p.n frame.h rows →
        (p.shown video).at x y = .ofNat (r.memory (rows * frame.w) x y)

/-- No row is forgotten: each one is finished and still in memory behind one of the rows of macroblocks. -/
def EveryRow : Prop :=
  ∀ p, p = light ∨ p = blue ∨ p = red → ∀ frame r, 0 < frame.w → Follows p frame r → ∀ y, y < p.n * frame.h →
    ∃ rows, 0 < rows ∧ rows ≤ frame.h ∧ r.first (rows * frame.w) ≤ y ∧ y < finished p.n frame.h rows

/-- The conditions don't contradict each other: for each file that the definition reads, there is such a run. -/
def SomeRun : Prop :=
  ∀ (f : File) (t : Tag) (frame : Frame) (video : Video), readTag f = .ok t → readFrame f t = .ok frame → readVp8 f = .ok video →
    ∀ p, p = light ∨ p = blue ∨ p = red → ∃ r, Follows p frame r

/-- Block i of a macroblock with small predictions, from what is next to the macroblock, and its samples drawn so far by column and
    row: 8 samples above it, 4 on the left, and the corner. This is what draw_small() has to look up. -/
def neighbours (above right left : Nat → Int) (corner : Int) (inside : (column row : Nat) → Int) (i : Nat) : Array Int × Array Int × Int :=
  let x := i % 4
  let y := i / 4
  let up (k : Nat) : Int := if 4 * x + k < 16 then (if y = 0 ∨ (x = 3 ∧ 4 ≤ k) then above (4 * x + k) else inside (4 * x + k) (4 * y - 1)) else right (4 * x + k - 16)
  let side (k : Nat) : Int := if x = 0 then left k else inside (4 * x - 1) k
  (Array.ofFn fun k : Fin 8 => up k, Array.ofFn fun k : Fin 4 => side (4 * y + k),
    if y = 0 then (if x = 0 then corner else above (4 * x - 1)) else side (4 * y - 1))

/-- `predictInMacroblock` of the definition looks at exactly these. -/
def Neighbours : Prop :=
  ∀ (plane : Samples) (w h i k : Nat) (s : Sides) (mode : BMode), i < w * h → plane.w = 16 * w → plane.h = 16 * h → NextTo 16 w i plane s → k < 16 →
    let x := 16 * (i % w)
    let y := 16 * (i / w)
    let (a, l, c) := neighbours (fun j => s.above (i % w) j) (fun j => s.above (i % w + 1) j) (fun j => s.left j) s.corner (fun column row => plane.at (x + column) (y + row)) k
    predictInMacroblock plane x y k mode = predictSubblock a l c mode

/-- An edge of a macroblock: is it one to its neighbours, is it vertical, and how far is it from the first sample? -/
structure Edge where
  outer : Bool
  vertical : Bool
  at_ : Nat
  deriving Repr, DecidableEq

/-- The edges of a macroblock with n × n samples in their order (15.1) -/
def edges (n : Nat) (left above inside : Bool) : List Edge :=
  let inner (vertical : Bool) := if inside then (List.range (n / 4 - 1)).map fun k => Edge.mk false vertical (4 * (k + 1)) else []
  (if left then [⟨true, true, 0⟩] else []) ++ inner true ++ (if above then [⟨true, false, 0⟩] else []) ++ inner false

end Kotsubu.Spec.Vp8.Drawn
