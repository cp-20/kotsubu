import Spec.Files
import Spec.Vp8Transform

/-! # The squares of lossy pictures

Both lossy formats say for every square what is expected there, and how strong each
pattern is. These functions list the squares of a file in the same form for both, with
every pattern, also those whose level is 0. -/

namespace Kotsubu.Spec

/-- The squares of a JPEG picture. Each one is a middle gray and its patterns. All but the mean have
    waves, also those of colors. -/
def Photo.pieces (p : Photo) : List Piece :=
  p.components.zipIdx.flatMap fun (c, plane) =>
    (List.range c.squares.h).flatMap fun row => (List.range c.squares.w).map fun column =>
      { plane, x := 8 * column, y := 8 * row, side := 8, prediction := .replicate 64 128
        terms := (List.range 64).map fun k =>
          { pattern := cosines[k]!, step := c.steps[k]!, level := (c.squares.at column row)[k]!
            waves := k % 8 + k / 8 } }

open Vp8 in
/-- Square i of a macroblock, which is at (x, y) in its plane -/
def Macroblock.square (m : Macroblock) (i plane x y mean waves : Nat) : Piece :=
  { plane, x, y, side := 4, prediction := m.predictions[i]!.map fun (v : Nat) => (v : Rat)
    terms := (List.range 16).map fun k =>
      { pattern := dctPatterns[k]!, step := if k = 0 then mean else waves, level := m.levels[i]![k]!
        waves := if plane = 0 then k % 4 + k / 4 else 0 } }

open Vp8 in
/-- The brightness of a macroblock with the second transform is a single square. It has
    the 16 patterns of this transform, and 15 for each of the small squares. -/
def Macroblock.whole (m : Macroblock) (second : Array Int) (x y : Nat) : Piece :=
  { plane := 0, x, y, side := 16
    prediction := Array.ofFn fun i : Fin 256 =>
      let column := i.val % 16
      let row := i.val / 16
      m.predictions[4 * (row / 4) + column / 4]![4 * (row % 4) + column % 4]!
    terms := (List.range 256).map fun n =>
      let (step, level) := if n < 16 then (if n = 0 then m.steps.secondMean else m.steps.secondWaves, second[n]!)
        else (m.steps.waves, m.levels[(n - 16) / 15]![(n - 16) % 15 + 1]!)
      let k := (n - 16) % 15 + 1
      { pattern := macroblockPatterns[n]!, step, level, waves := if n < 16 then 0 else k % 4 + k / 4 } }

/-- The squares of the macroblock in this column and row -/
def Macroblock.pieces (m : Macroblock) (column row : Nat) : List Piece :=
  let x := 16 * column
  let y := 16 * row
  let brightness := match m.second with
    | some second => [m.whole second x y]
    | none => (List.range 16).map fun i => m.square i 0 (x + 4 * (i % 4)) (y + 4 * (i / 4)) m.steps.mean m.steps.waves
  let colors := (List.range 8).map fun i =>
    m.square (16 + i) (1 + i / 4) (x / 2 + 4 * (i % 2)) (y / 2 + 4 * (i % 4 / 2)) m.steps.colorMean m.steps.colorWaves
  brightness ++ colors

end Kotsubu.Spec
