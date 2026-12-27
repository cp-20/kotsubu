import Spec.WriterInputs

/-! # Malformed input arrays and incomplete witnesses -/

namespace Kotsubu.Spec.Writer.InputExamples

def web : LengthInput := ⟨.webpLengths, 19, 3, [0, 1, 2], [1, 2, 2], #[0, 1, 2, 0, 0, 0, 0, 0]⟩

#guard web.ready
#guard !{ web with counts := Array.replicate 8 0 }.ready
#guard !{ web with counts := #[0, 1, 2] }.ready
#guard !{ web with symbols := [0, 1, 1] }.ready
#guard !{ web with symbols := [0, 2, 1] }.ready
#guard !{ web with symbols := [0, 1, 19] }.ready
#guard !{ web with lengths := [0, 2, 2] }.ready
#guard !{ web with lengths := [1, 2, 8] }.ready
#guard !{ web with lengths := [2, 2, 2], counts := #[0, 0, 3, 0, 0, 0, 0, 0] }.ready
#guard !{ web with n := 2 }.ready

def good (k : Kind) (t : Table) (s : Nat) := observe k s (visits k t)
def correct (k : Kind) (t : Table) (s : Nat) := (good k t s).getD 0
def jpeg : Table := [(4, 2), (2, 2), (7, 2)]

#guard web.numbered (good .webpLengths web.table) (correct .webpLengths web.table)
#guard !{ web with counts := Array.replicate 8 0 }.numbered
  (good .webpLengths web.table) (correct .webpLengths web.table)
#guard !recorded .webpLengths 19 web.table (fun _ => none) (correct .webpLengths web.table)
#guard recorded .jpeg 256 jpeg (good .jpeg jpeg) (correct .jpeg jpeg)
#guard !recorded .jpeg 256 jpeg (fun _ => none) (correct .jpeg jpeg)
#guard recorded .deflate 3 web.table (good .deflate web.table) (correct .deflate web.table)
#guard !recorded .deflate 3 web.table (fun _ => some 0) (fun _ => 0)

def run : RunInput := ⟨[65], 1, [], 0, 1⟩
def copies : RunInput := ⟨[65, 66, 67, 68], 4, [⟨2, 0, 29, 0xfff80000⟩, ⟨1, 255, 0, 0⟩], 2, 1⟩

#guard run.ready && copies.ready
#guard !{ run with run := 0 }.ready
#guard !{ copies with count := 1 }.ready
#guard !{ copies with run := 0 }.ready
#guard !{ copies with run := 2 }.ready
#guard !{ copies with list := [⟨2, 0, 30, 0⟩, ⟨1, 255, 0, 0⟩] }.ready
#guard { copies with list := [⟨2, 0, 29, 1⟩, ⟨1, 255, 0, 0⟩] }.tokens.isNone
#guard copies.tokens == some [
  {code := some (0, 65)}, {code := some (0, 66)}, {code := some (0, 257)}, ⟨some (1, 29), ⟨13, 8191⟩⟩,
  {code := some (0, 67)}, {code := some (0, 285)}, {code := some (1, 0)}, {code := some (0, 68)},
  {code := some (0, 256)}]

-- Every possible value of the length byte, including 258.
#guard (List.range 256).all fun x =>
  let s : Sequence := ⟨0, x.toUInt8, 0, 0⟩
  match s.codes with
  | ⟨some (0, l), w⟩ :: _ =>
    Block.usedLength l w && amount Deflate.lengthTable (l - 257) w = some (x + 3)
  | _ => false

-- LENGTH_EXTRA and LENGTH_FROM in ../memory/clean.h, which the proof of length_symbol uses
#guard (List.range 29).all fun i =>
  let s := 257 + i
  let extra := if s < 265 ∨ s ≥ 285 then 0 else (s - 261) / 4
  let start := if s < 265 then s - 257 else if s ≥ 285 then 255 else (4 + (s - 265) % 4) * 2 ^ extra
  Deflate.lengthTable[i]? = some (extra, start + 3)

end Kotsubu.Spec.Writer.InputExamples
