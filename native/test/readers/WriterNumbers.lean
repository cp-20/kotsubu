import Spec.WriterNumbering
import Spec.WriterFinish

/-! Tables and the value in each slot for the C test in writers.mjs. -/

open Kotsubu.Spec.Writer

private def showTable (family : Nat) (k : Kind) (size : Nat) (table : Table) : IO Unit := do
  unless valid k size table do throw (IO.userError "invalid test table")
  let words := number k.format table
  let mut fields := #[toString family, toString size, toString table.length]
  for (s, n) in table do
    let some word := words.lookup s | throw (IO.userError "unassigned symbol")
    fields := fields.push s!"{s} {n} {stored k word}"
  IO.println (String.intercalate " " fields.toList)

private def vectors (family : Nat) (k : Kind) (size : Nat) : IO Unit := do
  -- A code of every length, ending with the longest allowed one.
  let widths := List.range' 1 k.limit ++ if k = .jpeg then [] else [k.limit]
  showTable family k size (widths.zipIdx.map Prod.swap)
  for j in [:20] do
    let weights := (List.range size).map fun s =>
      let v := (s * 413 + 73 * j + 19) % 997
      if s > 1 && v % 5 < j % 5 then 0 else 1 + v % (37 * j + 1)
    showTable family k size (make k weights)

private def stream (family : Nat) (f : Format) (words : List Word) (compressed := false) : IO Unit := do
  let bits := words.flatMap (·.bits f)
  let state := ({} : Buffer).run f words
  let file := pack f bits
  unless state.finish f = file do throw (IO.userError "the final bytes disagree")
  let mut fields := #[s!"B{family} {compressed.toNat} {words.length} {state.held.size} {state.held.value} {file.size}"]
  for w in words do fields := fields.push s!"{w.size} {w.value}"
  for b in file.data do fields := fields.push (toString b.toNat)
  IO.println (String.intercalate " " fields.toList)

private def streams (family : Nat) (f : Format) (limit : Nat) (compressed := false) : IO Unit := do
  for held in [:8] do
    for n in [:(min (if compressed then 58 - held else 63 - held) limit) + 1] do
      let value := (0x4aff749b1c802d61 * (held + n + 1)) % 2 ^ n
      stream family f [⟨held, 0x55 % 2 ^ held⟩, ⟨n, value⟩] compressed
      stream family f [⟨held, 2 ^ held - 1⟩, ⟨n, 2 ^ n - 1⟩] compressed

def main : IO Unit := do
  vectors 1 .deflate 286
  vectors 1 .deflateLengths 19
  showTable 1 .deflate 288 (Kotsubu.Spec.Deflate.fixedLiterals.toList.zipIdx.map Prod.swap)
  vectors 2 .mask 280
  vectors 2 .maskLengths 19
  vectors 3 .jpeg 256
  showTable 3 .jpeg 256 []
  showTable 3 .jpeg 256 [(231, 1)]
  vectors 4 .webpLengths 19
  vectors 4 .webp 256
  vectors 4 .webp 280
  vectors 4 .webp 1304
  streams 1 .deflate 32
  streams 1 .deflate 58 true
  streams 2 .webp 32
  streams 3 .jpeg 63
  streams 4 .webp 63
  -- Runs of FFs, the end of a load, a new output piece and a final
  -- partial byte which fills to FF and also needs escaping.
  for period in [1, 2, 15, 16, 17, 63, 127, 128, 129] do
    let data := (List.range 303).map fun i => Word.mk 8 (if i % period = 0 then 255 else i % 255)
    stream 3 .jpeg (data ++ [⟨3, 7⟩])
