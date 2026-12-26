import Spec.WriterNumbering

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
