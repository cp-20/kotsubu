import Spec.WriterTokens

/-! # What a successful writer must leave in the file

A record describes the arguments to the writer, including the symbols in
order. The bytes to check are a separate argument. In particular we cannot
choose the symbols by reading those bytes. A table has an entry for every
symbol actually written, even if the writer estimated its weight by sampling.

The number of extra bits and the choices of tables belong to the formats.
A record supplies neither rule. The checks for each format compare the
tables to the ones in the header and follow the state of a decoder. -/

namespace Kotsubu.Spec.Writer

/-- The input to a bit writer, up to its last significant bit. -/
def payload (f : Format) (tables : Array Alphabet) (ts : List Token) : Read (List Bool) := do
  rule "all tables are valid" (tables.all fun a => a.kind.format = f && valid a.kind a.size a.table)
  rule "each symbol has a code and the right extra bits" (ts.all (·.fits tables))
  let some bits := write f tables ts | throw (.damaged "all symbols have codes")
  return bits

/-- One step for a code with its mandatory extra bits, one step per bit for
    corrections without a code. This forgets how corrections were batched. -/
def choices (ts : List Token) : List (Option Nat) :=
  ts.flatMap fun t => match t.code with
    | some (k, _) => [some k]
    | none => List.replicate t.extra.size none

/- ---- A deflate stream, between the zlib header and Adler-32 ---- -/

inductive Block where
  /-- All bits, including the header and the stored bytes -/
  | stored (bits : List Bool)
  /-- The header ends just before the first literal, length or end code. -/
  | coded (header : List Bool) (literals distances : Table) (ts : List Token)

def Block.literalBits (s : Nat) : Nat :=
  if s < 257 then 0 else (Deflate.lengthTable[s - 257]?.map Prod.fst).getD 0

def Block.distanceBits (s : Nat) : Nat :=
  (Deflate.distanceTable[s]?.map Prod.fst).getD 0

def deflateTables (l d : Table) : Array Alphabet :=
  #[⟨.deflate, 288, l, Block.literalBits⟩, ⟨.deflate, 32, d, Block.distanceBits⟩]

def Block.bits : Block → Read (List Bool)
  | .stored bits => return bits
  | .coded header literals distances ts => do
    return header ++ (← payload .deflate (deflateTables literals distances) ts)

/-- Readers accept the extra value 31 for code 284. A writer must use
    the dedicated code 285 for 258 bytes (RFC 1951, section 3.2.5). -/
def Block.usedLength (s : Nat) (extra : Word) : Bool := s ≠ 284 || extra.value ≠ 31

/-- The fixed trees have unused codes too. A length always takes one
    distance after it. Only an end code can finish a compressed block. -/
def Block.legal : List Token → Bool
  | [] => false
  | t :: ts => match t.code with
    | some (0, s) =>
      if s < 256 then legal ts
      else if s = 256 then ts.isEmpty
      else s < 286 && usedLength s t.extra && match ts with
        | d :: more => (d.code.any fun (k, n) => k = 1 && n < 30) && legal more
        | [] => false
    | _ => false

def deflateLimits : Deflate.Allowed := { distances := 30 }

def Block.header (b : Block) (file : File) (i : Nat) : Read Unit := do
  let kind ← lowBits file (i + 1) 2
  match b with
  | .stored _ =>
    rule "a stored block" (kind = 0)
    rule "the writer aligns with zeros" ((← lowBits file (i + 3) ((8 - (i + 3) % 8) % 8)) = 0)
  | .coded head l d ts =>
    let ((lc, dc), start) ← match kind with
      | 1 => pure ((Deflate.codes Deflate.fixedLiterals, Deflate.codes Deflate.fixedDistances), i + 3)
      | 2 => Deflate.codesInBlock file deflateLimits (i + 3)
      | _ => throw (.damaged "a compressed block")
    rule "the header ends at the first token" (i + head.length = start)
    rule "the literal and length codes are those transmitted" (lc = Deflate.codes (listed 288 l))
    rule "the distance codes are those transmitted" (dc = Deflate.codes (listed 32 d))
    rule "the block has an end, only defined symbols, and one distance per length" (legal ts)

/-- Keep the dictionary through block boundaries, including stored blocks.
    Compare the bytes of the entire stream, since only its end is padded. -/
def checkBlocks (blocks : List Block) (file : File) : Read Unit := do
  rule "at least one block" (!blocks.isEmpty)
  let pieces ← blocks.mapM Block.bits
  rule "the stream has exactly the written bytes" (file.data = (pack .deflate pieces.flatten).data)
  let mut out := ByteArray.empty
  let mut i := 0
  for ((block, bits), j) in (blocks.zip pieces).zipIdx do
    rule "only the last block sets BFINAL" ((← lowBit file i) = if j + 1 = blocks.length then 1 else 0)
    block.header file i
    let (next, stop) ← Deflate.block file deflateLimits i out
    rule "the decoder stops at the last bit of the block" (stop = i + bits.length)
    i := stop
    out := next

end Kotsubu.Spec.Writer
