import Spec.WriterStreams
import Spec.WriterFinish

/-! # What the search has to establish for deflate

The source and the record of the writer are separate arguments. A match
compares two ranges of the *original input*. They may overlap. A later
block can refer to earlier bytes even if they went to a stored block.
No output or result of the decoder is used to decide what was copied. -/

namespace Kotsubu.Spec.Writer

/-- The local obligation when the search selects a match. -/
def matchesInput (input : List UInt8) (pos distance length : Nat) : Bool :=
  0 < distance && distance ≤ pos && distance ≤ 32768 && pos + length ≤ input.length &&
    (List.range length).all fun j => input[pos + j]? = input[pos + j - distance]?

def amount (table : Array (Nat × Nat)) (symbol : Nat) (x : Word) : Option Nat := do
  let (n, base) ← table[symbol]?
  if x.size = n ∧ x.value < 2 ^ n then return base + x.value else none

/-- A literal consumes a matching byte. A length and a distance consume
    the bytes of a matching range. Only an end code can finish the block. -/
def copies (input : List UInt8) (pos : Nat) : List Token → Option Nat
  | [] => none
  | t :: ts => match t.code with
    | some (0, s) =>
      if s < 256 then
        if t.extra = ⟨0, 0⟩ ∧ input[pos]? = some s.toUInt8 then copies input (pos + 1) ts else none
      else if s = 256 then
        if t.extra = ⟨0, 0⟩ ∧ ts = [] then some pos else none
      else match ts with
        | [] => none
        | d :: rest => match d.code with
          | some (1, ds) => do
            let n ← amount Deflate.lengthTable (s - 257) t.extra
            let distance ← amount Deflate.distanceTable ds d.extra
            if matchesInput input pos distance n && Block.usedLength s t.extra then
              copies input (pos + n) rest
            else none
          | _ => none
    | _ => none

def align (bit : Nat) := (8 - (bit + 3) % 8) % 8

def plainBlock (bit : Nat) (last : Bool) (bytes : List UInt8) : List Bool :=
  low 3 last.toNat ++ low (align bit) 0 ++ low 16 bytes.length ++ low 16 (65535 - bytes.length) ++
    octets .deflate bytes

/-- Check all the original arguments, including stored bytes, and return
    the next unread position in the input. -/
def consumed (input : List UInt8) (pos bit : Nat) : List Block → Option Nat
  | [] => some pos
  | b :: bs => do
    let bits ← b.bits.toOption
    let next ← match b with
      | .stored _ =>
        let n := (bits.length - (3 + align bit + 32)) / 8
        let data := (input.drop pos).take n
        if n ≤ 65535 ∧ pos + n ≤ input.length ∧ bits = plainBlock bit bs.isEmpty data then
          some (pos + n)
        else none
      | .coded _ _ _ ts => copies input pos ts
    consumed input next (bit + bits.length) bs

def describes (input : File) (blocks : List Block) : Bool :=
  !blocks.isEmpty && consumed input.data.toList 0 0 blocks = some input.size

/-- The input bytes are those of the actual call, after PNG filtering
    and before the zlib header. Account for every byte in both directions. -/
def checkDeflate (input : File) (blocks : List Block) (file : File) : Read Unit := do
  rule "the runs and copies consume the original input" (describes input blocks)
  checkBlocks blocks (file.extract 2 (file.size - 4))
  let (data, endPos) ← inflate file 0 true
  rule "strict zlib decoding gives the entire source" (data.data = input.data && endPos = file.size)

end Kotsubu.Spec.Writer
