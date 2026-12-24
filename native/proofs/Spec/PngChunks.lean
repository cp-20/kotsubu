import Spec.Basic

/-! # The chunks of PNG files

A PNG file has a signature, and then chunks: each one has a type, data, and a
checksum. These definitions follow the W3C recommendation "Portable Network
Graphics (PNG) Specification (Third Edition)" with the numbers of its sections:

- PngChunks.lean: chunks, their order, and the first one (5 and 11.2.1)
- PngColors.lean: what samples look like (11.2.2, 11.3.1, 11.3.2 and 13)
- PngPixels.lean: from compressed data to pixels (7 to 10)
- Apng.lean: animations (4.9 and 11.3.6)
- Png.lean: whole files

Some chunks don't change the result: cICP, mDCV, cLLI, cHRM, sBIT, bKGD, hIST,
pHYs, sPLT, tIME, and those with text. Decoders may treat any chunk which isn't
critical as an unknown one (13.1). So there are no rules about them here. -/

namespace Kotsubu.Spec.Png

/-- A number with four bytes (7.1) -/
def number (f : File) (i : Nat) : Read Nat := do
  let n ← big f i 4
  rule "numbers with four bytes are less than 2^31" (n < 2 ^ 31)
  return n

/- ---- Checksums (5.5) ---- -/

/-- x³² + x²⁶ + x²³ + ... + 1. The highest bit stands for x⁰, and x³² isn't there. -/
def polynomial : UInt32 := 0xedb88320

#guard polynomial.toNat == ([26, 23, 22, 16, 12, 11, 10, 8, 7, 5, 4, 2, 1, 0].map fun k => 2 ^ (31 - k)).sum

/-- The sample code in annex D has the same table. -/
def crcTable : Array UInt32 := .ofFn fun n : Fin 256 =>
  (List.range 8).foldl (init := n.val.toUInt32) fun c _ => if c % 2 = 1 then polynomial ^^^ (c >>> 1) else c >>> 1

def crc (data : ByteArray) : Nat :=
  let c := data.foldl (init := 0xffffffff) fun c b => crcTable[((c ^^^ b.toUInt32) % 256).toNat]! ^^^ (c >>> 8)
  (c ^^^ 0xffffffff).toNat

#guard crc "IEND".toUTF8 == 0xae426082

/- ---- Chunks (5.3) ---- -/

structure Chunk where
  type : String
  data : File

/-- An unknown chunk of this kind doesn't matter (5.4). The other three letters of a
    type say nothing that a decoder has to know. -/
def Chunk.ancillary (c : Chunk) : Bool := c.type.toList.head?.any Char.isLower

/-- The chunk at this place -/
def chunk (f : File) (i : Nat) : Read Chunk := do
  let length ← number f i
  let type := (← part f (i + 4) 4).toList.map fun b => Char.ofNat b.toNat
  let data ← part f (i + 8) length
  rule "the type of a chunk has four letters" (type.all Char.isAlpha)
  rule "each chunk has the right CRC" ((← big f (i + 8 + length) 4) = crc (← part f (i + 4) (4 + length)))
  return { type := String.ofList type, data }

/-- All chunks up to IEND. Many files go on with something else, and decoders ignore
    that. `steps` only has to be as large as the size of the file. -/
def chunks (f : File) : (steps i : Nat) → Read (List Chunk)
  | 0, _ => .error (.damaged "nothing is missing at the end")
  | steps + 1, i => do
    let c ← chunk f i
    if c.type = "IEND" then return [c] else return c :: (← chunks f steps (i + 12 + c.data.size))

/-- The data of the first chunk with this type -/
def find (chunks : List Chunk) (type : String) : Option File := (chunks.find? (·.type == type)).map (·.data)

/-- The data of all chunks with this type (10.2) -/
def join (chunks : List Chunk) (type : String) : File :=
  (chunks.filter (·.type == type)).foldl (fun all c => all ++ c.data) .empty

/- ---- Their order (5.6, table 7) ---- -/

/-- A chunk never comes before one with a smaller number. Transparency comes behind
    the palette. In a file without one, it only has to be in front of IDAT.

    The table also says that eXIf comes before IDAT. But the extensions of PNG 1.2,
    which defined this chunk before, also allow it at the end, and programs write it
    there. -/
def rank (palette : Bool) (type : String) : Option Nat :=
  match type with
  | "IHDR" => some 0
  | "gAMA" | "iCCP" | "sRGB" => some 1
  | "PLTE" => some 2
  | "tRNS" => some (if palette then 3 else 1)
  | "IDAT" => some 4
  | "IEND" => some 5
  | _ => none

/-- The rules about the order and number of chunks. Those of animations are in
    Apng.lean. -/
def ordered (chunks : List Chunk) : Read Unit := do
  rule "IHDR is the first chunk" (chunks.head?.any (·.type == "IHDR"))
  let ranks := chunks.filterMap fun c => rank (find chunks "PLTE").isSome c.type
  rule "the chunks are in the right order" ((ranks.zip ranks.tail).all fun (a, b) => a ≤ b)
  rule "no other chunk is there twice"
    (["IHDR", "gAMA", "iCCP", "sRGB", "PLTE", "tRNS", "eXIf", "acTL"].all fun type => chunks.countP (·.type == type) ≤ 1)
  let rest := (chunks.dropWhile (·.type != "IDAT")).dropWhile (·.type == "IDAT")
  rule "nothing is between the IDAT chunks" (rest.all (·.type != "IDAT"))
  rule "all critical chunks are known" (chunks.all fun c => c.ancillary || ["IHDR", "PLTE", "IDAT", "IEND"].contains c.type)
  rule "IEND is empty" (join chunks "IEND" |>.isEmpty)

/- ---- The header (11.2.1) ---- -/

/-- The types of color (6.1) -/
inductive ColorType where
  /-- 0: one sample for the brightness -/
  | gray
  /-- 2: red, green and blue -/
  | color
  /-- 3: the number of a color in the palette -/
  | indexed
  /-- 4: brightness and alpha -/
  | grayAlpha
  /-- 6: red, green, blue and alpha -/
  | colorAlpha
  deriving DecidableEq

def ColorType.samples : ColorType → Nat
  | gray | indexed => 1
  | grayAlpha => 2
  | color => 3
  | colorAlpha => 4

/-- Table 12: the types with their numbers and depths -/
def colorTypes : List (Nat × ColorType × List Nat) := [
  (0, .gray, [1, 2, 4, 8, 16]),
  (2, .color, [8, 16]),
  (3, .indexed, [1, 2, 4, 8]),
  (4, .grayAlpha, [8, 16]),
  (6, .colorAlpha, [8, 16])]

structure Header where
  w : Nat
  h : Nat
  /-- The number of bits for each sample -/
  depth : Nat
  type : ColorType
  interlaced : Bool

def header (data : File) : Read Header := do
  rule "IHDR has 13 bytes" (data.size = 13)
  let w ← number data 0
  let h ← number data 4
  rule "a picture has a width and a height" (w > 0 && h > 0)
  let depth ← byte data 8
  match colorTypes.lookup (← byte data 9) with
  | none => .error (.damaged "the type of color is 0, 2, 3, 4 or 6")
  | some (type, depths) =>
    rule "the depth fits to the type of color" (depths.contains depth)
    rule "the compression method is 0" ((← byte data 10) = 0)
    rule "the filter method is 0" ((← byte data 11) = 0)
    let interlace ← byte data 12
    rule "the interlace method is 0 or 1" (interlace ≤ 1)
    return { w, h, depth, type, interlaced := interlace = 1 }

end Kotsubu.Spec.Png
