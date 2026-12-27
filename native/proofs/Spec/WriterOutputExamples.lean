import Spec.WriterOutput
import Spec.WriterBits

/-! # Small complete streams and changes the checks must detect -/

namespace Kotsubu.Spec.Writer.OutputExamples

def code (k s : Nat) (size value : Nat := 0) : Token := ⟨some (k, s), ⟨size, value⟩⟩

/- ---- Deflate ---- -/

def fixed (ts : List Token) : Block :=
  .coded [true, true, false] (Deflate.fixedLiterals.toList.zipIdx.map Prod.swap)
    (Deflate.fixedDistances.toList.zipIdx.map Prod.swap) ts

def checkFixed (ts : List Token) : Bool :=
  let b := fixed ts
  b.bits.toOption.any fun bits => (checkBlocks [b] (pack .deflate bits)).toOption.isSome

def letter := [code 0 65, code 0 256]

#guard (checkBlocks [fixed letter] ⟨#[0x73, 4, 0]⟩).toOption.isSome
#guard (checkBlocks [fixed letter] ⟨#[0x73, 4, 0, 0]⟩).toOption.isNone
#guard (checkBlocks [fixed letter] ⟨#[0x73, 4, 128]⟩).toOption.isNone
#guard !checkFixed [code 0 65]
#guard checkFixed [code 0 65, code 0 257, code 1 0, code 0 256]
#guard checkFixed [code 0 65, code 0 284 5 30, code 1 0, code 0 256]
#guard checkFixed [code 0 65, code 0 285, code 1 0, code 0 256]
#guard !checkFixed [code 0 65, code 0 284 5 31, code 1 0, code 0 256]
#guard !checkFixed [code 0 65, code 0 257, code 1 30, code 0 256]
#guard !checkFixed [code 0 257, code 1 0, code 0 256]
-- Change only unused entries. The codes for the literal and EOB remain
-- the same, but the fixed block header no longer describes this table.
#guard
  let lengths := Deflate.fixedLiterals.swapIfInBounds 100 144
  let b := Block.coded [true, true, false] (lengths.toList.zipIdx.map Prod.swap)
    (Deflate.fixedDistances.toList.zipIdx.map Prod.swap) letter
  match checkBlocks [b] ⟨#[0x73, 4, 0]⟩ with
  | .error (.damaged "the literal and length codes are those transmitted") => true
  | _ => false

-- A copy can start at the beginning of a block after a stored block.
#guard
  let bytes : List UInt8 := [0, 1, 0, 254, 255, 65]
  let b := fixed [code 0 257, code 1 0, code 0 256]
  b.bits.toOption.any fun bits =>
    (checkBlocks [.stored (bytes.flatMap fun x => low 8 x.toNat), b]
      (⟨bytes.toArray⟩ ++ pack .deflate bits)).toOption.isSome

/- ---- WebP ---- -/

def zero : Table := [(0, 1)]
def pixel := [code 0 0, code 1 0, code 2 0, code 3 0]
def copy := [code 0 256, code 4 1]
def four := low 16 0x1111

def vpHeader (w : Nat) : List Bool :=
  low 8 47 ++ low 14 (w - 1) ++ low 14 0 ++ [true] ++ low 6 0

def black : Image := ⟨vpHeader 1 ++ low 4 1 ++ four, [⟨zero, zero, zero, zero, zero⟩], pixel⟩
def blackFile : File := ⟨#[47, 0, 0, 0, 16, 136, 136, 8]⟩

#guard (checkImages .vp8l [black] blackFile).toOption.isSome
#guard
  let missing := { black with header := black.header.set 36 false }
  (checkImages .vp8l [missing] (pack .webp missing.header)).toOption.isNone
-- Swapping two zero-bit codes doesn't change the bits.
#guard (checkImages .vp8l [{ black with tokens := [code 0 0, code 2 0, code 1 0, code 3 0] }]
  blackFile).toOption.isNone
#guard (checkImages .vp8l [black] (blackFile.push 0)).toOption.isNone
-- A different singleton agrees on every bit and still names the wrong color.
#guard
  let wrong : Image := ⟨black.header, [⟨[(1, 1)], zero, zero, zero, zero⟩], code 0 1 :: pixel.tail⟩
  match checkImages .vp8l [wrong] blackFile with
  | .error (.damaged "the header gives this tree") => true
  | _ => false

-- Green has a literal and a copy of length 1. The length code has only
-- 1 and 18. Three runs of zeros cover the other 278 symbols.
def green : List Bool :=
  low 5 0 ++ low 3 0 ++ low 3 1 ++ low 3 0 ++ low 3 1 ++ [false, false, true] ++
    low 7 127 ++ [true] ++ low 7 106 ++ [false, true] ++ low 7 12

def repeatImage : Image :=
  ⟨vpHeader 2 ++ green ++ low 16 0x9111,
    [⟨[(0, 1), (256, 1)], zero, zero, zero, [(1, 1)]⟩], pixel ++ copy⟩

#guard (checkImages .vp8l [repeatImage]
  (pack .webp (repeatImage.header ++ [false, true]))).toOption.isSome
#guard match checkImages .vp8l [{ repeatImage with tokens := copy ++ pixel }]
    (pack .webp (repeatImage.header ++ [true, false])) with
  | .error (.damaged "a copy begins inside of the image") => true
  | _ => false

-- The one-row mask with 65 identical green bytes and four other
-- singleton trees. No bit of the pixels belongs behind the header.
def palette : Image :=
  let head := low 8 1 ++ low 3 7 ++ low 8 1 ++ low 1 0 ++ low 3 7 ++ low 8 0 ++ low 8 255 ++ four
  ⟨head, [⟨[(0, 1), (255, 1)], zero, zero, zero, zero⟩], pixel ++ (code 0 255 :: pixel.tail)⟩

def mask : Image := ⟨low 3 0 ++ low 11 5 ++ four, black.groups, (List.replicate 65 pixel).flatten⟩
def maskBits := palette.header ++ low 2 2 ++ mask.header

#guard maskBits.length = 87
#guard (checkImages (.mask 516 1) [palette, mask] (pack .webp maskBits)).toOption.isSome
#guard
  let reserved := { palette with header := palette.header.set 6 true }
  (checkImages (.mask 516 1) [reserved, mask] (pack .webp (maskBits.set 6 true))).toOption.isNone
#guard (checkImages (.mask 516 1) [palette, mask] ((pack .webp maskBits).push 0)).toOption.isNone

/- ---- JPEG ---- -/

def segment (marker : UInt8) (data : List UInt8) : List UInt8 :=
  [255, marker, 0, (data.length + 2).toUInt8] ++ data

def frame (process : UInt8) :=
  [255, 216] ++ segment 219 (0 :: List.replicate 64 1) ++
    segment process [8, 0, 1, 0, 1, 1, 1, 0x11, 0]

def dcHeader (n : UInt8) : List UInt8 := [0, 1] ++ List.replicate 15 0 ++ [n]
def acHeader : List UInt8 := [16, 1] ++ List.replicate 15 0 ++ [0]

def sequential (n : UInt8) (data : List UInt8) : File :=
  ⟨(frame 192 ++ segment 196 (dcHeader n ++ acHeader) ++
    segment 218 [1, 1, 0, 0, 63, 0] ++ data ++ [255, 217]).toArray⟩

def oneSquare (dc : Int) : JpegPlan := {
  settings := { w := 1, h := 1, quality := 100, progressive := false }
  scans := [⟨.everything, 0, 0, 63, 0⟩]
  levels := [#[(Array.replicate 64 0).set! 0 dc]]
  gray := true, bare := true }

def flat : Scan := { dc0 := zero, ac0 := zero, raw := [11 * 128, 0], tokens := [code 0 0, code 2 0] }

#guard (checkScans (oneSquare 0) [flat] (sequential 0 [63])).toOption.isSome
#guard
  let file := sequential 0 [63]
  (checkScans (oneSquare 0) [flat] ⟨file.data.set! (file.size - 5) 0⟩).toOption.isNone
#guard (checkScans (oneSquare 0) [flat] (sequential 0 [0])).toOption.isNone
#guard (checkScans (oneSquare 0) [flat] (sequential 0 [63, 0])).toOption.isNone
#guard (checkScans (oneSquare 0) [{ flat with raw := [0, 11 * 128] }] (sequential 0 [63])).toOption.isNone
-- For an 8-bit picture a DC category of 12 is forbidden. The first
-- seven bits of this difference fit in the first token, the rest in RAW.
#guard
  let scan := { flat with
    dc0 := [(12, 1)]
    raw := [(16 * 12 + 11) * 128 + 64, (4 * 16 + 15) * 128, 0]
    tokens := [code 0 12 12 2048, code 2 0] }
  (checkScans (oneSquare 0) [scan] (sequential 12 [64, 3])).toOption.isNone

-- The last significant bit begins a byte. Seven one bits complete an FF.
def stuffed (data : List UInt8) : File :=
  let ac := [16, 0, 3] ++ List.replicate 14 0 ++ [2, 0, 1]
  ⟨(frame 192 ++ segment 196 (dcHeader 6 ++ ac) ++
    segment 218 [1, 1, 0, 0, 63, 0] ++ data ++ [255, 217]).toArray⟩

def nine : Scan := {
  dc0 := [(6, 1)], ac0 := [(2, 2), (0, 2), (1, 2)]
  raw := [(6 * 16 + 11) * 128 + 32, 0]
  tokens := [code 0 6 6 32, code 2 0] }

#guard (checkScans (oneSquare 32) [nine] (stuffed [64, 255, 0])).toOption.isSome
-- The first step doubles the dequantized DC without changing one scan bit.
#guard
  let file := stuffed [64, 255, 0]
  (checkScans (oneSquare 32) [nine] ⟨file.data.set! 7 2⟩).toOption.isNone
-- Even an unused frequency has the step chosen by the quantizer.
#guard
  let file := stuffed [64, 255, 0]
  (checkScans (oneSquare 32) [nine] ⟨file.data.set! 70 2⟩).toOption.isNone
-- A different width still fits in one square.
#guard
  let file := stuffed [64, 255, 0]
  (checkScans (oneSquare 32) [nine] ⟨file.data.set! 79 2⟩).toOption.isNone
#guard (checkScans (oneSquare 32) [nine] (stuffed [64, 255])).toOption.isNone
#guard (checkScans (oneSquare 32) [nine] (stuffed [64, 128])).toOption.isNone

-- Give a level its first bit, then refine it while writing a new level,
-- then add another new level without any intervening correction.
def progressive : File :=
  let ac := segment 196 ([16, 1, 1] ++ List.replicate 14 0 ++ [1, 0])
  ⟨(frame 194 ++ segment 196 (dcHeader 0) ++ segment 218 [1, 1, 0, 0, 0, 0] ++ [127] ++
    ac ++ segment 218 [1, 1, 0, 1, 63, 1] ++ [0x6f] ++
    ac ++ segment 218 [1, 1, 0, 1, 63, 16] ++ [0x6d, 255, 217]).toArray⟩

def means : Scan := { dc0 := zero, raw := [0], tokens := [code 0 0] }
def first : Scan := { ac0 := [(1, 1), (0, 2)], raw := [257, 0], tokens := [code 2 1 1 1, code 2 0] }
def last : Scan := { first with
  raw := [2 * 2^23 + 3, 2^23 + 1, 0]
  tokens := [code 2 1 1 1, ⟨none, ⟨1, 1⟩⟩, code 2 1 1 1, code 2 0] }

def threeBands : JpegPlan := { oneSquare 0 with
  settings := { w := 1, h := 1, quality := 100, progressive := true }
  scans := [⟨.means, 0, 0, 0, 0⟩, ⟨.first, 0, 1, 63, 1⟩, ⟨.last, 0, 1, 63, 0⟩]
  levels := [#[(((Array.replicate 64 0).set! 1 3).set! 8 1).set! 16 1]] }

#guard (checkScans threeBands [means, first, last] progressive).toOption.isSome
#guard (checkScans threeBands [means, first, { last with raw := [2^23 + 1, 2 * 2^23 + 3, 0] }]
  progressive).toOption.isNone

end Kotsubu.Spec.Writer.OutputExamples
