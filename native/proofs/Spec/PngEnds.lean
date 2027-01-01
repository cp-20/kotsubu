import Spec.Png
import Spec.PngOffered

/-! # The orientation, and the end of the file

`reads` is what png-reader.c does from the first image data on, without the pixels: it goes from chunk to
chunk, and its answer comes from the last one that it looks at. `EndsStatement` says that the reader
has no reason to refuse a valid file there, and that the orientation is that of the definition. -/

namespace Kotsubu.Spec.Png.Places

/- ---- The orientation ---- -/

/-- exif_orientation(): from entry to entry of the first directory, `left` of them -/
def exifEntries (number : Nat → Nat → Nat) (size : Nat) : (left at' : Nat) → Nat
  | 0, _ => 1
  | left + 1, at' =>
    if size < at' + 12 then 1
    else if number at' 2 = 0x112 ∧ number (at' + 2) 2 = 3 ∧ number (at' + 4) 4 = 1 then
      let value := number (at' + 8) 2
      if 1 ≤ value ∧ value ≤ 8 then value else 1
    else exifEntries number size left (at' + 12)

/-- A number with so many bytes, whose first one counts the most, or the least -/
def numberAt (f : File) (large : Bool) (i n : Nat) : Nat :=
  let bytes := (List.range n).map fun k => (f.get! (i + k)).toNat
  (if large then bytes else bytes.reverse).foldl (256 * · + ·) 0

def exifNumber (data : File) : Nat :=
  let f := if 6 ≤ data.size ∧ numberAt data true 0 4 = 0x45786966 ∧ numberAt data true 4 2 = 0 then data.extract 6 data.size else data
  if f.size < 8 then 1
  else
    let large := numberAt f true 0 4 = 0x4d4d002a
    if ¬large ∧ numberAt f true 0 4 ≠ 0x49492a00 then 1
    else
      let start := numberAt f large 4 4
      if f.size - 2 < start then 1 else exifEntries (numberAt f large) f.size (numberAt f large start 2) (start + 2)

/-- png_orientation(): the first eXIf chunk that is complete, or 0. Nothing behind IEND counts. -/
def orientationOf (f : File) : (steps at' : Nat) → Nat
  | 0, _ => 0
  | steps + 1, at' =>
    let next := at' + 12 + lengthAt f at'
    if f.size < next ∨ typeAt f at' "IEND" then 0
    else if typeAt f at' "eXIf" then exifNumber (f.extract (at' + 8) (next - 4))
    else orientationOf f steps next

/- ---- The answers ---- -/

/-- PNG_DATA_STATUS() in png-reader.c, for a stream without mistakes: the answer at the chunk at this place, or `none` if the
    reader goes on to the next one. `rows` says that no row is missing. -/
def answer (f : File) (rows : Bool) (at' : Nat) : Option Nat :=
  let n := lengthAt f at'
  if f.size < at' + 12 then some 422
  else if 32 * 2 ^ 20 < n then some 422
  else if f.size < at' + 12 + n then some 422
  else if typeAt f at' "IDAT" then none
  else if ¬rows then some 422
  else if typeAt f at' "IEND" then some 0
  else none

/-- read_image_data() from the first image data on, without the pixels. The decompressor has `got` bytes, and all rows are there
    once it has `needed` bytes. -/
def ends (f : File) (needed : Nat) : (steps at' got : Nat) → Nat
  | 0, _, _ => 422
  | steps + 1, at', got =>
    let got := if typeAt f at' "IDAT" then got + min (lengthAt f at') (f.size - (at' + 8)) else got
    (answer f (needed ≤ got) at').getD (ends f needed steps (at' + 12 + lengthAt f at') got)

/-- The place of the first chunk with image data -/
def firstData (f : File) : (steps at' : Nat) → Option Nat
  | 0, _ => none
  | steps + 1, at' =>
    if f.size < at' + 12 then none
    else if typeAt f at' "IDAT" then some at'
    else firstData f steps (at' + 12 + lengthAt f at')

/-- What the reader answers, and the orientation, where 0 in png_orientation() stands for 1 -/
def reads (f : File) (needed : Nat) : Nat × Nat :=
  (((firstData f f.size 8).map fun at' => ends f needed f.size at' 0).getD 422, max 1 (orientationOf f f.size 8))

/-- If the image data of a valid file has all rows, the reader gets to the end, and the orientation is that of the definition,
    wherever its chunk is. No file can be larger than the limit here. So each chunk can have any size, such as all of the
    image data. -/
def EndsStatement : Prop :=
  ∀ (f : File) (movie : Movie) (cs : List Chunk) (needed : Nat),
    readPng f = .ok movie → chunks f f.size 8 = .ok cs → f.size ≤ 8 * 2 ^ 20 → needed ≤ (join cs "IDAT").size →
      reads f needed = (0, movie.orientation)

/- ---- Examples ---- -/

private def chunkOf (type : String) (data : List UInt8) : List UInt8 :=
  let named := type.toUTF8.toList ++ data
  let four (n : Nat) := [(n / 2 ^ 24).toUInt8, (n / 2 ^ 16).toUInt8, (n / 2 ^ 8).toUInt8, n.toUInt8]
  four data.length ++ named ++ four (crc ⟨named.toArray⟩)

/-- One gray pixel, with chunks in front of the image data, behind it, and behind the end -/
private def file (front behind after : List UInt8) : File := ⟨([0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a] ++
  chunkOf "IHDR" [0, 0, 0, 1, 0, 0, 0, 1, 8, 0, 0, 0, 0] ++ front ++ chunkOf "IDAT" [0x78, 1, 1, 2, 0] ++
  chunkOf "IDAT" [0xfd, 0xff, 0, 7, 0, 9, 0, 8] ++ behind ++ chunkOf "IEND" [] ++ after).toArray⟩

/-- An orientation, for both orders of bytes -/
private def turned (large : Bool) (n : UInt8) : List UInt8 := chunkOf "eXIf" <|
  if large then [0x4d, 0x4d, 0, 42, 0, 0, 0, 8, 0, 1, 1, 18, 0, 3, 0, 0, 0, 1, 0, n, 0, 0, 0, 0, 0, 0]
  else [0x49, 0x49, 42, 0, 8, 0, 0, 0, 1, 0, 18, 1, 3, 0, 1, 0, 0, 0, n, 0, 0, 0, 0, 0, 0, 0]

private def meant (f : File) : Option Nat := (readPng f).toOption.map (·.orientation)
/-- The definition accepts the file, and the reader says the same. -/
private def agrees (f : File) (orientation : Nat) : Bool := meant f == some orientation && reads f 13 == (0, orientation)

#guard agrees (file [] [] []) 1
-- In front of the image data, behind it, with other chunks around it, and behind the end, where nothing counts
#guard (List.range 9).all fun n => [true, false].all fun large =>
  agrees (file (turned large n.toUInt8) [] []) (max 1 n) && agrees (file [] (chunkOf "tEXt" [65, 0, 66] ++ turned large n.toUInt8) []) (max 1 n)
#guard agrees (file [] [] (turned true 6)) 1
-- No number above 8 is an orientation. Data that nobody can read has none.
#guard agrees (file (turned true 9) [] []) 1
#guard agrees (file (chunkOf "eXIf" [0x4d, 0x4d, 0, 42, 0, 0, 0, 99]) [] []) 1 && agrees (file (chunkOf "eXIf" []) [] []) 1
-- As in JPEG files
#guard agrees (file (chunkOf "eXIf" ((ascii "Exif").map Nat.toUInt8 ++ [0, 0] ++ ((turned true 5).drop 8).take 26)) [] []) 5
-- The definition refuses a second one. The reader takes the first one.
private def twice := file (turned true 3) (turned true 4) []
#guard meant twice == none && reads twice 13 == (0, 3)
-- A file that lacks its last chunk isn't complete.
private def cut := (file [] [] []).extract 0 ((file [] [] []).size - 12)
#guard meant cut == none && (reads cut 13).1 == 422
-- If the image data lacks a byte for the last row, the reader refuses the chunk behind it.
#guard (reads (file [] [] []) 14).1 == 422

end Kotsubu.Spec.Png.Places
