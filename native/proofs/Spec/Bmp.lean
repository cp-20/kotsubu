import Spec.Files

/-! # BMP

"Bitmap Storage", "Bitmap Compression", and the pages about BITMAPFILEHEADER,
BITMAPCOREHEADER, BITMAPINFOHEADER, BITMAPV4HEADER and BITMAPV5HEADER in the
documentation of the Windows API (learn.microsoft.com). Names like biWidth are
from there. Every number has its lowest byte first.

A file has two headers, then masks or a color table, and then the pixels. -/

namespace Kotsubu.Spec
namespace Bmp

/-- Number k of those which follow each other from place i on, with 1, 4, 8, 16, 24
    or 32 bits each. The first one in a byte has its highest bits. Larger ones have
    their lowest byte first. -/
def number (f : File) (i bits k : Nat) : Nat :=
  let byte (n : Nat) : Nat := (f.get! (i + n)).toNat
  if bits ≤ 8 then byte (k * bits / 8) / 2 ^ (8 - bits - k * bits % 8) % 2 ^ bits
  else (List.range (bits / 8)).foldr (fun n higher => byte (k * (bits / 8) + n) + 256 * higher) 0

-- "If the first byte in the bitmap is 0x1F, the byte represents two pixels. The
-- first pixel contains the color in the second table entry, and the second pixel
-- contains the color in the sixteenth table entry."
#guard (List.range 2).map (number ⟨#[0x1f]⟩ 0 4) = [1, 15]
#guard (List.range 8).map (number ⟨#[0x1f]⟩ 0 1) = [0, 0, 0, 1, 1, 1, 1, 1]
#guard (List.range 2).map (number ⟨#[0, 1, 2, 3, 4]⟩ 1 16) = [0x201, 0x403]

/- ---- Headers ---- -/

/-- What a file header and an info header say -/
structure Header where
  /-- bfOffBits: the place of the pixels -/
  start : Nat
  /-- biSize -/
  size : Nat
  w : Nat
  h : Nat
  /-- Is the first row the highest one? -/
  down : Bool := false
  /-- biBitCount: the number of bits for each pixel -/
  bits : Nat
  /-- biCompression: BI_RGB is 0, BI_RLE8 is 1, BI_RLE4 is 2, and BI_BITFIELDS is 3.
      BI_ALPHABITFIELDS from Windows CE is 6. -/
  compression : Nat := 0
  /-- biClrUsed: the number of colors in the table, or 0 for all that are possible -/
  colors : Nat := 0

/-- The numbers of bits which a header allows. (Windows CE also had 2.) -/
def Header.depths (h : Header) : List Nat :=
  match h.compression with
  | 0 => if h.size = 12 then [1, 4, 8, 24] else [1, 4, 8, 16, 24, 32]
  | 1 => [8]
  | 2 => [4]
  | 3 | 6 => [16, 32]
  | _ => []

/-- Both headers. The second one is a BITMAPCOREHEADER with 12 bytes, which is also
    that of OS/2 1.x, or begins like a BITMAPINFOHEADER with 40 bytes. Programs also
    write 52 or 56 bytes: these are the first ones of a BITMAPV4HEADER.

    The size of the file, that of the pixels (bfSize, biSizeImage) and reserved
    fields don't count. Hardly any decoder looks at them, and there are files with
    other numbers. Our code leaves out all profiles and descriptions of colors in the
    larger headers. -/
def header (f : File) : Read Header := do
  rule "the file starts with BM" (hasAt f 0 (ascii "BM"))
  let start ← little f 10 4
  let size ← little f 14 4
  supported "BMP from OS/2 2.x" (size < 16 || 64 < size || [40, 52, 56].contains size)
  rule "the header has one of the known sizes" ([12, 40, 52, 56, 108, 124].contains size)
  let old := size = 12
  let compression ← if old then pure 0 else little f 30 4
  -- Number 4 is BI_JPEG, or RLE24 from OS/2. Number 5 is BI_PNG.
  supported "BMP with JPEG, PNG or RLE24 data" (compression ≠ 4 && compression ≠ 5)
  rule "there is one plane" ((← little f (if old then 22 else 26) 2) = 1)
  let height ← if old then little f 20 2 else little f 22 4
  -- A negative height
  let down := 2 ^ 31 ≤ height
  let h : Header := {
    start, size, compression, down
    w := ← if old then little f 18 2 else little f 18 4
    h := if down then 2 ^ 32 - height else height
    bits := ← little f (if old then 24 else 28) 2
    colors := ← if old then pure 0 else little f 46 4 }
  rule "the picture has a width and a height" (0 < h.w && h.w < 2 ^ 31 && 0 < h.h)
  rule "the compression allows this number of bits" (h.depths.contains h.bits)
  rule "compressed rows go from the bottom to the top" (!h.down || h.compression ≠ 1 && h.compression ≠ 2)
  return h

/- ---- Colors ---- -/

/-- The bits of a pixel for its red, green, blue or alpha: so many, above some lower
    ones -/
structure Channel where
  low : Nat
  bits : Nat

/-- The bits of a mask. "Bits set in each DWORD mask must be contiguous and should
    not overlap the bits of another mask. All the bits in the pixel do not need to
    be used." So masks may overlap, even if they should not. -/
def channel (mask : Nat) : Read Channel := do
  let ones := (List.range 32).filter mask.testBit
  let low := ones.headD 0
  rule "the bits of a mask follow each other" (ones = .range' low ones.length)
  return { low, bits := ones.length }

/-- The value of a channel, on a scale up to 255 -/
def Channel.value (c : Channel) (pixel : Nat) : Rat :=
  (pixel / 2 ^ c.low % 2 ^ c.bits : Nat) * 255 / (2 ^ c.bits - 1 : Nat)

/-- What the number of a pixel means -/
inductive Colors where
  /-- It's an index into this table. An index behind it is black. The document knows
      no such index, but there are files with them, and Firefox, Chromium and our
      code agree. -/
  | table (colors : Array Light)
  /-- It has a value for each channel. Without bits for alpha, it's opaque. -/
  | channels (r g b a : Channel)

def black : Light := .solid 0 0 0

def Colors.light : Colors → (pixel : Nat) → Light
  | .table colors, index => colors.getD index black
  | .channels r g b a, pixel =>
    (Light.solid (r.value pixel) (g.value pixel) (b.value pixel)).fade (if a.bits = 0 then 255 else a.value pixel)

/-- Does a program have to round these colors? It has nothing to do for 8 bits. For
    others, programs take the nearest number, round down, or repeat the bits. All of
    these give one of the two nearest levels. -/
def Colors.rounded : Colors → Bool
  | .table _ => false
  | .channels r g b a => [r, g, b, a].any fun c => c.bits ≠ 8 && c.bits ≠ 0

/-- The color table behind the header. Each color has a byte for blue, green, red,
    and a reserved one (RGBQUAD), which a BITMAPCOREHEADER doesn't have (RGBTRIPLE).

    The table ends before the pixels. So it can have fewer colors than the header
    says. A BITMAPCOREHEADER has no other way to say that there are "up to 256
    entries". -/
def Header.table (h : Header) (f : File) : Read (Array Light) := do
  let size := if h.size = 12 then 3 else 4
  let most := 2 ^ h.bits
  let count := min (if h.colors = 0 then most else min h.colors most) ((h.start - (14 + h.size)) / size)
  -- Programs disagree about files whose pixels start where the table should be.
  rule "there is a color table" (0 < count)
  let table ← part f (14 + h.size) (count * size)
  let value (i : Nat) : Rat := (table.get! i).toNat
  return .ofFn fun c : Fin count => .solid (value (c * size + 2)) (value (c * size + 1)) (value (c * size))

/-- The masks for red, green, blue and alpha of BI_BITFIELDS or BI_ALPHABITFIELDS.
    They are behind the first 40 bytes of the header, so larger ones contain them.
    There is one for alpha from 56 bytes on, and always with BI_ALPHABITFIELDS.

    A mask can't get any value from bits which a pixel doesn't have, so these don't
    count. Programs write such a mask for alpha if there is none. -/
def Header.masks (h : Header) (f : File) : Read Colors := do
  let count := if h.compression = 6 || 56 ≤ h.size then 4 else 3
  rule "the pixels are behind the masks" (54 + 4 * count ≤ h.start)
  let mask (k : Nat) : Read Channel := do channel ((← little f (54 + 4 * k) 4) % 2 ^ h.bits)
  let r ← mask 0
  let g ← mask 1
  let b ← mask 2
  let a ← if count = 4 then mask 3 else pure ⟨0, 0⟩
  -- The document doesn't say what a color without bits is. Programs refuse such
  -- files, or take 0.
  rule "red, green and blue have bits" (0 < r.bits && 0 < g.bits && 0 < b.bits)
  return .channels r g b a

/-- With BI_RGB, "the value for blue is in the least significant 8 bits, followed by 8
    bits each for green and red. The high byte in each DWORD is not used." With 16
    bits for a pixel, these are 5 bits each. -/
def Header.meaning (h : Header) (f : File) : Read Colors := do
  rule "the pixels are behind the header" (14 + h.size ≤ h.start)
  if h.bits ≤ 8 then return .table (← h.table f)
  if h.compression ≠ 0 then h.masks f
  else if h.bits = 16 then return .channels ⟨10, 5⟩ ⟨5, 5⟩ ⟨0, 5⟩ ⟨0, 0⟩
  else return .channels ⟨16, 8⟩ ⟨8, 8⟩ ⟨0, 8⟩ ⟨0, 0⟩

/- ---- Pixels ---- -/

/-- Rows without compression. Each of them starts at a multiple of four bytes from
    the first one. The bytes which fill up the last one mean nothing, so they may be
    missing. -/
def Header.rows (h : Header) (f : File) (colors : Colors) : Read (Grid Light) := do
  let stride := (h.w * h.bits + 31) / 32 * 4
  rule "nothing is missing at the end" (h.start + stride * (h.h - 1) + (h.w * h.bits + 7) / 8 ≤ f.size)
  return .make h.w h.h fun x y =>
    colors.light (number f (h.start + stride * (if h.down then y else h.h - 1 - y)) h.bits x)

/-- What two or more bytes of "Bitmap Compression" say -/
inductive Code where
  /-- "Encoded mode" and "absolute mode": pixels with these indices -/
  | pixels (indices : List Nat)
  | endOfLine
  | endOfBitmap
  | delta (right up : Nat)
  deriving DecidableEq

/-- The code at place i, for indices with 4 or 8 bits, and the place behind it -/
def code (f : File) (bits i : Nat) : Read (Code × Nat) := do
  match ← byte f i, ← byte f (i + 1) with
  | 0, 0 => return (.endOfLine, i + 2)
  | 0, 1 => return (.endOfBitmap, i + 2)
  | 0, 2 => return (.delta (← byte f (i + 2)) (← byte f (i + 3)), i + 4)
  | 0, count => do
    -- All indices follow, and fill a multiple of two bytes.
    let size := (count * bits + 7) / 8
    rule "nothing is missing at the end" (i + 2 + size ≤ f.size)
    return (.pixels ((List.range count).map (number f (i + 2) bits)), i + 2 + (size + 1) / 2 * 2)
  | count, _ =>
    -- The second byte has one index, or two that take turns.
    return (.pixels ((List.range count).map fun k => number f (i + 1) bits (k % (8 / bits))), i + 2)

/-- The place of the next pixel: how many there are to its left, and how many rows are
    below it. And all pixels, from the lowest row to the highest -/
structure Pen where
  x : Nat := 0
  y : Nat := 0
  pixels : Array Light

/-- Draw pixels to the right, and leave out those behind the end of the row. There are
    files with them: some programs write too large counts, or count the byte that
    fills up the data of absolute mode. Firefox reads both kinds in this way. -/
def Pen.draw (p : Pen) (w : Nat) : List Light → Pen
  | [] => p
  | color :: others =>
    if p.x < w then { p with x := p.x + 1, pixels := p.pixels.set! (p.y * w + p.x) color }.draw w others else p

/-- All pixels, from the codes at place i on. There are at most `most` codes. What is
    behind the highest row doesn't matter. The code for the end may be missing behind
    the last pixel. Pillow and ffmpeg don't need it, either. -/
def Header.runs (h : Header) (f : File) (colors : Colors) : (most : Nat) → (i : Nat) → Pen → Read (Array Light)
  | 0, _, _ => .error (.damaged "the compressed pixels have an end")
  | most + 1, i, p => do
    if p.y = h.h then return p.pixels
    if f.size < i + 2 then
      rule "the last row is complete" (p.y + 1 = h.h && p.x = h.w)
      return p.pixels
    match ← code f h.bits i with
    | (.pixels indices, next) => h.runs f colors most next (p.draw h.w (indices.map colors.light))
    | (.endOfLine, next) => h.runs f colors most next { p with x := 0, y := p.y + 1 }
    | (.endOfBitmap, _) => return p.pixels
    | (.delta right up, next) => do
      rule "a delta stays inside of the picture" (p.x + right ≤ h.w && p.y + up ≤ h.h)
      h.runs f colors most next { p with x := p.x + right, y := p.y + up }

/-- A picture with BI_RLE8 or BI_RLE4. Codes can leave out pixels, and the document
    doesn't say what these show. They are transparent in browsers, have the first
    color of the table in Pillow and ffmpeg, and are black in our code. -/
def Header.compressed (h : Header) (f : File) (colors : Colors) : Read (Grid Light) := do
  -- So a few bytes are enough for any number of pixels, more than a computer can
  -- hold. This is the largest number that Kotsubu reads (docs/api.md).
  if 4194304 < h.w * h.h then .error (.undefined "compressed BMP with more than 4194304 pixels")
  let pixels ← h.runs f colors f.size h.start { pixels := .replicate (h.w * h.h) black }
  return .make h.w h.h fun x y => pixels[(h.h - 1 - y) * h.w + x]!

/-- All codes from place i on -/
private def codes (f : File) (bits : Nat) : (most : Nat) → (i : Nat) → List Code
  | 0, _ => []
  | most + 1, i => match code f bits i with
    | .ok (code, next) => code :: codes f bits most next
    | .error _ => []

-- The examples of the document, with 8 and with 4 bits
#guard codes ⟨#[0x03, 0x04, 0x05, 0x06, 0x00, 0x03, 0x45, 0x56, 0x67, 0x00, 0x02, 0x78, 0x00, 0x02, 0x05, 0x01,
    0x02, 0x78, 0x00, 0x00, 0x09, 0x1e, 0x00, 0x01]⟩ 8 99 0 =
  [.pixels [0x04, 0x04, 0x04], .pixels [0x06, 0x06, 0x06, 0x06, 0x06], .pixels [0x45, 0x56, 0x67],
   .pixels [0x78, 0x78], .delta 5 1, .pixels [0x78, 0x78], .endOfLine,
   .pixels [0x1e, 0x1e, 0x1e, 0x1e, 0x1e, 0x1e, 0x1e, 0x1e, 0x1e], .endOfBitmap]
#guard codes ⟨#[0x03, 0x04, 0x05, 0x06, 0x00, 0x06, 0x45, 0x56, 0x67, 0x00, 0x04, 0x78, 0x00, 0x02, 0x05, 0x01,
    0x04, 0x78, 0x00, 0x00, 0x09, 0x1e, 0x00, 0x01]⟩ 4 99 0 =
  [.pixels [0, 4, 0], .pixels [0, 6, 0, 6, 0], .pixels [4, 5, 5, 6, 6, 7], .pixels [7, 8, 7, 8], .delta 5 1,
   .pixels [7, 8, 7, 8], .endOfLine, .pixels [1, 0xe, 1, 0xe, 1, 0xe, 1, 0xe, 1], .endOfBitmap]

end Bmp

def readBmp (f : File) : Read Movie := do
  let h ← Bmp.header f
  let colors ← h.meaning f
  let pixels ← if h.compression = 1 || h.compression = 2 then h.compressed f colors else h.rows f colors
  return { w := h.w, h := h.h, steps := [{ place := ⟨0, 0, h.w, h.h⟩, image := .pixels pixels colors.rounded }] }

end Kotsubu.Spec
