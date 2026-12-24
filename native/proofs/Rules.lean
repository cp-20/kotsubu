import Std

/- Rules that become code.

   Each rule has a single definition here. Write.lean writes it as C for
   native/geometry.h, and as JavaScript for src/engine/geometry.mjs and
   test/memory-plans.mjs.
   Claims.lean tells what is proven about the rules. -/
namespace Kotsubu.Rules

/- The rules work with any kind of number: natural numbers for the claims,
   numbers that know whether C could compute them, and the text of an
   expression in C or JavaScript. -/
class Number (α : Type) [Add α] [Sub α] [Mul α] [Div α] where
  num : Nat → α
  larger : α → α → α
  /-- x if a ≤ b, else y -/
  pick (a b x y : α) : α
  /-- 1 if a ≤ b holds for each of these pairs, else 0 -/
  all : List (α × α) → α

open Number

/- ---- Limits ---- -/

/-- The most bytes of a file, and of a color profile, which is ignored if it is
    larger -/
def mostFile := 8 * 2 ^ 20
def mostProfile := 256 * 2 ^ 10

/-- The most pixels of a source, of a JPEG source, of a result, and of a lossless
    one. Cameras of phones have up to 50 million pixels. A JPEG reader can leave
    out most of them before they need any memory. -/
def mostPixels := 12000000
def mostJpegPixels := 50 * 2 ^ 20
def mostResult := 6000000
def mostLossless := 2400000
/-- Up to here, there is always enough memory for sources that must be there as a
    whole, like the canvas of an animation. Larger ones are accepted, but can
    fail. -/
def mostRarePixels := 2 * 2 ^ 20

/-- PNG files may have more pixels if both sides and the result are small. -/
def mostPngPixels := 16 * 2 ^ 20
/-- TIFF files, and the canvas of a WebP animation, are in memory as a whole. -/
def mostTiffPixels := 4 * 2 ^ 20
def mostCanvas := 6000000

/-- The most frames of an animation, and pixels in all of its canvases, before
    and after they are reduced -/
def mostFrames := 1000
def mostFramePixels := 64 * 2 ^ 20
def mostFrameResults := 16 * 2 ^ 20

section
variable {α : Type} [Add α] [Sub α] [Mul α] [Div α] [Number α]

instance (priority := low) (n : Nat) : OfNat α n := ⟨num n⟩

/- ---- Sizes ---- -/

def acceptable (w h pixels : α) : α :=
  all [(1, w), (w, 8192), (1, h), (h, 8192), (w * h, pixels)]

/-- The products could be too large for C. -/
def acceptableFrames (frames w h outW outH : α) : α :=
  all [(1, frames), (frames, num mostFrames), (frames, num mostFramePixels / (w * h)),
    (frames, num mostFrameResults / (outW * outH))]

/-- A side of the picture, or the bound for it if that is smaller. 0 is none. -/
def bounded (side bound : α) : α := pick bound 0 side (pick side bound side bound)

/- The largest result inside of x × y with the proportions of w × h -/
def fitWidth (w h x y : α) : α := pick (x * h) (y * w) x (larger 1 (w * y / h))
def fitHeight (w h x y : α) : α := pick (x * h) (y * w) (larger 1 (h * x / w)) y

/- The blocks of a JPEG file have eight samples in each direction, of which
   the decoder can compute fewer. With this many, each new pixel has at least one
   of its own. -/
def leastSamples (w h outW outH : α) : α :=
  larger ((8 * outW - 1) / w + 1) ((8 * outH - 1) / h + 1)

/-- The next number of samples that the JPEG reader has a transform for -/
def nextSamples (least : α) : α := pick least 1 1 (pick least 2 2 (pick least 4 4 8))

/-- A side of the picture if blocks have only this many samples -/
def reduced (side samples : α) : α := (side * samples + 7) / 8

/-- What the last sample covers behind the picture, in eighths of a sample -/
def padding (side samples : α) : α := 8 * reduced side samples - side * samples

def resizable (w h outW outH orientation padX padY : α) : α :=
  all [(1, outW), (outW, w), (w, 8192), (1, outH), (outH, h), (h, 8192),
    (1, orientation), (orientation, 8), (0, padX), (padX, 7), (0, padY), (padY, 7)]

/- The JPEG writer keeps the coefficients of the whole picture. Most rows of
   MCUs replace pixels which it has read, instead of using more memory. An MCU
   has unit × unit pixels: 8 with all colors, and 16 with colors at half the
   size. -/

def mcuRows (h unit : α) : α := (h + unit - 1) / unit

/-- The bytes of the coefficients in a row of MCUs: 128 for each block -/
def coefficientRow (w unit : α) : α := pick unit 8 (384 * ((w + 7) / 8)) (768 * ((w + 15) / 16))

/-- The first rows need their own memory if there is less for the pixels than
    for the coefficients. -/
def extraRows (w h unit : α) : α :=
  larger (mcuRows h unit) (4 * w * h / coefficientRow w unit) - 4 * w * h / coefficientRow w unit

/- ---- The smaller file ---- -/

/-- Whether a file is worth having instead of another one: it's smaller, and not
    empty. -/
def replaces (current offer : α) : α := all [(1, offer), (offer + 1, current)]

/-- The bytes that each picture adds to an animated WebP file: a header, and at
    least this much of its own -/
def frameHeader := 24
def leastFrame := 14

/-- The least size of a file, if this much is written and some pictures follow -/
def leastFile (written pictures : α) : α := written + num (frameHeader + leastFrame) * pictures

/- ---- Plans for the memory ---- -/

/- A plan has the sums of what the code requests, for a file of n bytes, a
   picture of w × h pixels, and a result of outW × outH pixels, before any
   rotation. Each block counts with at most 16 bytes more than its size. All
   small blocks count as a part of the start. test/memory.test.mjs checks that
   the code follows the plans. -/

/-- The memory of the module, where its data and its stack end, and the largest
    JPEG result that the plans cover -/
def memory := 64 * 2 ^ 20
def firstAddress := 1052000
def mostJpeg := 25000000

/-- Where blocks can begin, and enough for the small ones -/
def start : α := num firstAddress + 150000

/-- A part of a conversion: the bytes of the blocks which can stay until later
    parts, and of all others -/
structure Part (α : Type) where
  kept : α
  borrowed : α

/-- The memory for some parts, if this much is in use before -/
def forParts (before : α) : List (Part α) → α
  | [] => before
  | part :: rest => larger (before + part.kept + part.borrowed) (forParts (before + part.kept) rest)

/-- How a file is written: at first, at most `kept` bytes in at most `blocks`
    blocks are in use. All requests have `written` bytes, and none has more than
    `largest`. -/
structure Writer (α : Type) where
  blocks : α
  kept : α
  written : α
  largest : α

def forWriter (p : Writer α) : α := p.kept + p.written + p.blocks * p.largest

def profile : α := num mostProfile + 100

/-- What resize_new() allocates: the weights, and the rows which it needs. There
    are at most 3 * w / outW + 4 pairs of weights for a new pixel. -/
def tables (w h outW outH : α) : α :=
  8 * (outW + 3) * (3 * (w / outW) + 4) + 8 * (outH + 3) * (3 * (h / outH) + 4) +
  40 * (outW + 3) * (3 * (h / outH) + 4) + 8 * (w + 5) + 4 * (outW + 3) + 300

/-- The same for a picture that may be turned -/
def resizer (w h outW outH : α) : α := larger (tables w h outW outH) (tables h w outH outW)

/-- What the resizers for animations allocate: they take the average of areas. -/
def areas (w h outW outH : α) : α :=
  8 * (outW + 3) * (w / outW + 2) + 8 * (outH + 3) * (h / outH + 2) + 16 * (larger w h + 5) +
  4 * (larger outW outH + 3) + 1000

def frame (outW outH : α) : α := 4 * (outW * outH)

/-- Brightness and colors, in complete macroblocks -/
def planes (outW outH : α) : α := 3 * ((outW + 15) * (outH + 15)) / 2

/-- The rows and pictures of libwebp's decoder, whose files can have a code for
    each block of 4 × 4 pixels, but at most 65536 codes -/
def lossless (w h : α) : α :=
  let blocks := (w + 3) / 4 * ((h + 3) / 4)
  4 * pick (w * h) 2101248 (w * h) 2101248 + 68 * larger w h + 12 * blocks +
  pick (20480 * blocks) 4194304 (20480 * blocks) 4194304 + 12 * pick blocks 65536 blocks 65536 + 100000

def lossy (w h : α) : α := 260 * larger w h + 10000

/-- png-reader.c or libpng -/
def readPng (n w h outW outH : α) : List (Part α) :=
  [⟨n + 100 * larger w h + 3300000 + (resizer w h outW outH + frame outW outH), 44 * larger w h + 1048576⟩]

/-- jpeg-reader.c, with a part of the coefficients and a copy for each scan. If
    the result is in planes, and the encoder needs too much memory, they become
    pixels. -/
def readJpeg (n w h outW outH : α) : List (Part α) :=
  let s := larger w h
  [⟨n + 2 * profile + 40 * s + 30000 + (resizer w h outW outH + larger (frame outW outH) (planes outW outH)),
    32 * s + 4194304 + 128 * 30000 + 3 * (96 * (s + 96) + 2 * ((s / 8 + 35) * (s / 8 + 97)))⟩,
   ⟨frame outW outH, 0⟩]

/-- libjpeg-turbo, with all coefficients if there are several scans. Larger files
    of this kind can fail. It keeps a copy of some segments, and a color profile
    can be there once more. -/
def readRareJpeg (n w h outW outH : α) : List (Part α) :=
  [⟨3 * n + 2 * profile + pick (w * h) (num mostRarePixels) (8 * ((w + 32) * (h + 32))) 0 +
      400 * larger w h + (resizer w h outW outH + frame outW outH), 12 * larger w h⟩]

def readWebp (n w h outW outH : α) : List (Part α) :=
  [⟨n + profile + (resizer w h outW outH + frame outW outH), lossless w h + lossy w h⟩]

/-- An animated WebP file with a single frame -/
def readWebpFrame (n w h outW outH : α) : List (Part α) :=
  [⟨n + profile + 4 * (w * h), lossless w h + lossy w h⟩, ⟨resizer w h outW outH + frame outW outH, 0⟩]

/-- Large ones stay as they are in the file, with one byte for each pixel. -/
def readGif (n w h outW outH : α) : List (Part α) :=
  [⟨n + 30000 + pick (w * h) 1048576 (8 * (w * h)) (w * h) + (resizer w h outW outH + frame outW outH), 4 * w⟩]

/-- What libtiff needs to decode a strip or tile of w × h pixels: at most 8 bytes
    for each of them, and in its decoder either all coefficients of a JPEG file
    or the pixels of a WebP file -/
def strip (w h : α) : α :=
  8 * (w * h) + larger (8 * ((w + 32) * (h + 32))) (lossless w h + lossy w h) + 300000

/-- The tags of the file and a copy of a strip are not larger than the file. -/
def readTiff (n w h outW outH stripW stripH : α) : List (Part α) :=
  [⟨2 * n + 4 * (w * h) + 20 * larger w h, strip stripW stripH⟩, ⟨resizer w h outW outH + frame outW outH, 0⟩]

/-- From another module -/
def readPixels (w h outW outH : α) : List (Part α) :=
  [⟨4 * (w * h) + (resizer w h outW outH + frame outW outH), 0⟩]

/-- output.c adds pieces of this size. -/
def pieces (bytes : α) : α := (bytes / 65536 + 1) * 65572

/-- A WebP file that is written in the simple way is not larger, nor any PNG
    file. -/
def rawFile (outW outH : α) : α := 5 * (outW * outH) + 100000

/-- The simple way needs nothing else, except to add a color profile. -/
def writeWebp (outW outH bytes : α) : Writer α :=
  ⟨4, start + profile + frame outW outH, pieces (bytes + profile) + profile + 300, profile + 300⟩

/-- The tables of zlib-ng and the buffers of libpng -/
def deflater : α := 350300 + 8 * 12000

def writePng (outW outH bytes : α) : Writer α :=
  ⟨4, start + profile + frame outW outH, pieces (bytes + profile) + 2 * profile + deflater, 350300⟩

def writeJpeg (outW outH unit bytes : α) : Writer α :=
  let row := coefficientRow outW unit + 16
  ⟨4, start + profile + frame outW outH, extraRows outW outH unit * row + 12 * 65572 + pieces (bytes + profile),
    larger row 65572⟩

/-- The simple way for animations, whose output has a fixed place: two pictures
    and some more bytes -/
def movie (outW outH : α) : α := 2 * frame outW outH + 17332 + 12582932 + 131072 + 2 * 65572

/-- The canvas, the one before, and the pixels of a frame -/
def gifFrames (n w h : α) : α :=
  n + 30000 + 8 * (w * h) + pick (w * h) 1048576 (4 * (w * h)) (pick (w * h) 4194304 4194304 (w * h))

def gifMovie (n w h outW outH : α) : List (Part α) :=
  [⟨gifFrames n w h + areas w h outW outH + movie outW outH, 0⟩]

def webpMovie (n w h outW outH : α) : List (Part α) :=
  [⟨n + 100000 + profile + 4 * (w * h) + areas w h outW outH + movie outW outH, lossless w h + lossy w h⟩]

/-- With frames from another module -/
def pixelMovie (w h outW outH : α) : List (Part α) :=
  [⟨4 * (w * h) + areas w h outW outH + movie outW outH, 0⟩]

/-- For writers in other modules, this one resizes each frame of a GIF file, and
    makes a PNG file of it. -/
def gifPictures (n w h outW outH : α) : List (Part α) :=
  [⟨gifFrames n w h, 4 * (w * h) + (resizer w h outW outH + frame outW outH)⟩,
   ⟨0, 2 * frame outW outH + deflater + pieces (rawFile outW outH)⟩]

def webpPictures (n w h outW outH : α) : List (Part α) :=
  [⟨n + 100000 + 4 * (w * h), lossless w h + lossy w h⟩,
   ⟨0, 4 * (w * h) + (resizer w h outW outH + frame outW outH)⟩,
   ⟨0, 2 * frame outW outH + deflater + pieces (rawFile outW outH)⟩]

end

end Kotsubu.Rules
