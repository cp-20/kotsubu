import Std
import Names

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
  /-- x, which is an entry of a plan with this name, or with one of several. The value is the same. -/
  named : String → α → α

open Number

/- ---- Limits ---- -/

/-- The most bytes of a file, and of a color profile, which is ignored if it is
    larger -/
def mostFile := 8 * 2 ^ 20
/-- Larger files are accepted, too, but there isn't always enough memory for them. BMP files
    and animated PNG files can't have more than `mostFile`. -/
def mostInput := 32 * 2 ^ 20
def mostProfile := 256 * 2 ^ 10

/-- The most pixels of a source, of a JPEG source, of a result, and of a lossless
    one. Cameras of phones have up to 50 million pixels. A JPEG reader can leave
    out most of them before they need any memory. -/
def mostPixels := 12000000
def mostJpegPixels := 50 * 2 ^ 20
/-- A JPEG file can have more pixels, and longer sides, if the result is at most half as wide and high. Then
    the reader computes at most half of the samples in each direction, and nobody else sees so many. -/
def mostLargeJpegPixels := 200 * 2 ^ 20
def mostResult := 6000000
def mostLossless := 2400000
/-- Up to here, there is always enough memory for sources that must be there as a
    whole, like the canvas of an animation. Larger ones are accepted, but can
    fail. -/
def mostRarePixels := 2 * 2 ^ 20

/-- PNG, TIFF, AVIF and WebP files with a single picture can have more pixels than that, and longer sides. Most of
    them go to the resizer row by row. If a file needs the picture as a whole, that can take too much memory. -/
def mostStillPixels := 50 * 2 ^ 20
/-- BMP files and some TIFF files are in memory as a whole, and so is the canvas of a WebP
    animation. -/
def mostWholePixels := 4 * 2 ^ 20
def mostCanvas := 6000000

/-- The most frames of an animation, and pixels in all of its canvases, before
    and after they are reduced -/
def mostFrames := 2000
def mostFramePixels := 512 * 2 ^ 20
def mostFrameResults := 128 * 2 ^ 20
/-- The same for the canvases of an AVIF file, before they are reduced. To read them can take
    ten times as long as other ones. -/
def mostPicturePixels := 64 * 2 ^ 20

/-- A row of the table in docs/api.md: the most pixels up to which a file of this kind
    always has enough memory, and the most that are accepted. In between, a conversion
    can end with status 413. -/
structure Limit where
  kind : String
  always : Nat
  accepted : Nat

namespace Limit
def jpeg : Limit := ⟨"JPEG", mostJpegPixels, mostLargeJpegPixels⟩
def rareJpeg : Limit := ⟨"JPEG with more than 128 scans", mostRarePixels, mostLargeJpegPixels⟩
def png : Limit := ⟨"PNG", mostPixels, mostStillPixels⟩
def webpStill : Limit := ⟨"WebP with a single frame", mostPixels, mostStillPixels⟩
def gifStill : Limit := ⟨"GIF with a single frame", mostPixels, mostPixels⟩
def gif : Limit := ⟨"Animated GIF", mostRarePixels, mostPixels⟩
def webp : Limit := ⟨"Animated WebP", mostRarePixels, mostCanvas⟩
def apng : Limit := ⟨"APNG", mostRarePixels, mostRarePixels⟩
def tiff : Limit := ⟨"TIFF", mostRarePixels, mostStillPixels⟩
def bmp : Limit := ⟨"BMP", mostWholePixels, mostWholePixels⟩
end Limit

def limits : List Limit :=
  [.jpeg, .rareJpeg, .png, .webpStill, .gifStill, .gif, .webp, .apng, .tiff, .bmp]

section
variable {α : Type} [Add α] [Sub α] [Mul α] [Div α] [Number α]

instance (priority := low) (n : Nat) : OfNat α n := ⟨num n⟩

/- ---- Sizes ---- -/

def acceptable (w h pixels : α) : α :=
  all [(1, w), (w, 8192), (1, h), (h, 8192), (w * h, pixels)]
def acceptableLarge (w h pixels : α) : α :=
  all [(1, w), (w, 16384), (1, h), (h, 16384), (w * h, pixels)]

/-- The pixels of the frames of an animation so far, with one more that can change `part` pixels of its
    canvas. The rest of the canvas also takes a little time, but no frame counts more than all of it.
    The sum could be too large for C, so it stops above the limit. -/
def addFrame (sum canvas part most : α) : α :=
  let smaller (a b : α) : α := pick a b a b
  smaller (most + 1) (sum + smaller canvas (part + canvas / 16))

/-- All frames together, before and after they are reduced -/
def acceptableFrames (frames pixels results : α) : α :=
  all [(1, frames), (frames, num mostFrames), (pixels, num mostFramePixels), (results, num mostFrameResults)]

/-- The same for an AVIF file, whose frames always count as a whole. The products could be too large for C. -/
def acceptablePictures (frames w h outW outH : α) : α :=
  all [(1, frames), (frames, num mostFrames), (frames, num mostPicturePixels / (w * h)),
    (frames, num mostFrameResults / (outW * outH))]

/-- A side of the picture, or the bound for it if that is smaller. 0 is none. -/
def bounded (side bound : α) : α := pick bound 0 side (pick side bound side bound)

/- The largest result inside of x × y with the proportions of w × h -/
def fitWidth (w h x y : α) : α := pick (x * h) (y * w) x (larger 1 (w * y / h))
def fitHeight (w h x y : α) : α := pick (x * h) (y * w) (larger 1 (h * x / w)) y

/- If the result has to fill a box of x × y, only a part of the picture stays: the largest one with this shape, whose sides are
   rounded to the nearest pixel. This is its width. Its height is the same with all sides exchanged. -/
def partSide (w h x y : α) : α := pick (w * y) (h * x) w (larger 1 ((2 * h * x + y) / (2 * y)))

/-- And its first pixel. `place` is from 0 to 65536 and says how much of what is left out is in front of the part. -/
def partBegins (side part place : α) : α := ((side - part) * place + 32768) / 65536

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
  all [(1, outW), (outW, w), (outW, 8192), (w, 16384), (w, 8192 * outW),
    (1, outH), (outH, h), (outH, 8192), (h, 16384), (h, 8192 * outH),
    (1, orientation), (orientation, 8), (0, padX), (padX, 7), (0, padY), (padY, 7)]

/- ---- The smaller file ---- -/

/-- Whether a file is worth having instead of another one: it's smaller, and not
    empty. -/
def replaces (current offer : α) : α := all [(1, offer), (offer + 1, current)]

/- ---- The largest file ---- -/

/-- The header of each picture in an animated WebP file -/
def frameHeader := 24

/-- The most bytes of an animation -/
def mostMovie := 12 * 2 ^ 20

/-- The simple way in vp8l.c stores any picture in four bytes for each pixel and this many
    more. vp8l_plan_plain() promises this, and its promise is proven. -/
def plainHead := 33

/-- The largest frame of an animated WebP file. movie_add() writes a picture in the simple
    way if the encoders need more. -/
def largestFrame (w h : α) : α := 4 * w * h + 128

/- ---- Plans for the memory ---- -/

/- A plan lists the blocks that the code requests, for a file of n bytes, a picture of
   w × h pixels, of which cutW × cutH stay, and a result of outW × outH pixels, all before any
   rotation.
   Claims.lean says what follows from it. The comments name the function that
   requests each block. native/test/memory.mjs compares the plans with the requests
   of real conversions.

   Most entries have a name. Write.lean makes a macro of each one for native/plan.h, and
   the code names it at its request: malloc(planned(size, PLAN_LINE(w))). The proofs in
   proofs/memory/ show that the size isn't larger, for the numbers that the function knows,
   and memory.mjs compares the blocks with each name for those of the whole file. An entry
   with several names has room for any of them.

   The plans are for the careful attempt: if a conversion fails because the memory
   ran out, it starts again in a new instance, with the ways that need the least
   memory. -/

/-- The plans are about the common module. It can have this many bytes, in 1024 pages, see
    MAXIMUM_MEMORY in compact.sh. They have the data of the program and the stack with
    524,288 bytes, and then the heap with all blocks. Nothing else needs memory there. The
    modules for AVIF and HEIC files have memories of their own, with other limits. -/
def memory := 64 * 2 ^ 20

/-- An address behind the data and the stack. test/memory.test.mjs compares it with the
    module. -/
def firstAddress := 1350000

/-- Some blocks of up to the same size -/
structure Blocks (α : Type) where
  number : α
  size : α

/-- A part of a stage: blocks which can stay until its end, or which are older than one
    that stays, and then others, all of which are free again at the end of the part -/
structure Part (α : Type) where
  stay : List (Blocks α)
  pass : List (Blocks α)

/-- What the stage before has left, and then the parts in their order. A still picture
    has a stage for reading and one for writing, and an animation has a single one. -/
structure Stage (α : Type) where
  left : List (Blocks α)
  parts : List (Part α)

def numberOf : List (Blocks α) → α
  | [] => 0
  | b :: rest => b.number + numberOf rest

def bytesOf : List (Blocks α) → α
  | [] => 0
  | b :: rest => b.number * b.size + bytesOf rest

def largestOf : List (Blocks α) → α
  | [] => 0
  | b :: rest => larger b.size (largestOf rest)

/-- Each block counts with 40 bytes more than the code asks for. That is enough for what
    malloc() adds. -/
def cost (blocks : List (Blocks α)) : α := bytesOf blocks + 40 * numberOf blocks

/-- The most that counts at any moment, if this much counted before -/
def mostFrom (before : α) : List (Part α) → α
  | [] => before
  | part :: rest => larger (before + cost part.stay + cost part.pass) (mostFrom (before + cost part.stay) rest)

def Stage.most (stage : Stage α) : α := mostFrom 0 stage.parts

/-- The largest request -/
def Stage.largest (stage : Stage α) : α :=
  largestOf (stage.parts.flatMap fun part => part.stay ++ part.pass)

/-- How much memory is enough: everything in front of the heap, 128 bytes for the allocator
    itself, and what counts. In front of each block from the stage before, there can be a
    gap which is just too small for the largest request. -/
def enough (leftNumber leftBytes largest most : α) : α :=
  num firstAddress + 128 + leftBytes + leftNumber * (largest + 56) + most

def Stage.needs (stage : Stage α) : α :=
  enough (numberOf stage.left) (bytesOf stage.left) stage.largest stage.most

/-- Several blocks with one name, which have this size together -/
@[plan_entries] def several (number : α) (name : String) (all : α) : List (Blocks α) := [⟨number, named name 0⟩, ⟨1, named name all⟩]

/- ---- Resizers ---- -/

def frame (outW outH : α) : α := 4 * (outW * outH)

/-- How many pairs of weights a new column or row has at most, if it takes the average of
    areas, or with Lanczos. Then two new ones, which have a table together, need the old ones
    of 7 instead of 6. From one new one to the next, there are so many whole old ones.
    `Weights` in Claims.lean says why this is enough. -/
@[plan_entries] def areaEach (whole : α) : α := whole + 2
@[plan_entries] def lanczosEach (whole : α) : α := 3 * whole + 4
def twosEach (whole : α) : α := (7 * whole + 11) / 2

namespace Plan
/-- The result, as pixels: new_frame() in codecs.c, or in complete macroblocks: prepare_planes() -/
@[plan_entries] def frame (outW outH : α) : α := named "FRAME" (Rules.frame outW outH)
@[plan_entries] def filter : α := named "FILTER" 300
@[plan_entries] def line (outW : α) : α := named "LINE" (4 * (outW + 15))
@[plan_entries] def areaPairs (new whole : α) : α := named "AREA_PAIRS" (8 * ((new + 3) * areaEach whole))
@[plan_entries] def lanczosPairs (new whole : α) : α := named "LANCZOS_PAIRS AREA_PAIRS" (8 * ((new + 3) * lanczosEach whole))
/-- Up to 512 bytes for each group: strips_new() -/
@[plan_entries] def values (outW h outH : α) : α := named "VALUES" (16 * ((outW + 15) * (3 * (h / outH) + 16)))
@[plan_entries] def begins (outW h outH : α) : α := named "BEGIN" ((outW + 15) * (3 * (h / outH) + 16) / 4)
@[plan_entries] def strip (outW : α) : α := named "STRIP" (outW + 15)
@[plan_entries] def partials (h outH : α) : α := named "PARTIAL" (12 * (h / outH) + 18)
@[plan_entries] def lanes (h outH : α) : α := named "LANES" (24 * (h / outH) + 128)
@[plan_entries] def last (w : α) : α := named "LAST" (4 * w)
@[plan_entries] def held (w : α) : α := named "HELD" (16 * w)
@[plan_entries] def differ (w : α) : α := named "DIFFER" (w + 15)
@[plan_entries] def packed (w : α) : α := named "PACKED" (12 * (w + 3))
@[plan_entries] def wide (w : α) : α := named "WIDE SUMS" (32 * (w + 3))
/-- Or a row that waits for the next one, if the result has half the size: allocate() in resize.c -/
@[plan_entries] def sums (w outW : α) : α := named "SUMS HELD" (8 * (w + 2 * (w / outW) + 8))
/-- A bit for each new pixel: shrink_new() -/
@[plan_entries] def marks (outW outH : α) : α := named "MARKS" (2 * ((outW + 15) / 16 * outH) + 2)
end Plan

/-- resize_new() for a still picture. A new column or row has at most three pairs of
    weights for each old one that it covers, and four more. -/
def resizer (w h outW outH : α) : List (Blocks α) :=
  [⟨2, Plan.filter⟩, ⟨1, Plan.line outW⟩, ⟨1, Plan.lanczosPairs outW (w / outW)⟩, ⟨1, Plan.lanczosPairs outH (h / outH)⟩,
   ⟨1, Plan.values outW h outH⟩, ⟨1, Plan.begins outW h outH⟩, ⟨1, Plan.strip outW⟩, ⟨1, Plan.partials h outH⟩,
   ⟨1, Plan.lanes h outH⟩, ⟨1, Plan.last w⟩, ⟨1, Plan.held w⟩, ⟨1, Plan.differ w⟩, ⟨1, Plan.packed w⟩, ⟨1, Plan.wide w⟩]

/-- resize_new() and shrink_new() for animations. They take the average of areas. -/
def areas (w h outW outH : α) : List (Blocks α) :=
  [⟨1, Plan.filter⟩, ⟨1, Plan.line outW⟩, ⟨1, Plan.areaPairs outW (w / outW)⟩, ⟨1, Plan.areaPairs outH (h / outH)⟩, ⟨1, Plan.sums w outW⟩]

/- ---- Reading ---- -/

namespace Plan
/-- save_profile() -/
@[plan_entries] def profile : α := named "PROFILE" (num mostProfile)
/-- What another module keeps between two frames: sequence_new(), movie_open(), gif_open() -/
@[plan_entries] def sequence : α := named "SEQUENCE" 1000
/-- The pixels of a source, or its canvas, and a row of them -/
@[plan_entries] def pixels (w h : α) : α := named "PIXELS" (4 * (w * h))
@[plan_entries] def row (w : α) : α := named "ROW" (4 * w)
/-- zlib_new(): the ZlibReader, and the end of the last piece of the file -/
@[plan_entries] def zlib : α := named "ZLIB" 800
end Plan

/-- save_profile() copies a profile that was joined or decompressed before. -/
def profiles : List (Blocks α) := [⟨2, named "PROFILE" (num mostProfile + 400)⟩]

namespace Plan
/-- png_reader_new() -/
@[plan_entries] def pngReader : α := named "PNG_READER" 1500
/-- jpeg_reader_new(): a JpegReader, its Scan and its codes, and the last bytes of the input -/
@[plan_entries] def jpegReader : α := named "JPEG_READER" 4500
@[plan_entries] def jpegInput : α := named "JPEG_INPUT" 21504
/-- vp8l_open(): the reader and its picture -/
@[plan_entries] def vp8lReader : α := named "VP8L_READER" 1000
end Plan

/-- The structures of png-reader.c and zlib-reader.c, and what zlib_read() has written.
    Each stream (the pixels and, for a still picture, the profile) has a ZlibReader and
    a second block for the end of the last piece of the file. -/
def pngReader (w streams : α) : List (Blocks α) :=
  [⟨1, Plan.pngReader⟩,
   ⟨2 * streams, Plan.zlib⟩,
   ⟨1, 65536 + larger (8 * w + 1) 32768 + 400⟩,             -- window: start_rows()
   ⟨1, 4 * w + 16⟩,                                         -- zeros
   ⟨1, 2 * (8 * w + 17)⟩]                                   -- lines

/-- The ring of a picture whose rows go on to a canvas: start_rows() -/
def pngRing (w : α) : Blocks α := ⟨1, 8 * (4 * w + 16)⟩

/-- png-reader.c. Small pictures stay as a whole for a while. Others go to the resizer in
    groups of eight rows. Without a resizer, the pixels become the frame. A small part of any picture has a canvas
    of its own, or is the frame: start_part() -/
def readPng (n w h cutW cutH outW outH : α) : Stage α :=
  ⟨[], [⟨[⟨1, n⟩] ++ profiles ++ pngReader w 2 ++           -- the file: convert() in core.mjs
      [pngRing w, ⟨1, 4 * (512 * 512) + 16⟩] ++             -- pixels: start_rows(), start_part()
      resizer cutW cutH outW outH ++ [⟨1, named "FRAME" (frame outW outH + 16)⟩], []⟩]⟩ -- prepare()

/-- An interlaced PNG file. If there is a resizer, only the even rows have to wait on the
    canvas. Small pictures and those without a resizer have all rows there. -/
def readInterlacedPng (n w h cutW cutH outW outH : α) : Stage α :=
  ⟨[], [⟨[⟨1, n⟩] ++ profiles ++ pngReader w 2 ++
      [pngRing w, ⟨1, larger (4 * w * ((h + 1) / 2)) (4 * (512 * 512)) + 16⟩] ++ -- canvas: start_rows()
      resizer cutW cutH outW outH ++ [⟨1, named "FRAME" (frame outW outH + 16)⟩], []⟩]⟩ -- prepare()

/-- Brightness and colors, in complete macroblocks: prepare_planes(). Colors have half the
    size, except for JPEG files of high quality. -/
def planes (outW outH : α) : α := 3 * ((outW + 15) * (outH + 15))

namespace Plan
/-- The same for these sides of complete macroblocks: prepare_planes() -/
@[plan_entries] def planes (w h : α) : α := named "PLANES" (3 * (w * h))
@[plan_entries] def plane : α := named "PLANE" 300
@[plan_entries] def planeLines (w : α) : α := named "PLANE_LINES" (8 * (w + 7))
/-- Tables for so many times two new columns or rows: make_twos(), copy_twos() -/
@[plan_entries] def windows (all : α) : α := named "WINDOWS" (8 * all)
@[plan_entries] def twos (all each : α) : α := named "TWOS" (8 * (all * each))
@[plan_entries] def planeSums (w : α) : α := named "PLANE_SUMS" (16 * w + 150)
end Plan

/-- plane_new() for a component. The colors can have twice as many old rows for a new
    one, but only half as many new ones then. The tables of weights for single columns and rows
    are free again before the last ones come. -/
def planeTables (w h outW outH : α) : List (Blocks α) :=
  [⟨3, Plan.plane⟩, ⟨3, Plan.planeLines outW⟩,
   ⟨3, named "LANCZOS_PAIRS" (8 * ((outH + 3) * (6 * (h / outH) + 10)))⟩, -- make_twos() for rows
   ⟨3, Plan.windows ((outH + 7) / 2)⟩,
   ⟨3, named "TWOS" (2 * ((outH + 3) * (7 * (h / outH) + 11)))⟩,
   ⟨3, named "LANCZOS_PAIRS" (8 * ((outW + 3) * (6 * (w / outW) + 10)))⟩, -- make_twos() for columns
   ⟨3, Plan.windows ((outW + 7) / 2)⟩,
   ⟨3, named "TWOS" (2 * ((outW + 15) * (7 * (w / outW) + 11)))⟩,
   ⟨3, Plan.planeSums w⟩]

/-- jpeg-reader.c, with so many bytes for coefficients, and memory for scans that it keeps. For
    a lossy WebP or JPEG file, the result is in planes. For a WebP file these can become a
    frame at the end. -/
def readJpegWith (coefficients : α) (kept : List (Blocks α)) (n w h cutW cutH outW outH : α) : Stage α :=
  let s := larger w h
  ⟨[], [⟨[⟨1, n⟩, ⟨3, Plan.jpegReader⟩, ⟨1, Plan.jpegInput⟩] ++ profiles ++
      [⟨1, 6 * (w + 32)⟩, ⟨1, 4 * (w + 32)⟩] ++             -- wide and sums: start_pixels()
      resizer cutW cutH outW outH ++                              -- prepare()
      [⟨1, named "FRAME PLANES" (larger (frame outW outH) (planes outW outH))⟩], -- prepare() or prepare_planes()
    planeTables cutW cutH outW outH ++
      [⟨1, 32 * w⟩,                                         -- pixels: start_pixels()
       ⟨1, coefficients⟩,                                   -- choose_band() and allocate_rows()
       ⟨1, 384 * (s + 96) + 8 * ((s / 8 + 35) * (s / 8 + 97))⟩] ++ -- samples of all components: allocate_rows()
      kept⟩,
   ⟨[⟨1, frame outW outH⟩], []⟩]⟩                           -- planes_to_frame()

/-- Only large files with several scans have kept scans. Others can have up to 1256064 bytes
    in three blocks instead, see allocate_lanes(). -/
def readJpeg (n w h cutW cutH outW outH : α) : Stage α :=
  readJpegWith 4194304 [⟨1, 128 * 1800⟩, ⟨1, 128 * 3328⟩, ⟨1, 128 * 21504⟩] n w h cutW cutH outW outH -- start_kept()

/-- If there are more scans than it can keep, it keeps none, and all coefficients have to be
    there. These are those of the largest picture, for any sampling factors. -/
def readRareJpeg (n w h cutW cutH outW outH : α) : Stage α := readJpegWith 22400000 [] n w h cutW cutH outW outH

namespace Plan
@[plan_entries] def tiffJpeg : α := named "TIFF_JPEG" 4500
end Plan

/-- jpeg-reader.c for the rows of samples of a TIFF file: jpeg_samples_start(). There are up to
    five readers for one component each, or a single one for up to four together. -/
def jpegSamples (w : α) : List (Blocks α) :=
  [⟨5, Plan.tiffJpeg⟩, ⟨15, Plan.jpegReader⟩, ⟨5, Plan.jpegInput⟩,
   ⟨5, 1048576⟩, ⟨1, 272 * (w + 88)⟩,                       -- coefficients, at least those of a row of MCUs: allocate_rows()
   ⟨5, 18 * (w + 120)⟩, ⟨1, 264 * (w + 120)⟩,               -- samples: allocate_rows()
   ⟨1, 6 * (w + 32)⟩, ⟨1, 4 * (w + 32)⟩, ⟨1, 4 * w⟩,        -- wide, sums and pixels: start_samples()
   ⟨5, 32 * 1800⟩, ⟨5, 32 * 3328⟩, ⟨5, 32 * 21504⟩]         -- kept scans: start_kept()

/-- The pixels of a lossless WebP picture that later ones can copy, and some rows -/
def lastPixels (w h : α) : α := pick (w * h) (1064960 + 16 * w) (w * h) (1064960 + 16 * w)

/-- vp8l-reader.c and vp8l-picture.c. Up to three small pictures have a pixel for each tile of
    at least 4 × 4 pixels, and the table of colors has up to 256. -/
def lossless (w h : α) : List (Blocks α) :=
  [⟨2, Plan.vp8lReader⟩,
   ⟨3, (w + 3) * (h + 3) / 4 + 64⟩, ⟨1, 1100⟩,              -- read_small_picture()
   ⟨4, 10100⟩, ⟨5, 8196⟩, ⟨12, 4⟩,                          -- their codes, and all caches
   ⟨1, (w + 3) * (h + 3) / 2⟩, ⟨1, 1024⟩,                   -- keep_factors(), keep_table()
   ⟨1, 262144⟩, ⟨1, 524288⟩, ⟨1, 5700⟩, ⟨1, 4194304⟩,       -- all groups: read_groups(), reserve_tables()
   ⟨1, 4 * lastPixels w h + 64⟩,                            -- open_main_picture()
   ⟨1, 2 * w + 8⟩, ⟨1, 68 * w + 1300⟩]                      -- segments: start_loop(), and rows

namespace Plan
/-- alpha_open(), with this many rows of levels -/
@[plan_entries] def alpha : α := named "ALPHA" 100
@[plan_entries] def alphaLevels (rows w : α) : α := named "ALPHA_LEVELS" (rows * w)
/-- start_lossy() -/
@[plan_entries] def lossyRows (w : α) : α := named "LOSSY_ROWS" (100 * w)
/-- get_memory() in vp8/decoder.c, for so many macroblocks in a row: what is above, and the changes of a row -/
@[plan_entries] def lossyAbove (across : α) : α := named "LOSSY_ABOVE" (64 * across + 64)
@[plan_entries] def lossyChanges (across : α) : α := named "LOSSY_CHANGES" (816 * across + 8)
/-- Rows of macroblocks in all planes, and one more row -/
@[plan_entries] def lossyPlanes (rows stride : α) : α := named "LOSSY_PLANES" (24 * (rows * stride) + stride)
/-- For the levels -/
@[plan_entries] def lossyTables : α := named "LOSSY_TABLES" 362504
end Plan

/-- A lossy one. Its transparency can be coded like a lossless picture. The decoder keeps 6 rows of
    macroblocks. Only the first attempt can need more, which reads planes: webp_read_planes(). -/
def lossy (w : α) : List (Blocks α) :=
  [⟨1, Plan.alpha⟩, ⟨1, Plan.alphaLevels 41 w⟩, ⟨1, Plan.lossyRows w⟩, ⟨1, Plan.lossyAbove ((w + 15) / 16)⟩,
   ⟨1, Plan.lossyChanges ((w + 15) / 16)⟩, ⟨1, Plan.lossyTables⟩, ⟨1, Plan.lossyPlanes 6 (w + 142)⟩]

/-- read_webp(). This is also for an animated file with a single frame. -/
def readWebp (n w h cutW cutH outW outH : α) : Stage α :=
  ⟨[], [⟨[⟨1, n⟩] ++ profiles ++
      resizer cutW cutH outW outH ++ [⟨1, Plan.frame outW outH⟩], -- prepare()
    [⟨1, Plan.row w⟩] ++ lossless w h ++ lossy w⟩]⟩         -- read_part()

namespace Plan
@[plan_entries] def gif : α := named "GIF" 3300
@[plan_entries] def gifIndices (all : α) : α := named "GIF_INDICES" (all + 576)
/-- The canvas of any animation, with room for a vector behind it -/
@[plan_entries] def gifCanvas (all : α) : α := named "GIF_CANVAS" (4 * all + 32)
@[plan_entries] def gifLine (w : α) : α := named "GIF_LINE" (4 * w)
@[plan_entries] def gifMarks (w h : α) : α := named "GIF_MARKS" (2 * ((w + 15) / 16 * h) + 16)
/-- 16 rows of pixels: still_frame() -/
@[plan_entries] def gifRows (rows w : α) : α := named "GIF_ROWS" (4 * (rows * w))
end Plan

/-- What gif_new() needs: the reader, and a byte for each pixel of a frame, with more
    behind them for the longest string of the code -/
def openGif (w h : α) : List (Blocks α) := [⟨1, Plan.gif⟩, ⟨1, Plan.gifIndices (w * h)⟩]

/-- gif-reader.c. The pixels stay as they are in the file, with one byte for each. -/
def readGif (n w h cutW cutH outW outH : α) : Stage α :=
  ⟨[], [⟨[⟨1, n⟩] ++ openGif w h ++
      resizer cutW cutH outW outH ++ [⟨1, Plan.frame outW outH⟩], -- prepare()
    [⟨1, Plan.gifRows 16 w⟩]⟩]⟩

/-- read_bmp() -/
def readBmp (n w h cutW cutH outW outH : α) : Stage α :=
  ⟨[], [⟨[⟨1, n⟩, ⟨1, Plan.pixels w h⟩] ++
    resizer cutW cutH outW outH ++ [⟨1, Plan.frame outW outH⟩], []⟩]⟩ -- from_pixels()

/-- Pictures from the modules for AVIF and HEIC, see read_pixels(). A color profile comes behind the pixels, and
    take_colors() copies it. -/
def readPixels (w h cutW cutH outW outH : α) : Stage α :=
  ⟨[], [⟨[⟨1, 4 * (w * h) + num mostProfile⟩, ⟨1, Plan.profile⟩] ++ -- convert() in core.mjs
    resizer cutW cutH outW outH ++ [⟨1, Plan.frame outW outH⟩], []⟩]⟩ -- from_pixels()

/- There is no plan for SVG files. A file has up to 2 ^ 20 bytes, and 5 * 2 ^ 20 with the text
   of its entities (MOST_TEXT in native/svg/). A layer has up to 2 ^ 22 pixels with 4 bytes
   each (MOST_LAYER). But up to 64 elements can be inside of each other (MOST_DEPTH), and
   each one can need a layer. So these limits allow more than the whole memory. If a request
   fails, the conversion ends with status 413. -/

/- What tiff-reader.c needs besides the pixels of a TIFF file. The strips or tiles have
   w × h pixels. `depth` is how many bytes each pixel has there at most, with at least one
   for each sample. There can be five samples, which can have parts of their own. If the
   file has its bits in the other order, a copy of each part has them in the right one. -/

namespace Plan
/-- read_all_parts(): the Reader, and what turns samples into pixels -/
@[plan_entries] def tiffReader : α := named "TIFF_READER" 13000
@[plan_entries] def tiffRows : α := named "TIFF_ROWS" 1000
@[plan_entries] def tiffPixar : α := named "TIFF_PIXAR" 4096
/-- start_canvas(): so many pixels, and what the conversion can write behind them -/
@[plan_entries] def tiffPixels (pixels : α) : α := named "TIFF_PIXELS" (4 * pixels + 64)
/-- new_buffers() in tiff-rows.c, for rows with so many bytes, or samples if there are more of them -/
@[plan_entries] def tiffDecoded (row : α) : α := named "TIFF_DECODED" (65536 + larger row 65536 + 500)
@[plan_entries] def tiffLine (row : α) : α := named "TIFF_LINE" (5 * row + 500)
@[plan_entries] def tiffTurned (size : α) : α := named "TIFF_TURNED" (size + 400)
/-- start_memory() -/
@[plan_entries] def tiffJoined (row : α) : α := named "TIFF_JOINED" (2 * row + 64)
@[plan_entries] def tiffTiles (w : α) : α := named "TIFF_TILES" (4 * w + 64)
@[plan_entries] def tiffLog : α := named "TIFF_LOG" 40000
/-- tiff_fax_new() -/
@[plan_entries] def tiffFax : α := named "TIFF_FAX" 1200
@[plan_entries] def faxCodes : α := named "FAX_CODES" 40000
@[plan_entries] def faxPlaces (w : α) : α := named "FAX_PLACES" (8 * w + 40)
/-- tiff_lzw_new(): its output has all bytes of a part, or the strings of a full table, which can
    be anywhere in the last 8,390,656 bytes, and rows behind them. -/
@[plan_entries] def lzw : α := named "LZW" 100
@[plan_entries] def lzwStrings : α := named "LZW_STRINGS" 18000
@[plan_entries] def lzwOutput (all row : α) : α :=
  let some := all + 800
  let most := 8661792 + 2 * larger row 65536
  named "LZW_OUTPUT" (pick some most some most)
/-- A file from the strips or tiles of JPEG data, whose parts have so many bytes together -/
@[plan_entries] def tiffFile (parts : α) : α := named "TIFF_FILE" (parts + 134000)
/-- The pieces of old JPEG data can overlap, but they aren't larger than the largest file. -/
@[plan_entries] def tiffPieces : α := named "TIFF_PIECES" (num mostFile)
end Plan

/-- Rows before and after each step -/
def tiffLines (w depth : α) : List (Blocks α) :=
  [⟨5, Plan.tiffDecoded (depth * w)⟩] ++ several 4 "TIFF_LINE" (5 * (depth * w) + 2500) ++
  [⟨1, Plan.tiffJoined (depth * w)⟩, ⟨1, Plan.tiffTiles w⟩, ⟨1, Plan.tiffRows⟩, ⟨1, Plan.tiffPixar⟩]

def tiffCopy (n : α) : List (Blocks α) := several 4 "TIFF_TURNED" (n + 400)

/-- A file needs only one of these decoders. -/
def tiffDecoders (n w h depth : α) : List (List (Blocks α)) :=
  let s := larger w h
  [-- Deflate, fax data and logarithms. Others need less.
   tiffCopy n ++ [⟨10, named "TIFF_FAX ZLIB" 1200⟩, ⟨5, named "FAX_CODES TIFF_LOG" 40000⟩, ⟨5, Plan.faxPlaces w⟩],
   -- LZW
   tiffCopy n ++ [⟨1, Plan.lzw⟩, ⟨1, Plan.lzwStrings⟩, ⟨1, Plan.lzwOutput (depth * (w * h)) (depth * w)⟩],
   -- JPEG data by jpeg-reader.c: tiff_jpeg_part()
   [⟨2, Plan.tiffJpeg⟩, ⟨3, Plan.jpegReader⟩, ⟨1, Plan.tiffFile n⟩, ⟨1, named "JPEG_INPUT" 31000⟩, ⟨2, 4 * (w + 40)⟩, ⟨1, named "FRAME" (4 * (w * h))⟩, ⟨8, 0⟩, ⟨1, 4194304⟩,
     ⟨4, 96 * (s + 96) + 2 * ((s / 8 + 35) * (s / 8 + 97))⟩, ⟨128, 31000⟩],
   -- The same by rows: tiff_jpeg_start(). Old files are joined before, or it makes one from each tile.
   [⟨1, Plan.tiffFile n⟩] ++ jpegSamples w,
   -- WebP: read_webp_part()
   tiffCopy n ++ [⟨1, 4 * w + 5000⟩] ++ lossless w h ++ lossy w]

/-- LZW data where samples have their own parts, with a table and an output each -/
def tiffPlanes (n w h depth : α) : List (Blocks α) :=
  tiffCopy n ++ [⟨5, Plan.lzw⟩, ⟨5, Plan.lzwStrings⟩] ++ several 4 "LZW_OUTPUT" (depth * (w * h) + 4000)

/-- Strips whose rows go to the resizer, a few at a time -/
def readTiffRows (n w h cutW cutH outW outH depth : α) (decoder : List (Blocks α)) : Stage α :=
  ⟨[], [⟨[⟨1, n⟩] ++ profiles ++ [⟨2, Plan.tiffReader⟩] ++
      resizer cutW cutH outW outH ++ [⟨1, named "TIFF_PIXELS FRAME" (frame outW outH + 64)⟩, ⟨1, Plan.tiffPixels (8 * w)⟩], -- prepare()
    tiffLines w depth ++ decoder⟩]⟩

/-- For tiles and rare colors, all pixels decide how to resize them. Tiles can be wider
    than the picture. -/
def readTiffWhole (n w h cutW cutH outW outH partW depth : α) (decoder : List (Blocks α)) : Stage α :=
  ⟨[], [⟨[⟨1, n⟩] ++ profiles ++ [⟨2, Plan.tiffReader⟩, ⟨1, Plan.tiffPixels (w * h)⟩],
      tiffLines partW depth ++ decoder⟩,
    ⟨resizer cutW cutH outW outH ++ [⟨1, Plan.frame outW outH⟩], []⟩]⟩ -- from_pixels()

/-- The strips of JPEG data are joined to a file for jpeg-reader.c. If they are of the old
    kind, their pieces come from anywhere: tiff_join_old_jpeg(). -/
def readTiffJpeg (n w h cutW cutH outW outH : α) : Stage α :=
  ⟨[], ⟨[⟨1, n⟩, ⟨1, Plan.tiffFile (num mostFile)⟩], [⟨1, Plan.tiffPieces⟩]⟩ :: (readJpeg 0 w h cutW cutH outW outH).parts⟩

/-- apng_open(): the profile and its ZlibReader in png_read_profile(), the canvas,
    and what is below a frame that goes away -/
def apng (w h : α) : List (Blocks α) :=
  [⟨1, 2000⟩] ++ profiles ++ [⟨2, Plan.zlib⟩, ⟨1, Plan.pixels w h⟩, ⟨1, Plan.gifCanvas (w * h)⟩]

namespace Plan
/-- still_file() in apng.c, for a file with so many bytes -/
@[plan_entries] def stillFile (size : α) : α := named "STILL_FILE" (size + 1000)
end Plan

/-- A frame of an animated PNG file: a file for a still picture with the data of the
    frame, and its pixels. The promise of still_file() in apng.c bounds its size.
    The profile has already been read, even for gray pictures. -/
def pngFrame (n w h : α) : List (Blocks α) :=
  [⟨1, Plan.stillFile n⟩] ++ pngReader w 1 ++                -- decode_still()
  [pngRing w, ⟨1, 4 * (w * h) + 16⟩]

/-- An animated PNG file with a single frame: first_frame() in complete/codec.c -/
def readApng (n w h cutW cutH outW outH : α) : Stage α :=
  ⟨[], [⟨[⟨1, n⟩] ++ apng w h, pngFrame n w h⟩,
    ⟨resizer cutW cutH outW outH ++ [⟨1, Plan.frame outW outH⟩], []⟩]⟩

/- ---- Writing ---- -/

/-- What reading leaves: the frame, and a profile -/
def result (outW outH : α) : List (Blocks α) := [⟨1, frame outW outH + 64⟩, ⟨1, num mostProfile⟩]

/-- output.c adds pieces of up to this size: a Piece, and MOST_ADDED bytes for a whole segment
    of a JPEG file. Usually there are 65536 bytes behind it. webp.c compares this with the code. -/
def mostPiece := 20 + (2 + 65535)
def pieces (bytes : α) : List (Blocks α) := [⟨bytes / 65536 + 2, num mostPiece⟩]

/-- No WebP file that is written in the simple way is larger, nor any PNG file, both with a
    color profile. -/
def rawFile (outW outH : α) : α := 5 * (outW * outH) + 400000

/-- The largest JPEG file that the plan has room for -/
def mostJpegFile := 38000000

/-- vp8l_write_plain() has no memory of its own. add_rgb_profile() adds a piece. -/
def writeWebp (outW outH bytes : α) : Stage α :=
  ⟨result outW outH, [⟨pieces bytes ++ [⟨1, num mostProfile + 100⟩], []⟩]⟩

namespace Plan
/-- deflate_new(): the window and what the search found, the tables, literals and matches,
    the output, and the Deflater -/
@[plan_entries] def deflateWindow : α := named "DEFLATE_WINDOW" 131200
@[plan_entries] def deflateTables : α := named "DEFLATE_TABLES" 82000
@[plan_entries] def deflateBlock : α := named "DEFLATE_BLOCK" 67600
@[plan_entries] def deflateOutput : α := named "DEFLATE_OUTPUT" 17000
@[plan_entries] def deflater : α := named "DEFLATER" 5000
/-- png_write() -/
@[plan_entries] def pngPalette : α := named "PNG_PALETTE" 6200
@[plan_entries] def pngIndices : α := named "PNG_INDICES" 8300
/-- deflate_thoroughly(): the Paths and all five tables of make_paths() together -/
@[plan_entries] def paths : α := named "PATHS" 1272000
/-- new_writer() in jpeg-writer.c: the Writer, tokens, a list and the scans -/
@[plan_entries] def jpegWriter : α := named "JPEG_WRITER" 2200
@[plan_entries] def jpegTokens : α := named "JPEG_TOKENS" 9568
@[plan_entries] def jpegList : α := named "JPEG_LIST" 23000
@[plan_entries] def jpegScans : α := named "JPEG_SCANS" 21000
end Plan

def deflater : List (Blocks α) :=
  [⟨2, Plan.deflateWindow⟩, ⟨1, Plan.deflateTables⟩, ⟨2, Plan.deflateBlock⟩, ⟨1, Plan.deflateOutput⟩, ⟨1, Plan.deflater⟩]

/-- png_write() has a palette and a row of indices, too, and the Paths for a small result. -/
def writePng (outW outH bytes : α) : Stage α :=
  ⟨result outW outH, [⟨pieces bytes ++ [⟨1, Plan.pngPalette⟩, ⟨1, Plan.pngIndices⟩, ⟨1, Plan.paths⟩] ++ deflater, []⟩]⟩

/-- jpeg-writer.c has the levels of one row of MCUs. With colors at half the size, an MCU has
    16 pixels in each direction and 6 blocks. Otherwise it has 8 pixels and 3 blocks, so this
    is the most of both. -/
def rowOfBlocks (outW : α) : α := 3 * ((outW + 15) / 8)

/-- jpeg-writer.c in the careful attempt, which makes all tokens twice instead of keeping
    them. The picture is in pixels or in planes. A piece of the file can end with 300 unused
    bytes, and the five segments of a profile don't share theirs, see add_reversed(). -/
def writeJpeg (outW outH bytes : α) : Stage α :=
  ⟨[⟨1, larger (frame outW outH + 64) (planes outW outH)⟩, ⟨1, num mostProfile⟩],
   [⟨[⟨1, Plan.jpegWriter⟩,
      ⟨1, 16 * (outW + 15)⟩, ⟨2, 8 * (outW + 15)⟩,          -- strip: place_samples()
      ⟨1, 64 * (rowOfBlocks outW + 32)⟩,                    -- levels
      ⟨1, 128 * (rowOfBlocks outW + 32)⟩,                   -- large
      ⟨3, 8 * (rowOfBlocks outW + 1)⟩,                      -- masks
      ⟨1, 2 * (rowOfBlocks outW + 8)⟩,                      -- means
      ⟨1, Plan.jpegTokens⟩, ⟨1, Plan.jpegList⟩, ⟨1, Plan.jpegScans⟩,
      ⟨bytes / 65000 + 8, num mostPiece⟩], []⟩]⟩

/-- RGBA pixels or planes for another module: output_take() -/
def writePixels (outW outH : α) : Stage α :=
  ⟨[⟨1, larger (frame outW outH + 64) (planes outW outH)⟩, ⟨1, num mostProfile⟩], [⟨[⟨1, 100⟩], []⟩]⟩

/- ---- Animations ---- -/

/-- movie_new() in webp.c: a Movie, with 16 bytes for each frame that an animation may have -/
@[plan_entries] def Plan.movie : α := named "MOVIE" 35000
/-- vp8l_new(), or png_movie_new(), which needs less -/
@[plan_entries] def Plan.vp8l : α := named "VP8L" 26000

/-- movie_new() and begin() in webp.c: the Movie, copies of recent pictures if they are
    small, the state of the lossless encoder, and one place for the whole output. -/
def movie (outW outH : α) : List (Blocks α) :=
  [⟨1, Plan.frame outW outH⟩, ⟨1, Plan.movie⟩, ⟨1, pick (frame outW outH) 131072 131072 0⟩,
   ⟨1, Plan.vp8l⟩, ⟨1, num mostMovie + 88⟩, ⟨1, num mostPiece⟩]

/-- gif_new() and gif_reserve(): the canvas and a row of it, a bit for each of its pixels,
    and a copy of the canvas -/
def gif (w h : α) : List (Blocks α) :=
  openGif w h ++ [⟨2, Plan.gifCanvas (w * h)⟩, ⟨1, Plan.gifLine w⟩, ⟨1, Plan.gifMarks w h⟩]

/-- Either movie_remember() has a copy of the last canvas for a while, or png_movie_add() its
    tables. -/
def eachFrame (outW outH : α) : List (Blocks α) := [⟨1, frame outW outH⟩] ++ deflater

/-- convert_gif(). shrink_new() has marks for the new pixels. The last canvas stays for the
    lossless encoder. -/
def gifMovie (n w h cutW cutH outW outH : α) : Stage α :=
  ⟨[], [⟨[⟨1, n⟩] ++ gif w h ++ areas cutW cutH outW outH ++
    [⟨1, Plan.marks outW outH⟩] ++ movie outW outH ++ eachFrame outW outH, []⟩]⟩

/-- webp_open(): the profile and the canvas -/
def webp (w h : α) : List (Blocks α) :=
  [⟨1, Plan.profile⟩, ⟨1, Plan.gifCanvas (w * h)⟩]

/-- prepare_marks() has marks for the pixels of the canvas, and shrink_new() for the new ones. -/
def changes (w h outW outH : α) : List (Blocks α) := [⟨1, Plan.gifMarks w h⟩, ⟨1, Plan.marks outW outH⟩]

/-- all_frames() in complete/codec.c: a frame is read, and then it is written. -/
def webpMovie (n w h cutW cutH outW outH : α) : Stage α :=
  ⟨[], [⟨[⟨1, n⟩] ++ webp w h ++ changes w h outW outH ++ areas cutW cutH outW outH ++ movie outW outH, lossless w h ++ lossy w⟩,
    ⟨[], eachFrame outW outH⟩]⟩

def apngMovie (n w h cutW cutH outW outH : α) : Stage α :=
  ⟨[], [⟨[⟨1, n⟩] ++ apng w h ++ changes w h outW outH ++ areas cutW cutH outW outH ++ movie outW outH, pngFrame n w h⟩,
    ⟨[], eachFrame outW outH⟩]⟩

/-- animation() in core.mjs, with frames from the module for AVIF. The block for them has the color profile first. -/
def pixelMovie (w h cutW cutH outW outH : α) : Stage α :=
  ⟨[], [⟨[⟨1, 100000⟩, ⟨1, Plan.sequence⟩, ⟨1, Plan.profile⟩] ++ areas cutW cutH outW outH ++ movie outW outH ++ [⟨1, 4 * (w * h) + num mostProfile⟩], []⟩,
    ⟨[], eachFrame outW outH⟩]⟩

/-- gif_open(), for the writer of AVIF files in another module. shrink_new() makes the frames of GIF files smaller where they are drawn. If the canvas and its copy go on with
    colors, use_words() needs both a second time. -/
def gifPictures (n w h cutW cutH outW outH : α) : Stage α :=
  ⟨[], [⟨[⟨1, n + 48⟩, ⟨1, Plan.sequence⟩] ++ gif w h ++ [⟨2, Plan.gifCanvas (w * h)⟩] ++ areas cutW cutH outW outH ++ [⟨1, Plan.marks outW outH⟩, ⟨1, Plan.frame outW outH⟩], []⟩]⟩

/-- movie_open(): the same as for a movie that this module writes, but with a single frame of the result -/
def webpPictures (n w h cutW cutH outW outH : α) : Stage α :=
  ⟨[], [⟨[⟨1, n + 48⟩, ⟨1, Plan.sequence⟩] ++ webp w h ++ changes w h outW outH ++ areas cutW cutH outW outH ++ [⟨1, Plan.frame outW outH⟩], lossless w h ++ lossy w⟩]⟩

def apngPictures (n w h cutW cutH outW outH : α) : Stage α :=
  ⟨[], [⟨[⟨1, n + 48⟩, ⟨1, Plan.sequence⟩] ++ apng w h ++ changes w h outW outH ++ areas cutW cutH outW outH ++ [⟨1, Plan.frame outW outH⟩], pngFrame n w h⟩]⟩

end

end Kotsubu.Rules
