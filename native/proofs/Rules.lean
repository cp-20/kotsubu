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

/-- A row of the table in docs/api.md: the most pixels up to which a file of this kind
    always has enough memory, and the most that are accepted. In between, a conversion
    can end with status 413. -/
structure Limit where
  kind : String
  always : Nat
  accepted : Nat

namespace Limit
def jpeg : Limit := ⟨"JPEG", mostJpegPixels, mostJpegPixels⟩
def rareJpeg : Limit := ⟨"JPEG of a rare kind", mostRarePixels, mostJpegPixels⟩
def png : Limit := ⟨"PNG", mostPixels, mostPngPixels⟩
def still : Limit := ⟨"WebP and GIF with a single frame", mostPixels, mostPixels⟩
def gif : Limit := ⟨"Animated GIF", mostRarePixels, mostPixels⟩
def webp : Limit := ⟨"Animated WebP", mostRarePixels, mostCanvas⟩
def apng : Limit := ⟨"APNG", mostRarePixels, mostRarePixels⟩
def tiff : Limit := ⟨"TIFF", mostRarePixels, mostTiffPixels⟩
def bmp : Limit := ⟨"BMP", mostTiffPixels, mostTiffPixels⟩
end Limit

def limits : List Limit :=
  [.jpeg, .rareJpeg, .png, .still, .gif, .webp, .apng, .tiff, .bmp]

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

/- A plan lists the blocks that the code requests, for a file of n bytes, a picture of
   w × h pixels, and a result of outW × outH pixels, both before any rotation.
   Claims.lean says what follows from it. The comments name the function that
   requests each block. native/test/memory.mjs compares the plans with the requests
   of real conversions.

   The plans are for the careful attempt: if a conversion fails because the memory
   ran out, it starts again in a new instance, with the ways that need the least
   memory. -/

/-- The most memory that a module can have, and an address behind its data and its
    stack -/
def memory := 64 * 2 ^ 20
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

/- ---- Resizers ---- -/

def frame (outW outH : α) : α := 4 * (outW * outH)

/-- resize_new() for a still picture. A new column or row has at most three pairs of
    weights for each old one that it covers, and four more. -/
def resizer (w h outW outH : α) : List (Blocks α) :=
  [⟨1, 300⟩,                                                -- the Filter
   ⟨1, 4 * (outW + 3)⟩,                                     -- line
   ⟨1, 8 * ((outW + 3) * (3 * (w / outW) + 4))⟩,            -- columns
   ⟨1, 8 * ((outH + 3) * (3 * (h / outH) + 4))⟩,            -- rows
   ⟨1, 8 * (w + 5)⟩,                                        -- wide, or sums, or held
   ⟨1, 40 * ((outW + 3) * (3 * (h / outH) + 4))⟩]           -- kept

/-- resize_new() and shrink_new() for animations. They take the average of areas. -/
def areas (w h outW outH : α) : List (Blocks α) :=
  [⟨1, 300⟩,                                                -- the Filter or Shrink
   ⟨1, 4 * (outW + 3)⟩,                                     -- line
   ⟨1, 8 * ((outW + 3) * (w / outW + 2))⟩,                  -- columns
   ⟨1, 8 * ((outH + 3) * (h / outH + 2))⟩,                  -- rows
   ⟨1, 8 * (w + 8)⟩]                                        -- sums

/- ---- Reading ---- -/

/-- save_profile() copies a profile that was joined or decompressed before. -/
def profiles : List (Blocks α) := [⟨2, num mostProfile + 400⟩]

/-- The structures of png-reader.c and zlib-reader.c, and what zlib_read() has written.
    The first ZlibReader is for the profile. -/
def pngReader (w : α) : List (Blocks α) :=
  [⟨1, 1500⟩,                                               -- png_reader_new()
   ⟨2, 12000⟩,                                              -- zlib_new()
   ⟨1, 65536 + larger (8 * w + 1) 32768 + 400⟩,             -- window: begin()
   ⟨1, 4 * w + 16⟩,                                         -- zeros
   ⟨2, 8 * w + 32⟩]                                         -- lines

/-- png-reader.c. Small pictures stay as a whole for a while, others go to the resizer in
    groups of eight rows. Without a resizer, these rows become the frame. -/
def readPng (n w h outW outH : α) : Stage α :=
  ⟨[], [⟨[⟨1, n⟩] ++ profiles ++ pngReader w ++             -- the file: convert() in core.mjs
      [⟨1, 4 * (512 * 512) + 16⟩] ++                        -- scratch: begin()
      resizer w h outW outH ++ [⟨1, frame outW outH + 16⟩], -- prepare()
    [⟨1, 8 * (4 * w + 16)⟩]⟩]⟩                              -- scratch: begin()

/-- What png-reader.c leaves to libpng, see read_png() in codecs.c: two rows with up to 8
    bytes for each pixel, the state of zlib-ng, and tables for the gamma value -/
def libpng (w : α) : List (Blocks α) :=
  [⟨3, 1000⟩, ⟨2, 8 * w + 100⟩, ⟨1, 43000⟩, ⟨260, 1024⟩]

/-- The most bytes of a profile, whose size is only checked after libpng has read it -/
def mostRareProfile := 2 ^ 20

/-- An interlaced file is read several times if its rows need more memory than this. -/
def bandBytes := 8 * 2 ^ 20

def readRarePng (n w h outW outH : α) : Stage α :=
  ⟨[], [⟨[⟨1, n⟩, ⟨1, 1500⟩] ++ profiles ++ libpng w ++ [⟨1, num mostRareProfile⟩] ++
      resizer w h outW outH ++ [⟨1, frame outW outH⟩],      -- prepare()
    libpng w ++ [⟨1, num mostRareProfile⟩, ⟨1, num bandBytes⟩]⟩]⟩ -- scratch: read_png()

/-- Brightness and colors, in complete macroblocks: prepare_planes() -/
def planes (outW outH : α) : α := 3 * ((outW + 15) * (outH + 15)) / 2

/-- plane_new() for a component. The colors can have twice as many old rows for a new
    one. -/
def planeTables (w h outW outH : α) : List (Blocks α) :=
  [⟨3, 300⟩,                                                -- the Plane
   ⟨3, 8 * (outW + 7)⟩,                                     -- lines
   ⟨3, 8 * ((outH + 3) * (6 * (h / outH) + 10))⟩,           -- rows
   ⟨3, 8 * ((outW + 3) * (6 * (w / outW) + 10))⟩,           -- table: prepare_columns()
   ⟨3, 4 * (outW + 7)⟩,                                     -- offsets
   ⟨3, 4 * ((outW + 7) * (6 * (w / outW) + 14))⟩,           -- weights
   ⟨3, 4 * w + 100⟩]                                        -- sums

/-- jpeg-reader.c. For a lossy WebP file, the result is in planes, which become a frame at
    the end. -/
def readJpeg (n w h outW outH : α) : Stage α :=
  let s := larger w h
  ⟨[], [⟨[⟨1, n⟩, ⟨1, 31000⟩] ++ profiles ++                -- jpeg_reader_new()
      [⟨1, 4 * (w + 40)⟩, ⟨1, 4 * (w + 40)⟩] ++             -- wide and sums: start_pixels()
      resizer w h outW outH ++                              -- prepare()
      [⟨1, larger (frame outW outH) (planes outW outH)⟩],   -- prepare() or prepare_planes()
    planeTables w h outW outH ++
      [⟨1, 32 * (w + 8)⟩,                                   -- pixels: start_pixels()
       ⟨8, 0⟩, ⟨1, 4194304⟩,                                -- coefficients and found of all components: start()
       ⟨4, 96 * (s + 96) + 2 * ((s / 8 + 35) * (s / 8 + 97))⟩, -- samples: start()
       ⟨128, 31000⟩]⟩,                                      -- one for each scan: copy_reader()
   ⟨[⟨1, frame outW outH⟩], []⟩]⟩                           -- planes_to_frame()

/-- libjpeg-turbo, for the kinds that jpeg-reader.c doesn't know. If there are several
    scans, it has all coefficients: up to four components with 2 bytes for each sample. -/
def libjpeg (w h : α) : List (Blocks α) :=
  [⟨20, 17000⟩, ⟨20, 34 * w + 1000⟩, ⟨4, 2 * ((w + 32) * (h + 32))⟩]

def readRareJpeg (n w h outW outH : α) : Stage α :=
  ⟨[], [⟨[⟨1, n⟩, ⟨1, 31000⟩] ++ profiles ++ libjpeg w h ++
      resizer w h outW outH ++ [⟨1, frame outW outH⟩],      -- prepare()
    [⟨1, 12 * w⟩]⟩]⟩                                        -- scratch: jpeg_allocate()

/-- A lossless picture in a WebP file, by libwebp with webp-rows.patch -/
def lossless (w h : α) : List (Blocks α) :=
  [⟨1, 500⟩,                                                -- VP8LNew()
   ⟨3, (w + 3) * (h + 3) / 4 + 8⟩,                          -- pictures for the predictors, the colors and the groups
   ⟨4, 60000⟩, ⟨20, 5000⟩,                                  -- their codes, and the color table
   ⟨3, 262144⟩, ⟨1, 10000⟩,                                 -- mapping, starts, places and slots: FindGroups()
   ⟨700, 0⟩, ⟨1, 4194304⟩,                                  -- the codes of all groups: ReadHuffmanCodesHelper()
   ⟨1, 8192⟩, ⟨1, 10000⟩,                                   -- the color cache, and the lengths of codes
   ⟨1, 4 * pick (w * h) 2101248 (w * h) 2101248 + 68 * w⟩]  -- pixels: AllocateInternalBuffers32b()

/-- A lossy one. Its transparency can be coded like a lossless picture. -/
def lossy (w : α) : List (Blocks α) :=
  [⟨1, 2500⟩, ⟨1, 25 * w⟩, ⟨1, 100 * w⟩,                    -- VP8New(), levels and rows: read_lossy()
   ⟨1, 2 * w + 100⟩, ⟨1, 130 * w + 5000⟩]                   -- AllocateMemory() in frame_dec.c

/-- An animated file can have a single frame, for which libwebp has some more blocks. -/
def readWebp (n w h outW outH : α) : Stage α :=
  ⟨[], [⟨[⟨1, n⟩, ⟨10, 100⟩] ++ profiles ++                 -- WebPDemux()
      resizer w h outW outH ++ [⟨1, frame outW outH⟩],      -- prepare()
    [⟨1, 4 * w⟩] ++ lossless w h ++ lossy w⟩]⟩              -- row: read_part()

/-- gif-reader.c. Large ones stay as they are in the file, with one byte for each
    pixel. -/
def readGif (n w h outW outH : α) : Stage α :=
  ⟨[], [⟨[⟨1, n⟩, ⟨1, 1500⟩,                                -- gif_new()
      ⟨1, pick (w * h) 1048576 (4 * (w * h) + 16) 0⟩,       -- canvas: gif_read()
      ⟨1, pick (w * h) 1048576 (4 * (w * h)) (w * h)⟩] ++   -- pixels: reserve_pixels()
      resizer w h outW outH ++ [⟨1, frame outW outH⟩],      -- prepare()
    [⟨1, 4 * w⟩]⟩]⟩                                         -- scratch: still_frame()

/-- read_bmp() -/
def readBmp (n w h outW outH : α) : Stage α :=
  ⟨[], [⟨[⟨1, n⟩, ⟨1, 4 * (w * h)⟩] ++                      -- scratch
    resizer w h outW outH ++ [⟨1, frame outW outH⟩], []⟩]⟩  -- from_pixels()

/-- Pictures from the modules for AVIF and HEIC, see convert_pixels() -/
def readPixels (w h outW outH : α) : Stage α :=
  ⟨[], [⟨[⟨1, 4 * (w * h)⟩] ++                              -- convert() in core.mjs
    resizer w h outW outH ++ [⟨1, frame outW outH⟩], []⟩]⟩  -- from_pixels()

/-- libtiff has some structures of its own, the places and sizes of up to 65,536 strips
    or tiles, and the tags that known_tags() leaves in the file. -/
def libtiff : List (Blocks α) :=
  [⟨200, 1000⟩, ⟨4, 524300⟩, ⟨6, num mostProfile + 100⟩]

/- What decoders of libtiff have for a strip or tile of w × h pixels, which have at most
   four samples. A file needs only one of them. If the file has its bits in the other
   order, libtiff turns them in a copy of the strip. The strips don't share their data, so
   the copies aren't larger than the file. There is no room for that with WebP data. -/

/-- Also LZW, and those which need less -/
def deflate (n : α) : List (Blocks α) := [⟨200, 1100⟩, ⟨1, n⟩, ⟨1, 43000⟩, ⟨3, 62000⟩]
def pixarLog (n w h : α) : List (Blocks α) := deflate n ++ [⟨1, 8 * (w * h) + 16⟩, ⟨6, 56000⟩]
def logLuv (n w h : α) : List (Blocks α) := deflate n ++ [⟨1, 4 * (w * h)⟩]
def tiffWebp (n w h : α) : List (Blocks α) :=
  [⟨1, n + 5000⟩, ⟨1, w * h⟩, ⟨4, 1000⟩] ++ lossless w h ++ lossy w

/-- complete/tiff.c reads common strips row by row. libtiff's decoder for WebP has all of
    their pixels nevertheless. -/
def tiffRows (n w h : α) : List (List (Blocks α)) :=
  [deflate n, libjpeg w h, pixarLog n w h, ⟨1, 4 * (w * h)⟩ :: tiffWebp n w h]

def readTiffRows (n w h outW outH : α) (decoder : List (Blocks α)) : Stage α :=
  ⟨[], [⟨[⟨1, n⟩] ++ libtiff ++ profiles ++                 -- TIFFClientOpenExt()
    resizer w h outW outH ++ [⟨1, frame outW outH⟩] ++      -- prepare()
    [⟨1, 20 * w⟩] ++ decoder, []⟩]⟩                         -- scratch: scanlines()

/-- Tiles, other colors and planes: libtiff has the pixels of a strip or tile, with up to 2
    bytes for each sample, and complete/tiff.c those of the whole picture. -/
def tiffStrips (n w h : α) : List (List (Blocks α)) :=
  [⟨1, 8 * (w * h)⟩ :: deflate n, ⟨1, 4 * (w * h)⟩ :: libjpeg w h, ⟨1, 8 * (w * h)⟩ :: pixarLog n w h,
    ⟨1, 4 * (w * h)⟩ :: logLuv n w h, ⟨1, 4 * (w * h)⟩ :: tiffWebp n w h]

def readTiffStrips (n w h outW outH : α) (decoder : List (Blocks α)) : Stage α :=
  ⟨[], [⟨[⟨1, n⟩] ++ libtiff ++ profiles ++                 -- TIFFClientOpenExt()
      [⟨4, 262144⟩, ⟨1, 4 * (w * h)⟩],                      -- TIFFRGBAImageBegin(), and scratch: first_page()
    decoder⟩,                                               -- TIFFRGBAImageGet()
   ⟨resizer w h outW outH ++ [⟨1, frame outW outH⟩], []⟩]⟩  -- from_pixels()

/-- apng_open(): the profile, which the reader for still pictures finds in a file with one
    pixel, the canvas, and what is below a frame that goes away -/
def apng (w h : α) : List (Blocks α) :=
  [⟨1, 2000⟩] ++ profiles ++ pngReader 1 ++ [⟨2, 4 * (w * h)⟩]

/-- The readers for a frame of an animated PNG file, which needs only one of them -/
def pngReaders (w : α) : List (List (Blocks α)) := [pngReader w, libpng w]

/-- A frame of an animated PNG file: a file for a still picture with the data of the frame
    and without the profile, and its pixels -/
def pngFrame (n w h : α) (reader : List (Blocks α)) : List (Blocks α) :=
  [⟨1, n + 1000⟩] ++ reader ++ [⟨1, 4 * (w * h) + 16⟩]      -- still_file() and decode_still()

/-- An animated PNG file with a single frame: only_frame() in complete/codec.c -/
def readApng (n w h outW outH : α) (reader : List (Blocks α)) : Stage α :=
  ⟨[], [⟨[⟨1, n⟩] ++ apng w h, pngFrame n w h reader⟩,
    ⟨resizer w h outW outH ++ [⟨1, frame outW outH⟩], []⟩]⟩

/- ---- Writing ---- -/

/-- What reading leaves: the frame, and a profile -/
def result (outW outH : α) : List (Blocks α) := [⟨1, frame outW outH + 16⟩, ⟨1, num mostProfile⟩]

/-- output.c adds pieces of this size. -/
def pieces (bytes : α) : List (Blocks α) := [⟨bytes / 65536 + 2, 65556⟩]

/-- No WebP file that is written in the simple way is larger, nor any PNG file. -/
def rawFile (outW outH : α) : α := 5 * (outW * outH) + 100000

/-- The largest JPEG file that the plan has room for -/
def mostJpegFile := 25000000

/-- vp8l_write_plain() has no memory of its own. add_rgb_profile() adds a piece. -/
def writeWebp (outW outH bytes : α) : Stage α :=
  ⟨result outW outH, [⟨pieces bytes ++ [⟨1, num mostProfile + 100⟩], []⟩]⟩

/-- zlib-ng and libpng, with some rows for its filters, and two copies of the profile -/
def writePng (outW outH bytes : α) : Stage α :=
  ⟨result outW outH, [⟨pieces bytes ++
    [⟨4, 9000⟩, ⟨6, 4 * outW + 100⟩, ⟨1, 350300⟩, ⟨2, num mostProfile + 100⟩], []⟩]⟩

/-- write_jpeg(): some rows of coefficients, a row of pixels, and what libjpeg has -/
def writeJpeg (outW outH unit bytes : α) : Stage α :=
  ⟨result outW outH, [⟨[⟨extraRows outW outH unit, coefficientRow outW unit⟩, -- place_blocks()
    ⟨1, 3 * outW⟩, ⟨12, 17000⟩, ⟨8, 9 * outW + 1000⟩] ++ pieces bytes, []⟩]⟩

/-- RGBA pixels for another module: output_take() -/
def writePixels (outW outH : α) : Stage α := ⟨result outW outH, [⟨[⟨1, 100⟩], []⟩]⟩

/- ---- Animations ---- -/

/-- movie_new() and begin() in webp.c: the Movie, copies of recent pictures if they are
    small, the state of the lossless encoder, and one place for the whole output, whose
    limit is OUTPUT_LIMIT -/
def movie (outW outH : α) : List (Blocks α) :=
  [⟨1, frame outW outH⟩, ⟨1, 18000⟩, ⟨1, pick (frame outW outH) 131072 131072 0⟩,
   ⟨1, 26000⟩, ⟨1, 12583000⟩, ⟨1, 65556⟩]

/-- gif_new() and gif_reserve(): the canvas, a copy of it, and the pixels of a frame -/
def gif (w h : α) : List (Blocks α) :=
  [⟨2, 1500⟩, ⟨1, 4 * (w * h) + 16⟩, ⟨1, 4 * (w * h)⟩,
   ⟨1, pick (w * h) 1048576 (4 * (w * h)) (larger 4194304 (w * h))⟩]

/-- convert_gif(). The last canvas stays for the lossless encoder. -/
def gifMovie (n w h outW outH : α) : Stage α :=
  ⟨[], [⟨[⟨1, n⟩] ++ gif w h ++ areas w h outW outH ++ movie outW outH ++ [⟨1, frame outW outH⟩], []⟩]⟩

/-- webp_open(): WebPDemux() has a block for each frame. -/
def webp (w h : α) : List (Blocks α) :=
  [⟨1010, 100⟩, ⟨1, num mostProfile⟩, ⟨1, 4 * (w * h)⟩]

/-- all_frames() in complete/codec.c: a frame is read, and then the encoder has a copy of
    the last canvas for a while. -/
def webpMovie (n w h outW outH : α) : Stage α :=
  ⟨[], [⟨[⟨1, n⟩] ++ webp w h ++ areas w h outW outH ++ movie outW outH, lossless w h ++ lossy w⟩,
    ⟨[], [⟨1, frame outW outH⟩]⟩]⟩

def apngMovie (n w h outW outH : α) (reader : List (Blocks α)) : Stage α :=
  ⟨[], [⟨[⟨1, n⟩] ++ apng w h ++ areas w h outW outH ++ movie outW outH, pngFrame n w h reader⟩,
    ⟨[], [⟨1, frame outW outH⟩]⟩]⟩

/-- animation() in core.mjs, with frames from the module for AVIF -/
def pixelMovie (w h outW outH : α) : Stage α :=
  ⟨[], [⟨[⟨1, 100000⟩] ++ areas w h outW outH ++ movie outW outH ++ [⟨1, 4 * (w * h)⟩], []⟩,
    ⟨[], [⟨1, frame outW outH⟩]⟩]⟩

/-- For writers in other modules, nativeMovie() in sequence.mjs converts a copy of each
    canvas to pixels of the result, and these to a PNG file. -/
def eachPicture (w h outW outH : α) : List (Part α) :=
  [⟨[], [⟨1, 4 * (w * h)⟩] ++ resizer w h outW outH ++ [⟨1, frame outW outH⟩, ⟨1, 100⟩]⟩,
   ⟨[], [⟨1, frame outW outH⟩, ⟨4, 9000⟩, ⟨6, 4 * outW + 100⟩, ⟨1, 350300⟩] ++ pieces (rawFile outW outH)⟩]

def gifPictures (n w h outW outH : α) : Stage α :=
  ⟨[], ⟨[⟨1, n + 32⟩] ++ gif w h, []⟩ :: eachPicture w h outW outH⟩

def webpPictures (n w h outW outH : α) : Stage α :=
  ⟨[], ⟨[⟨1, n + 32⟩, ⟨1, 200⟩] ++ webp w h, lossless w h ++ lossy w⟩ :: eachPicture w h outW outH⟩

def apngPictures (n w h outW outH : α) (reader : List (Blocks α)) : Stage α :=
  ⟨[], ⟨[⟨1, n + 32⟩, ⟨1, 200⟩] ++ apng w h, pngFrame n w h reader⟩ :: eachPicture w h outW outH⟩

end

end Kotsubu.Rules
