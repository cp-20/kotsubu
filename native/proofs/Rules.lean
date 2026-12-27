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

/-- PNG and TIFF files may have more pixels if both sides and the result are small. -/
def mostPngPixels := 16 * 2 ^ 20
/-- BMP files and some TIFF files are in memory as a whole, and so is the canvas of a WebP
    animation. -/
def mostWholePixels := 4 * 2 ^ 20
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
def rareJpeg : Limit := ⟨"JPEG with more than 128 scans", mostRarePixels, mostJpegPixels⟩
def png : Limit := ⟨"PNG", mostPixels, mostPngPixels⟩
def still : Limit := ⟨"WebP and GIF with a single frame", mostPixels, mostPixels⟩
def gif : Limit := ⟨"Animated GIF", mostRarePixels, mostPixels⟩
def webp : Limit := ⟨"Animated WebP", mostRarePixels, mostCanvas⟩
def apng : Limit := ⟨"APNG", mostRarePixels, mostRarePixels⟩
def tiff : Limit := ⟨"TIFF", mostRarePixels, mostPngPixels⟩
def bmp : Limit := ⟨"BMP", mostWholePixels, mostWholePixels⟩
end Limit

def limits : List Limit :=
  [.jpeg, .rareJpeg, .png, .still, .gif, .webp, .apng, .tiff, .bmp]

section
variable {α : Type} [Add α] [Sub α] [Mul α] [Div α] [Number α]

instance (priority := low) (n : Nat) : OfNat α n := ⟨num n⟩

/- ---- Sizes ---- -/

def acceptable (w h pixels : α) : α :=
  all [(1, w), (w, 8192), (1, h), (h, 8192), (w * h, pixels)]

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

/- ---- The largest file ---- -/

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
   w × h pixels, and a result of outW × outH pixels, both before any rotation.
   Claims.lean says what follows from it. The comments name the function that
   requests each block. native/test/memory.mjs compares the plans with the requests
   of real conversions.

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

/- ---- Resizers ---- -/

def frame (outW outH : α) : α := 4 * (outW * outH)

/-- resize_new() for a still picture. A new column or row has at most three pairs of
    weights for each old one that it covers, and four more. -/
def resizer (w h outW outH : α) : List (Blocks α) :=
  [⟨2, 300⟩,                                                -- the Filter and the Strips
   ⟨1, 4 * (outW + 15)⟩,                                    -- line
   ⟨1, 8 * ((outW + 3) * (3 * (w / outW) + 4))⟩,            -- columns
   ⟨1, 8 * ((outH + 3) * (3 * (h / outH) + 4))⟩,            -- rows
   ⟨1, 16 * ((outW + 15) * (3 * (h / outH) + 16))⟩,         -- values: up to 512 bytes for a group
   ⟨1, (outW + 15) * (3 * (h / outH) + 16) / 4⟩,            -- begin
   ⟨1, outW + 15⟩,                                          -- strip
   ⟨1, 12 * (h / outH) + 18⟩,                               -- partial
   ⟨1, 24 * (h / outH) + 128⟩,                              -- lanes
   ⟨1, 4 * w⟩,                                              -- last
   ⟨1, 16 * w⟩,                                             -- held
   ⟨1, w + 15⟩,                                             -- differ
   ⟨1, 12 * (w + 3)⟩,                                       -- packed
   ⟨1, 32 * (w + 3)⟩]                                       -- wide, or sums

/-- resize_new() and shrink_new() for animations. They take the average of areas. -/
def areas (w h outW outH : α) : List (Blocks α) :=
  [⟨1, 300⟩,                                                -- the Filter or Shrink
   ⟨1, 4 * (outW + 15)⟩,                                    -- line
   ⟨1, 8 * ((outW + 3) * (w / outW + 2))⟩,                  -- columns
   ⟨1, 8 * ((outH + 3) * (h / outH + 2))⟩,                  -- rows
   ⟨1, 8 * (w + 2 * (w / outW) + 8)⟩]                       -- sums

/- ---- Reading ---- -/

/-- save_profile() copies a profile that was joined or decompressed before. -/
def profiles : List (Blocks α) := [⟨2, num mostProfile + 400⟩]

/-- The structures of png-reader.c and zlib-reader.c, and what zlib_read() has written.
    Each stream (the pixels and, for a still picture, the profile) has a ZlibReader and
    a second block for the end of the last piece of the file. -/
def pngReader (w streams : α) : List (Blocks α) :=
  [⟨1, 1500⟩,                                               -- png_reader_new()
   ⟨2 * streams, 800⟩,                                      -- zlib_new()
   ⟨1, 65536 + larger (8 * w + 1) 32768 + 400⟩,             -- window: start_rows()
   ⟨1, 4 * w + 16⟩,                                         -- zeros
   ⟨1, 2 * (8 * w + 17)⟩]                                   -- lines

/-- png-reader.c. Small pictures stay as a whole for a while. Others go to the resizer in
    groups of eight rows, which never need more than that. Without a resizer, the pixels
    become the frame. -/
def readPng (n w h outW outH : α) : Stage α :=
  ⟨[], [⟨[⟨1, n⟩] ++ profiles ++ pngReader w 2 ++           -- the file: convert() in core.mjs
      [⟨1, 4 * (512 * 512) + 16⟩] ++                        -- pixels: start_rows()
      resizer w h outW outH ++ [⟨1, frame outW outH + 16⟩], []⟩]⟩ -- prepare()

/-- The ring of an interlaced picture, whose rows go on to a canvas: start_rows() -/
def pngRing (w : α) : Blocks α := ⟨1, 8 * (4 * w + 16)⟩

/-- An interlaced PNG file. If there is a resizer, only the even rows have to wait on the
    canvas. Small pictures and those without a resizer have all rows there. -/
def readInterlacedPng (n w h outW outH : α) : Stage α :=
  ⟨[], [⟨[⟨1, n⟩] ++ profiles ++ pngReader w 2 ++
      [pngRing w, ⟨1, larger (4 * w * ((h + 1) / 2)) (4 * (512 * 512)) + 16⟩] ++ -- canvas: start_rows()
      resizer w h outW outH ++ [⟨1, frame outW outH + 16⟩], []⟩]⟩ -- prepare()

/-- Brightness and colors, in complete macroblocks: prepare_planes(). Colors have half the
    size, except for JPEG files of high quality. -/
def planes (outW outH : α) : α := 3 * ((outW + 15) * (outH + 15))

/-- plane_new() for a component. The colors can have twice as many old rows for a new
    one. Two new ones, which have a table together, need the old ones of 7 instead of 6. -/
def planeTables (w h outW outH : α) : List (Blocks α) :=
  [⟨3, 300⟩,                                                -- the Plane
   ⟨3, 8 * (outW + 7)⟩,                                     -- lines
   ⟨3, 8 * ((outH + 3) * (6 * (h / outH) + 10))⟩,           -- table: make_twos() for rows
   ⟨3, 4 * (outH + 1)⟩,                                     -- windows
   ⟨3, 2 * ((outH + 3) * (7 * (h / outH) + 11))⟩,           -- weights
   ⟨3, 8 * ((outW + 3) * (6 * (w / outW) + 10))⟩,           -- table: make_twos() for columns
   ⟨3, 4 * (outW + 7)⟩,                                     -- windows
   ⟨3, 2 * ((outW + 15) * (7 * (w / outW) + 11))⟩,          -- weights
   ⟨3, 16 * w + 150⟩]                                       -- sums

/-- jpeg-reader.c, with so many bytes for coefficients, and memory for scans that it keeps. For
    a lossy WebP or JPEG file, the result is in planes. For a WebP file these can become a
    frame at the end. -/
def readJpegWith (coefficients : α) (kept : List (Blocks α)) (n w h outW outH : α) : Stage α :=
  let s := larger w h
  ⟨[], [⟨[⟨1, n⟩, ⟨3, 4500⟩, ⟨1, 21504⟩] ++ profiles ++     -- jpeg_reader_new()
      [⟨1, 6 * (w + 32)⟩, ⟨1, 4 * (w + 32)⟩] ++             -- wide and sums: start_pixels()
      resizer w h outW outH ++                              -- prepare()
      [⟨1, larger (frame outW outH) (planes outW outH)⟩],   -- prepare() or prepare_planes()
    planeTables w h outW outH ++
      [⟨1, 32 * w⟩,                                         -- pixels: start_pixels()
       ⟨1, coefficients⟩,                                   -- choose_band() and allocate_rows()
       ⟨1, 384 * (s + 96) + 8 * ((s / 8 + 35) * (s / 8 + 97))⟩] ++ -- samples of all components: allocate_rows()
      kept⟩,
   ⟨[⟨1, frame outW outH⟩], []⟩]⟩                           -- planes_to_frame()

/-- Only large files with several scans have kept scans. Others can have up to 1256064 bytes
    in three blocks instead, see allocate_lanes(). -/
def readJpeg (n w h outW outH : α) : Stage α :=
  readJpegWith 4194304 [⟨1, 128 * 1800⟩, ⟨1, 128 * 3328⟩, ⟨1, 128 * 21504⟩] n w h outW outH -- start_kept()

/-- If there are more scans than it can keep, it keeps none, and all coefficients have to be
    there. These are those of the largest picture, for any sampling factors. -/
def readRareJpeg (n w h outW outH : α) : Stage α := readJpegWith 22400000 [] n w h outW outH

/-- jpeg-reader.c for the rows of samples of a TIFF file: jpeg_samples_start(). There are up to
    five readers for one component each, or a single one for up to four together. -/
def jpegSamples (w : α) : List (Blocks α) :=
  [⟨20, 4500⟩, ⟨5, 21504⟩,                                  -- tiff_jpeg_new() and jpeg_reader_new()
   ⟨5, 1048576⟩, ⟨1, 272 * (w + 88)⟩,                       -- coefficients, at least those of a row of MCUs: allocate_rows()
   ⟨5, 18 * (w + 120)⟩, ⟨1, 264 * (w + 120)⟩,               -- samples: allocate_rows()
   ⟨1, 6 * (w + 32)⟩, ⟨1, 4 * (w + 32)⟩, ⟨1, 4 * w⟩,        -- wide, sums and pixels: start_samples()
   ⟨5, 32 * 1800⟩, ⟨5, 32 * 3328⟩, ⟨5, 32 * 21504⟩]         -- kept scans: start_kept()

/-- The pixels of a lossless WebP picture that later ones can copy, and some rows -/
def lastPixels (w h : α) : α := pick (w * h) (1064960 + 16 * w) (w * h) (1064960 + 16 * w)

/-- vp8l-reader.c and vp8l-picture.c. Up to three small pictures have a pixel for each tile of
    at least 4 × 4 pixels, and the table of colors has up to 256. -/
def lossless (w h : α) : List (Blocks α) :=
  [⟨2, 1000⟩,                                               -- vp8l_open()
   ⟨3, (w + 3) * (h + 3) / 4 + 64⟩, ⟨1, 1100⟩,              -- read_small_picture()
   ⟨4, 10100⟩, ⟨5, 8196⟩, ⟨12, 4⟩,                          -- their codes, and all caches
   ⟨1, (w + 3) * (h + 3) / 2⟩, ⟨1, 1024⟩,                   -- keep_factors(), keep_table()
   ⟨1, 262144⟩, ⟨1, 524288⟩, ⟨1, 5700⟩, ⟨1, 4194304⟩,       -- all groups: read_groups(), reserve_tables()
   ⟨1, 4 * lastPixels w h + 64⟩,                            -- open_main_picture()
   ⟨1, 2 * w + 8⟩, ⟨1, 68 * w + 1300⟩]                      -- segments: start_loop(), and rows

/-- A lossy one. Its transparency can be coded like a lossless picture. -/
def lossy (w : α) : List (Blocks α) :=
  [⟨1, 100⟩, ⟨1, 41 * w⟩, ⟨1, 100 * w⟩,                     -- alpha_open(), and rows: read_lossy()
   ⟨1, 4 * w + 130⟩, ⟨1, 52 * w + 832⟩,                     -- what is above, and changes of a row: vp8_open()
   ⟨1, 362496⟩,                                             -- tables for the levels
   ⟨1, 145 * (w + 142)⟩]                                    -- 96 rows of each plane, and one more

/-- read_webp(). This is also for an animated file with a single frame. -/
def readWebp (n w h outW outH : α) : Stage α :=
  ⟨[], [⟨[⟨1, n⟩] ++ profiles ++
      resizer w h outW outH ++ [⟨1, frame outW outH⟩],      -- prepare()
    [⟨1, 4 * w⟩] ++ lossless w h ++ lossy w⟩]⟩              -- row: read_part()

/-- What gif_new() needs: the reader, and a byte for each pixel of a frame, with more
    behind them for the longest string of the code -/
def openGif (w h : α) : List (Blocks α) := [⟨1, 3300⟩, ⟨1, w * h + 576⟩]

/-- gif-reader.c. The pixels stay as they are in the file, with one byte for each. -/
def readGif (n w h outW outH : α) : Stage α :=
  ⟨[], [⟨[⟨1, n⟩] ++ openGif w h ++
      resizer w h outW outH ++ [⟨1, frame outW outH⟩],      -- prepare()
    [⟨1, 64 * w⟩]⟩]⟩                                        -- scratch: still_frame()

/-- read_bmp() -/
def readBmp (n w h outW outH : α) : Stage α :=
  ⟨[], [⟨[⟨1, n⟩, ⟨1, 4 * (w * h)⟩] ++                      -- scratch
    resizer w h outW outH ++ [⟨1, frame outW outH⟩], []⟩]⟩  -- from_pixels()

/-- Pictures from the modules for AVIF and HEIC, see read_pixels() -/
def readPixels (w h outW outH : α) : Stage α :=
  ⟨[], [⟨[⟨1, 4 * (w * h)⟩] ++                              -- convert() in core.mjs
    resizer w h outW outH ++ [⟨1, frame outW outH⟩], []⟩]⟩  -- from_pixels()

/- There is no plan for SVG files. A file has up to 2 ^ 20 bytes, and 5 * 2 ^ 20 with the text
   of its entities (MOST_TEXT in native/svg/). A layer has up to 2 ^ 22 pixels with 4 bytes
   each (MOST_LAYER). But up to 64 elements can be inside of each other (MOST_DEPTH), and
   each one can need a layer. So these limits allow more than the whole memory. If a request
   fails, the conversion ends with status 413. -/

/- What tiff-reader.c needs besides the pixels of a TIFF file. The strips or tiles have
   w × h pixels. `depth` is how many bytes each pixel has there at most, with at least one
   for each sample. There can be five samples, which can have parts of their own. If the
   file has its bits in the other order, a copy of each part has them in the right one. -/

/-- Rows before and after each step -/
def tiffLines (w depth : α) : List (Blocks α) :=
  [⟨5, 65536 + larger (depth * w) 65536 + 4 * w + 500⟩,     -- rows: tiff_rows_open()
   ⟨1, 5 * (depth * w) + 500⟩,                              -- line: tiff_rows_open()
   ⟨1, 2 * (depth * w) + 64⟩,                               -- joined
   ⟨1, 4 * w + 64⟩]                                         -- tile_row

def tiffCopy (n : α) : List (Blocks α) := [⟨4, 0⟩, ⟨1, n + 400⟩] -- turned: tiff_rows_open()

/-- A file needs only one of these decoders. -/
def tiffDecoders (n w h depth : α) : List (List (Blocks α)) :=
  let s := larger w h
  let all := depth * (w * h) + 3000
  -- The strings of a full LZW table can be anywhere in the last 8,390,656 bytes.
  let most := 8661504 + 2 * larger (depth * w) 65536
  [-- Deflate: zlib_new(). Fax data, logarithms and others need less.
   tiffCopy n ++ [⟨10, 1200⟩, ⟨5, 40000⟩, ⟨10, 4 * w + 20⟩],
   -- LZW: tiff_lzw_new()
   tiffCopy n ++ [⟨1, 18000⟩, ⟨1, pick all most all most⟩],
   -- JPEG data by jpeg-reader.c: tiff_jpeg_part()
   [⟨5, 2000⟩, ⟨1, n + 200⟩, ⟨1, 31000⟩, ⟨2, 4 * (w + 40)⟩, ⟨1, 4 * (w * h)⟩, ⟨8, 0⟩, ⟨1, 4194304⟩,
     ⟨4, 96 * (s + 96) + 2 * ((s / 8 + 35) * (s / 8 + 97))⟩, ⟨128, 31000⟩],
   -- The same by rows: tiff_jpeg_start(). Old files are joined before, or it makes one from each tile.
   [⟨1, n + 134000⟩] ++ jpegSamples w,
   -- WebP: read_webp_part()
   tiffCopy n ++ [⟨1, 4 * w + 5000⟩] ++ lossless w h ++ lossy w]

/-- LZW data where samples have their own parts, with a table and an output each -/
def tiffPlanes (n w h depth : α) : List (Blocks α) :=
  tiffCopy n ++ [⟨5, 18000⟩, ⟨4, 0⟩, ⟨1, depth * (w * h) + 3000⟩]

/-- Strips whose rows go to the resizer, a few at a time -/
def readTiffRows (n w h outW outH depth : α) (decoder : List (Blocks α)) : Stage α :=
  ⟨[], [⟨[⟨1, n⟩] ++ profiles ++ [⟨1, 13000⟩] ++            -- the Reader: read_all_parts()
      resizer w h outW outH ++ [⟨1, frame outW outH + 64⟩, ⟨1, 32 * w + 64⟩], -- prepare(), and scratch: start_canvas()
    tiffLines w depth ++ decoder⟩]⟩

/-- For tiles and rare colors, all pixels decide how to resize them. Tiles can be wider
    than the picture. -/
def readTiffWhole (n w h outW outH partW depth : α) (decoder : List (Blocks α)) : Stage α :=
  ⟨[], [⟨[⟨1, n⟩] ++ profiles ++ [⟨1, 13000⟩, ⟨1, 4 * (w * h) + 64⟩], -- scratch: start_canvas()
      tiffLines partW depth ++ decoder⟩,
    ⟨resizer w h outW outH ++ [⟨1, frame outW outH⟩], []⟩]⟩ -- from_pixels()

/-- The strips of JPEG data are joined to a file for jpeg-reader.c. If they are of the old
    kind, their pieces come from anywhere: tiff_join_old_jpeg(). -/
def readTiffJpeg (n w h outW outH : α) : Stage α :=
  ⟨[], ⟨[⟨1, n⟩, ⟨1, n + 134000⟩], [⟨1, n + 1⟩]⟩ :: (readJpeg 0 w h outW outH).parts⟩

/-- apng_open(): the profile and its ZlibReader in png_read_profile(), the canvas,
    and what is below a frame that goes away -/
def apng (w h : α) : List (Blocks α) :=
  [⟨1, 2000⟩] ++ profiles ++ [⟨2, 800⟩, ⟨2, 4 * (w * h)⟩]

/-- A frame of an animated PNG file: a file for a still picture with the data of the
    frame, and its pixels. The promise of still_file() in apng.c bounds its size.
    The profile has already been read, even for gray pictures. -/
def pngFrame (n w h : α) : List (Blocks α) :=
  [⟨1, n + 1000⟩] ++ pngReader w 1 ++                        -- still_file() and decode_still()
  [pngRing w, ⟨1, 4 * (w * h) + 16⟩]

/-- An animated PNG file with a single frame: first_frame() in complete/codec.c -/
def readApng (n w h outW outH : α) : Stage α :=
  ⟨[], [⟨[⟨1, n⟩] ++ apng w h, pngFrame n w h⟩,
    ⟨resizer w h outW outH ++ [⟨1, frame outW outH⟩], []⟩]⟩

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

/-- deflate_new(): the window and what the search found, the tables, literals and matches,
    the output, and the Deflater -/
def deflater : List (Blocks α) := [⟨2, 131200⟩, ⟨1, 82000⟩, ⟨2, 67600⟩, ⟨1, 17000⟩, ⟨1, 4600⟩]

/-- png_write() has a palette and a row of indices, too, and the Paths for a small result. -/
def writePng (outW outH bytes : α) : Stage α :=
  ⟨result outW outH, [⟨pieces bytes ++ [⟨1, 6200⟩, ⟨1, 8300⟩, ⟨1, 1272000⟩] ++ deflater, []⟩]⟩

/-- jpeg-writer.c has the levels of one row of MCUs. With colors at half the size, an MCU has
    16 pixels in each direction and 6 blocks. Otherwise it has 8 pixels and 3 blocks, so this
    is the most of both. -/
def rowOfBlocks (outW : α) : α := 3 * ((outW + 15) / 8)

/-- jpeg-writer.c in the careful attempt, which makes all tokens twice instead of keeping
    them. The picture is in pixels or in planes. A piece of the file can end with 300 unused
    bytes, and the five segments of a profile don't share theirs, see add_reversed(). -/
def writeJpeg (outW outH bytes : α) : Stage α :=
  ⟨[⟨1, larger (frame outW outH + 64) (planes outW outH)⟩, ⟨1, num mostProfile⟩],
   [⟨[⟨1, 1700⟩, ⟨1, 16 * (outW + 15)⟩, ⟨2, 8 * (outW + 15)⟩, -- the Writer, and strip: new_writer()
      ⟨1, 64 * (rowOfBlocks outW + 32)⟩,                    -- levels
      ⟨1, 128 * (rowOfBlocks outW + 32)⟩,                   -- large
      ⟨3, 8 * (rowOfBlocks outW + 1)⟩,                      -- masks
      ⟨1, 2 * (rowOfBlocks outW + 8)⟩,                      -- means
      ⟨1, 9568⟩, ⟨1, 23000⟩, ⟨1, 18700⟩,                    -- tokens, list and scan
      ⟨bytes / 65000 + 8, num mostPiece⟩], []⟩]⟩

/-- RGBA pixels for another module: output_take() -/
def writePixels (outW outH : α) : Stage α := ⟨result outW outH, [⟨[⟨1, 100⟩], []⟩]⟩

/- ---- Animations ---- -/

/-- movie_new() and begin() in webp.c: the Movie, copies of recent pictures if they are
    small, the state of the lossless encoder, and one place for the whole output. For a PNG
    file, png_movie_new() needs less than that encoder. -/
def movie (outW outH : α) : List (Blocks α) :=
  [⟨1, frame outW outH⟩, ⟨1, 18000⟩, ⟨1, pick (frame outW outH) 131072 131072 0⟩,
   ⟨1, 26000⟩, ⟨1, num mostMovie + 88⟩, ⟨1, num mostPiece⟩]

/-- gif_new() and gif_reserve(): the canvas and a row of it, a bit for each of its pixels,
    and a copy of the canvas -/
def gif (w h : α) : List (Blocks α) :=
  openGif w h ++ [⟨1, 4 * (w * h) + 32⟩, ⟨1, 4 * w⟩, ⟨1, 2 * ((w + 15) / 16 * h) + 16⟩, ⟨1, 4 * (w * h)⟩]

/-- Either movie_remember() has a copy of the last canvas for a while, or png_movie_add() its
    tables. -/
def eachFrame (outW outH : α) : List (Blocks α) := [⟨1, frame outW outH⟩] ++ deflater

/-- convert_gif(). shrink_new() has marks for the new pixels. The last canvas stays for the
    lossless encoder. -/
def gifMovie (n w h outW outH : α) : Stage α :=
  ⟨[], [⟨[⟨1, n⟩] ++ gif w h ++ areas w h outW outH ++
    [⟨1, 2 * ((outW + 15) / 16 * outH) + 2⟩] ++ movie outW outH ++ eachFrame outW outH, []⟩]⟩

/-- webp_open(): the profile and the canvas -/
def webp (w h : α) : List (Blocks α) :=
  [⟨1, num mostProfile⟩, ⟨1, 4 * (w * h)⟩]

/-- all_frames() in complete/codec.c: a frame is read, and then it is written. -/
def webpMovie (n w h outW outH : α) : Stage α :=
  ⟨[], [⟨[⟨1, n⟩] ++ webp w h ++ areas w h outW outH ++ movie outW outH, lossless w h ++ lossy w⟩,
    ⟨[], eachFrame outW outH⟩]⟩

def apngMovie (n w h outW outH : α) : Stage α :=
  ⟨[], [⟨[⟨1, n⟩] ++ apng w h ++ areas w h outW outH ++ movie outW outH, pngFrame n w h⟩,
    ⟨[], eachFrame outW outH⟩]⟩

/-- animation() in core.mjs, with frames from the module for AVIF -/
def pixelMovie (w h outW outH : α) : Stage α :=
  ⟨[], [⟨[⟨1, 100000⟩] ++ areas w h outW outH ++ movie outW outH ++ [⟨1, 4 * (w * h)⟩], []⟩,
    ⟨[], eachFrame outW outH⟩]⟩

/-- For the writer of AVIF files in another module, nativeMovie() in sequence.mjs converts a
    copy of each canvas to pixels of the result. -/
def eachPicture (w h outW outH : α) : List (Part α) :=
  [⟨[], [⟨1, 4 * (w * h)⟩] ++ resizer w h outW outH ++ [⟨1, frame outW outH⟩, ⟨1, 100⟩]⟩]

def gifPictures (n w h outW outH : α) : Stage α :=
  ⟨[], ⟨[⟨1, n + 32⟩] ++ gif w h, []⟩ :: eachPicture w h outW outH⟩

def webpPictures (n w h outW outH : α) : Stage α :=
  ⟨[], ⟨[⟨1, n + 32⟩, ⟨1, 200⟩] ++ webp w h, lossless w h ++ lossy w⟩ :: eachPicture w h outW outH⟩

def apngPictures (n w h outW outH : α) : Stage α :=
  ⟨[], ⟨[⟨1, n + 32⟩, ⟨1, 200⟩] ++ apng w h, pngFrame n w h⟩ :: eachPicture w h outW outH⟩

end

end Kotsubu.Rules
