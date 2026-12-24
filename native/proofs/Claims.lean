import Rules

/- What is proven about the rules.

   This file has only models of what surrounds the rules, and claims about both.
   Lean checks the proofs, which are in the other files, and All.lean makes sure
   that each claim here has one. But Lean cannot tell whether a claim says what it
   should. That is left to those who read Rules.lean and this file.

   Each group of claims starts with what the code has to do for them to be of any
   use, and which tests check that. -/
namespace Kotsubu.Claims
open Rules Number

/- ---- Natural numbers ---- -/

/- The claims are about the values of the rules for natural numbers, whose
   division rounds down, and where 3 - 5 is 0. -/

def ordered : List (Nat × Nat) → Nat
  | [] => 1
  | (a, b) :: rest => if a ≤ b then ordered rest else 0

instance : Number Nat where
  num n := n
  larger := max
  pick a b x y := if a ≤ b then x else y
  all := ordered

/- ---- Requests ---- -/

/-- A file with a picture of w × h pixels, and the box for the result, whose
    sides are 0 if there is no bound. All of them are in the orientation of the
    file: if the picture will be turned to its side, the box is turned here. -/
structure Request where
  bytes : Nat
  w : Nat
  h : Nat
  x : Nat
  y : Nat

/- The size of the result, as dimensions_limit() in codecs.c calculates it -/
def Request.outW (r : Request) : Nat := fitWidth r.w r.h (bounded r.w r.x) (bounded r.h r.y)
def Request.outH (r : Request) : Nat := fitHeight r.w r.h (bounded r.w r.x) (bounded r.h r.y)

/-- What passes all checks: files of up to 8 MiB with pictures of up to `pixels`
    pixels, whose result has up to 6 million. dimensions_limit() checks the
    pixels, and limits.mjs the files. -/
structure Request.Accepted (r : Request) (pixels : Nat) : Prop where
  file : r.bytes ≤ mostFile
  picture : acceptable r.w r.h pixels = 1
  result : r.outW * r.outH ≤ mostResult

/- ---- Sizes ---- -/

/- The code does nothing but call these rules, with the arguments that their
   descriptions tell. geometry.h is generated from them. -/

/-- Which sizes the rules let through, and which results they lead to -/
structure Sizes : Prop where
  /-- Pictures have 1 to 8192 pixels in both directions, and not too many. -/
  pictures : ∀ w h pixels : Nat, acceptable w h pixels = 1 ↔
    1 ≤ w ∧ w ≤ 8192 ∧ 1 ≤ h ∧ h ≤ 8192 ∧ w * h ≤ pixels
  /-- Animations have up to 1000 frames, whose sums of pixels are limited. The
      sizes are those that passed the checks before. -/
  animations : ∀ frames w h outW outH : Nat, 1 ≤ w → 1 ≤ h → 1 ≤ outW → 1 ≤ outH →
    (acceptableFrames frames w h outW outH = 1 ↔
      1 ≤ frames ∧ frames ≤ 1000 ∧ frames * (w * h) ≤ mostFramePixels ∧ frames * (outW * outH) ≤ mostFrameResults)
  /-- A result has at least one pixel, is never larger than the picture, and fits
      into the box. -/
  fits : ∀ r : Request, 1 ≤ r.w → 1 ≤ r.h →
    1 ≤ r.outW ∧ r.outW ≤ r.w ∧ (1 ≤ r.x → r.outW ≤ r.x) ∧
    1 ≤ r.outH ∧ r.outH ≤ r.h ∧ (1 ≤ r.y → r.outH ≤ r.y)
  /-- One of its sides is as long as the picture and the box allow. The other one
      follows from the proportions, rounded down, but is at least one pixel. -/
  proportions : ∀ r : Request, 1 ≤ r.w → 1 ≤ r.h →
    (r.outW = bounded r.w r.x ∧ r.outH = max 1 (r.h * r.outW / r.w)) ∨
    (r.outH = bounded r.h r.y ∧ r.outW = max 1 (r.w * r.outH / r.h))
  /-- The same picture on its side, for the box on its side, has the same result.
      So the orientation of a photo can be applied before or after resizing. -/
  turned : ∀ r : Request, 1 ≤ r.w → 1 ≤ r.h →
    let side : Request := ⟨r.bytes, r.h, r.w, r.y, r.x⟩
    side.outW = r.outH ∧ side.outH = r.outW
  /-- The resizer accepts every picture that the readers accept, for each box and
      orientation. resize_new() fails if it doesn't, or if there is no memory. -/
  resizes : ∀ (r : Request) (pixels orientation : Nat), acceptable r.w r.h pixels = 1 →
    1 ≤ orientation → orientation ≤ 8 → resizable r.w r.h r.outW r.outH orientation 0 0 = 1
  /-- The same is true for a JPEG picture that was reduced while decoding, with any
      number of samples from the least one to 8: jpeg_scale() takes the next one
      that the reader has a transform for, or 8. -/
  resizesReduced : ∀ (r : Request) (pixels orientation samples : Nat), acceptable r.w r.h pixels = 1 →
    1 ≤ orientation → orientation ≤ 8 → leastSamples r.w r.h r.outW r.outH ≤ samples → samples ≤ 8 →
    resizable (reduced r.w samples) (reduced r.h samples) r.outW r.outH orientation
      (padding r.w samples) (padding r.h samples) = 1
  /-- That one is in the same range, and the reader has a transform for it. -/
  transform : ∀ (r : Request) (pixels : Nat), acceptable r.w r.h pixels = 1 →
    let least := leastSamples r.w r.h r.outW r.outH
    least ≤ nextSamples least ∧ nextSamples least ∈ [1, 2, 4, 8]
  /-- With the least number, or more, no new pixel is smaller than a sample. -/
  samples : ∀ (r : Request) (pixels samples : Nat), acceptable r.w r.h pixels = 1 →
    leastSamples r.w r.h r.outW r.outH ≤ samples → 8 * r.outW ≤ r.w * samples ∧ 8 * r.outH ≤ r.h * samples

/- ---- Numbers in C ---- -/

/-- A number, and whether the rule can be calculated with int up to there: each
    step has a result from 0 to 2 ^ 31 - 1, and no divisor is 0. This also says
    that no difference is negative. -/
structure Checked where
  value : Nat
  ok : Prop

/-- && in C does not look at the pairs behind one that fails. -/
def Checked.ordered : List (Checked × Checked) → Checked
  | [] => ⟨1, True⟩
  | (a, b) :: rest => ⟨if a.value ≤ b.value then (ordered rest).value else 0,
      a.ok ∧ b.ok ∧ (a.value ≤ b.value → (ordered rest).ok)⟩

instance : Add Checked := ⟨fun a b => ⟨a.value + b.value, a.ok ∧ b.ok ∧ a.value + b.value < 2 ^ 31⟩⟩
instance : Sub Checked := ⟨fun a b => ⟨a.value - b.value, a.ok ∧ b.ok ∧ b.value ≤ a.value⟩⟩
instance : Mul Checked := ⟨fun a b => ⟨a.value * b.value, a.ok ∧ b.ok ∧ a.value * b.value < 2 ^ 31⟩⟩
instance : Div Checked := ⟨fun a b => ⟨a.value / b.value, a.ok ∧ b.ok ∧ 1 ≤ b.value⟩⟩
instance : Number Checked where
  num n := ⟨n, n < 2 ^ 31⟩
  larger a b := ⟨max a.value b.value, a.ok ∧ b.ok⟩
  -- ?: only calculates the value that it takes.
  pick a b x y := ⟨if a.value ≤ b.value then x.value else y.value,
    a.ok ∧ b.ok ∧ (a.value ≤ b.value → x.ok) ∧ (b.value < a.value → y.ok)⟩
  all := Checked.ordered

/-- An argument, which is an int that isn't negative -/
def int (n : Nat) : Checked := ⟨n, n < 2 ^ 31⟩

def anyInt (n : Nat) : Prop := n < 2 ^ 31
def aSide (n : Nat) : Prop := 1 ≤ n ∧ n ≤ 8192

/-- C calculates what the claims are about: the values are the same as for natural
    numbers, and no step overflows. Files can claim to have a picture of any size.
    The other rules are only used after acceptable() has checked it. -/
structure Exact : Prop where
  acceptable : ∀ w h pixels, anyInt w → anyInt h → anyInt pixels →
    (Rules.acceptable (int w) (int h) (int pixels)).ok ∧
    (Rules.acceptable (int w) (int h) (int pixels)).value = Rules.acceptable w h pixels
  acceptableFrames : ∀ frames w h outW outH, anyInt frames → aSide w → aSide h → aSide outW → aSide outH →
    (Rules.acceptableFrames (int frames) (int w) (int h) (int outW) (int outH)).ok ∧
    (Rules.acceptableFrames (int frames) (int w) (int h) (int outW) (int outH)).value =
      Rules.acceptableFrames frames w h outW outH
  bounded : ∀ side bound, anyInt side → anyInt bound →
    (Rules.bounded (int side) (int bound)).ok ∧ (Rules.bounded (int side) (int bound)).value = Rules.bounded side bound
  fitWidth : ∀ w h x y, aSide w → aSide h → aSide x → aSide y →
    (Rules.fitWidth (int w) (int h) (int x) (int y)).ok ∧
    (Rules.fitWidth (int w) (int h) (int x) (int y)).value = Rules.fitWidth w h x y
  fitHeight : ∀ w h x y, aSide w → aSide h → aSide x → aSide y →
    (Rules.fitHeight (int w) (int h) (int x) (int y)).ok ∧
    (Rules.fitHeight (int w) (int h) (int x) (int y)).value = Rules.fitHeight w h x y
  leastSamples : ∀ w h outW outH, aSide w → aSide h → aSide outW → aSide outH →
    (Rules.leastSamples (int w) (int h) (int outW) (int outH)).ok ∧
    (Rules.leastSamples (int w) (int h) (int outW) (int outH)).value = Rules.leastSamples w h outW outH
  nextSamples : ∀ least, anyInt least →
    (Rules.nextSamples (int least)).ok ∧ (Rules.nextSamples (int least)).value = Rules.nextSamples least
  reduced : ∀ side samples, aSide side → samples ≤ 8 →
    (Rules.reduced (int side) (int samples)).ok ∧
    (Rules.reduced (int side) (int samples)).value = Rules.reduced side samples
  padding : ∀ side samples, aSide side → samples ≤ 8 →
    (Rules.padding (int side) (int samples)).ok ∧
    (Rules.padding (int side) (int samples)).value = Rules.padding side samples
  resizable : ∀ w h outW outH orientation padX padY, anyInt w → anyInt h → anyInt outW → anyInt outH →
    anyInt orientation → anyInt padX → anyInt padY →
    (Rules.resizable (int w) (int h) (int outW) (int outH) (int orientation) (int padX) (int padY)).ok ∧
    (Rules.resizable (int w) (int h) (int outW) (int outH) (int orientation) (int padX) (int padY)).value =
      Rules.resizable w h outW outH orientation padX padY
  mcuRows : ∀ h unit, aSide h → unit = 8 ∨ unit = 16 →
    (Rules.mcuRows (int h) (int unit)).ok ∧ (Rules.mcuRows (int h) (int unit)).value = Rules.mcuRows h unit
  coefficientRow : ∀ w unit, aSide w → unit = 8 ∨ unit = 16 →
    (Rules.coefficientRow (int w) (int unit)).ok ∧
    (Rules.coefficientRow (int w) (int unit)).value = Rules.coefficientRow w unit
  extraRows : ∀ w h unit, aSide w → aSide h → unit = 8 ∨ unit = 16 →
    (Rules.extraRows (int w) (int h) (int unit)).ok ∧
    (Rules.extraRows (int w) (int h) (int unit)).value = Rules.extraRows w h unit
  leastFile : ∀ written pictures, written ≤ 2 ^ 30 → pictures ≤ mostFrames →
    (Rules.leastFile (int written) (int pictures)).ok ∧
    (Rules.leastFile (int written) (int pictures)).value = Rules.leastFile written pictures

/- ---- The JPEG writer ---- -/

/- place_blocks() in complete/codec.c gives the first extraRows() rows of MCUs
   memory of their own. The coefficients of row number `row` behind them start at
   byte (row - extraRows) * coefficientRow of the pixels, which have 4 bytes each.
   libjpeg asks for the coefficients of a row after it has read the pixels of all
   rows up to the end of that one, and not before. The coefficients of three
   components have 128 bytes for each block of 8 × 8 samples. -/

structure InPlace : Prop where
  /-- The rows of MCUs cover the picture. place_blocks() has room for 1024. -/
  cover : ∀ h unit : Nat, aSide h → unit = 8 ∨ unit = 16 → h ≤ mcuRows h unit * unit ∧ mcuRows h unit ≤ 1024
  /-- The coefficients of a row end before the first pixel that is still needed.
      So they also stay inside of the memory for the pixels. -/
  remain : ∀ w h unit row : Nat, 1 ≤ unit → extraRows w h unit ≤ row → row < mcuRows h unit →
    (row - extraRows w h unit + 1) * coefficientRow w unit ≤ 4 * w * min h ((row + 1) * unit)

/- ---- The allocator ---- -/

/- malloc has to work like this: it knows the free memory between the blocks. It
   puts a new block at the start of such a gap, or behind the last block, and the
   memory grows if necessary. It fails only if no gap has enough room, and the
   memory can't grow as far as necessary. A test in memory.test.mjs makes 20,000
   random requests and checks each of these points. -/

/-- A block in use, and the free memory in front of it -/
structure Block where
  gap : Nat
  size : Nat
  /-- It will be free at the end of a part of the conversion. -/
  temporary : Bool

/-- The blocks in the order of their addresses -/
abbrev Memory := List Block

/-- How far they reach, from the start of the first gap -/
def reach : Memory → Nat
  | [] => 0
  | b :: rest => b.gap + b.size + reach rest

/-- The sum of their sizes -/
def used : Memory → Nat
  | [] => 0
  | b :: rest => b.size + used rest

/-- A new block goes to the start of any gap where it fits, or directly behind the
    last one. -/
inductive Adds (size : Nat) (temporary : Bool) : Memory → Memory → Prop
  | behind : Adds size temporary [] [⟨0, size, temporary⟩]
  | inside {b : Block} {rest : Memory} (room : size ≤ b.gap) :
      Adds size temporary (b :: rest) (⟨0, size, temporary⟩ :: { b with gap := b.gap - size } :: rest)
  | later {b : Block} {rest after : Memory} : Adds size temporary rest after →
      Adds size temporary (b :: rest) (b :: after)

/-- When a block is free again, its memory belongs to the next gap. Behind the last
    block, there are no gaps. -/
inductive Frees : Memory → Memory → Prop
  | last {b : Block} : Frees [b] []
  | inner {b next : Block} {rest : Memory} :
      Frees (b :: next :: rest) ({ next with gap := b.gap + b.size + next.gap } :: rest)
  | later {b : Block} {rest after : Memory} : Frees rest after → Frees (b :: rest) (b :: after)

/-- malloc only looks at the size of a small block for the sum of a few of them,
    so a gap of this size may be the smallest that it always finds. -/
def smallest := 2064

/-- Whether malloc can fail, if blocks can be in this many bytes of memory -/
def CanFail (limit size : Nat) (m : Memory) : Prop :=
  (∀ b ∈ m, b.gap < max size smallest) ∧ limit < reach m + size

/- ---- Reading ---- -/

/-- What can happen while a file is read and resized. A conversion has several
    parts. In each one, blocks can be requested that stay until later parts. After
    those come temporary ones, which are free at the end of the part. The numbers
    count the bytes of all requests, of the first kind in all parts, and of the
    second kind in this part. They also count blocks that are free by now. -/
inductive Reading : Nat → Nat → Memory → Prop
  | start : Reading 0 0 []
  | keep {kept size m after} : Reading kept 0 m → Adds size false m after → Reading (kept + size) 0 after
  | borrow {kept borrowed size m after} : Reading kept borrowed m → Adds size true m after →
      Reading kept (borrowed + size) after
  | free {kept borrowed m after} : Reading kept borrowed m → Frees m after → Reading kept borrowed after
  | next {kept borrowed m} : Reading kept borrowed m → (∀ b ∈ m, b.temporary = false) → Reading kept 0 m

/-- Whether these sums agree with a plan: there is a part so that the blocks which
    stay are not more than those of all parts up to this one, and the temporary
    ones not more than its own. -/
def Within (kept borrowed : Nat) (plan : List (Part Nat)) : Prop :=
  ∃ earlier part later, plan = earlier ++ part :: later ∧
    kept ≤ (earlier.map Part.kept).sum + part.kept ∧ borrowed ≤ part.borrowed

/-- The memory of the module is enough for each conversion that follows the plan,
    wherever malloc puts the blocks: if the sums including the next request agree
    with the plan, that request can't fail. -/
def Enough (plan : List (Part Nat)) : Prop :=
  ∀ kept borrowed size m, Reading kept borrowed m →
    (borrowed = 0 ∧ Within (kept + size) 0 plan) ∨ Within kept (borrowed + size) plan →
    ¬ CanFail (memory - start) size m

/- ---- Writing ---- -/

/-- What can happen while a file is written, with the sum of all requests. Nothing
    is free again before the end, or at least that doesn't help. In the beginning,
    some blocks are left, and there can be gaps in front of them. -/
inductive Writing (left : Memory) : Nat → Memory → Prop
  | start : Writing left 0 left
  | add {sum size t m after} : Writing left sum m → Adds size t m after → Writing left (sum + size) after

/-- The memory of the module is enough for each file that is written like this. The
    plans include the memory in front of the first block. -/
def EnoughToWrite (plan : Writer Nat) : Prop :=
  ∀ left sum size m, Writing left sum m →
    left.length ≤ plan.blocks → start + used left ≤ plan.kept → sum + size ≤ plan.written → size ≤ plan.largest →
    ¬ CanFail (memory - start) size m

/- ---- 64 MiB are enough ---- -/

/- The code must not request more than the plans tell. Conversions in
   memory.test.mjs have exactly as much memory as the plan says. If the normal way
   to write a file needs more, a new instance starts again with the simple way,
   which the plans describe. -/

/-- For each kind of file, the largest pictures for which the memory is always
    enough. api.md promises these. -/
structure Memories : Prop where
  png : ∀ r : Request, r.Accepted mostPngPixels → Enough (readPng r.bytes r.w r.h r.outW r.outH)
  /-- By jpeg-reader.c -/
  jpeg : ∀ r : Request, r.Accepted mostJpegPixels → Enough (readJpeg r.bytes r.w r.h r.outW r.outH)
  /-- By libjpeg-turbo, which reads all kinds that the other reader doesn't know.
      The plan has nothing for the coefficients of larger pictures with several
      scans, so those can fail. -/
  rareJpeg : ∀ r : Request, r.Accepted mostJpegPixels → Enough (readRareJpeg r.bytes r.w r.h r.outW r.outH)
  webp : ∀ r : Request, r.Accepted mostPixels → Enough (readWebp r.bytes r.w r.h r.outW r.outH)
  webpFrame : ∀ r : Request, r.Accepted mostCanvas → Enough (readWebpFrame r.bytes r.w r.h r.outW r.outH)
  gif : ∀ r : Request, r.Accepted mostPixels → Enough (readGif r.bytes r.w r.h r.outW r.outH)
  /-- The strips or tiles are not larger than allowed for a picture. -/
  tiff : ∀ (r : Request) (stripW stripH : Nat), r.Accepted mostRarePixels →
    stripW ≤ 8192 → stripH ≤ 8192 → stripW * stripH ≤ mostRarePixels →
    Enough (readTiff r.bytes r.w r.h r.outW r.outH stripW stripH)
  /-- Pictures that another module has decoded -/
  pixels : ∀ r : Request, r.Accepted (4 * 2 ^ 20) → Enough (readPixels r.w r.h r.outW r.outH)
  /-- Animations -/
  gifMovie : ∀ r : Request, r.Accepted mostRarePixels → Enough (gifMovie r.bytes r.w r.h r.outW r.outH)
  webpMovie : ∀ r : Request, r.Accepted mostRarePixels → Enough (webpMovie r.bytes r.w r.h r.outW r.outH)
  pixelMovie : ∀ r : Request, r.Accepted mostRarePixels → Enough (pixelMovie r.w r.h r.outW r.outH)
  gifPictures : ∀ r : Request, r.Accepted mostRarePixels → Enough (gifPictures r.bytes r.w r.h r.outW r.outH)
  webpPictures : ∀ r : Request, r.Accepted mostRarePixels → Enough (webpPictures r.bytes r.w r.h r.outW r.outH)
  /-- Files of any accepted size, up to what the simple way writes -/
  writeWebp : ∀ outW outH bytes : Nat, outW * outH ≤ mostResult → bytes ≤ rawFile outW outH →
    EnoughToWrite (writeWebp outW outH bytes)
  writePng : ∀ outW outH bytes : Nat, outW * outH ≤ mostResult → bytes ≤ rawFile outW outH →
    EnoughToWrite (writePng outW outH bytes)
  /-- Nothing limits the size of a JPEG file. The largest one that we have seen has
      19.4 million bytes: noise at the largest size and the highest quality. -/
  writeJpeg : ∀ outW outH unit bytes : Nat, aSide outW → aSide outH → outW * outH ≤ mostResult →
    unit = 8 ∨ unit = 16 → bytes ≤ mostJpeg → EnoughToWrite (writeJpeg outW outH unit bytes)

/- ---- The smaller file ---- -/

/- optimize() has the original file, and gets others one after the other that could
   replace it. Each time, choose() in choose.mjs keeps the one before, or takes the
   other one if replaces() is true. A conversion that failed counts as 0 bytes. -/

/-- The size of what choose() keeps, given what it has and what it's offered -/
def choose (current offer : Nat) : Nat := if replaces current offer = 1 then offer else current

structure Smaller : Prop where
  /-- What remains is not larger than the original, nor than any other file. -/
  least : ∀ (original : Nat) (offers : List Nat) (one : Nat), one ∈ original :: offers → 0 < one →
    offers.foldl choose original ≤ one
  /-- It's one of them. -/
  one : ∀ (original : Nat) (offers : List Nat), offers.foldl choose original ∈ original :: offers
  /-- movie_add() in webp.c gives up if least_file() isn't smaller than the file to
      replace. Each picture that is still missing adds a header and its own bytes,
      of which there are at least leastFrame. So the file is never one that choose()
      would have taken. -/
  hopeless : ∀ (current written : Nat) (missing : List Nat), (∀ n ∈ missing, leastFrame ≤ n) →
    current ≤ leastFile written missing.length →
    choose current (missing.foldl (fun sum n => sum + frameHeader + n) written) = current

/- ---- The dictionary of a GIF file ---- -/

/- A code of LZW stands for a phrase: the one before, and the first byte of the
   next one. gif-lzw.h doesn't store phrases. Its dictionary has only the places of
   the first and the last byte of each one in the output, where the phrase was
   written when its code was added. There is no proof that the C code does this.
   native/test/gif.c compares it with giflib. -/

abbrev Bytes := List UInt8

structure Entry where
  first : Nat
  last : Nat
  phrase : Bytes

/-- The bytes at two places and between them -/
def between (output : Bytes) (first last : Nat) : Bytes := (output.drop first).take (last + 1 - first)

/-- The entry that a decoder adds when the output goes on with `next`, behind the
    phrase `before`, which starts behind `past` -/
def entry (past before : Bytes) (next : UInt8) : Entry :=
  ⟨past.length, past.length + before.length, before ++ [next]⟩

/-- The output and the dictionary. A code for a clear removes all entries but no
    output, and a full dictionary gets no new ones. -/
inductive Decoding : Bytes → List Entry → Prop where
  | clear (output : Bytes) : Decoding output []
  | insert {past before : Bytes} {entries : List Entry} : Decoding (past ++ before) entries → 0 < before.length →
      ∀ (next : UInt8) (rest : Bytes),
      Decoding ((past ++ before) ++ next :: rest) (entry past before next :: entries)
  | keep {output : Bytes} {entries : List Entry} : Decoding output entries →
      ∀ more : Bytes, Decoding (output ++ more) entries

structure Dictionary : Prop where
  /-- Each entry leads to its phrase, whatever was written since. -/
  phrases : ∀ output entries, Decoding output entries → ∀ e ∈ entries,
    between output e.first e.last = e.phrase ∧ e.last < output.length
  /-- A code can be the one that is about to be added. Then the decoder first writes
      the first byte of the phrase before once more, and the entry is right. -/
  own : ∀ (past rest : Bytes) (first : UInt8),
    let output := past ++ first :: rest
    between (output ++ [first]) past.length output.length = (first :: rest) ++ [first]

/- ---- All of them ---- -/

/-- Everything that is claimed. All.lean proves it. -/
structure All : Prop where
  sizes : Sizes
  exact : Exact
  inPlace : InPlace
  memories : Memories
  smaller : Smaller
  dictionary : Dictionary

end Kotsubu.Claims
