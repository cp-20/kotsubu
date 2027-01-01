import Rules
import Allocator

/- What is proven about the rules.

   This file has only models of what surrounds the rules, and claims about both.
   Lean checks the proofs, which are in the other files, and All.lean makes sure
   that each claim here has one. But Lean cannot tell whether a claim says what it
   should. That is left to those who read Rules.lean and this file.

   Each group of claims starts with what the code has to do for them to be of any
   use, and which tests check that. -/
namespace Kotsubu.Claims
open Rules Number Allocator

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
  named _ x := x

/- ---- Requests ---- -/

/-- A file with a picture of w × h pixels, and the box for the result, whose
    sides are 0 if there is no bound. All of them are in the orientation of the
    file: if the picture will be turned to its side, the box is turned here.
    With `cover`, the result has to fill the box, and only a part of the picture stays. -/
structure Request where
  bytes : Nat
  w : Nat
  h : Nat
  x : Nat
  y : Nat
  cover : Bool := false

/- The part of the picture that stays, as part_of_picture() in cut.h calculates it -/
def Request.cutW (r : Request) : Nat := if r.cover then partSide r.w r.h r.x r.y else r.w
def Request.cutH (r : Request) : Nat := if r.cover then partSide r.h r.w r.y r.x else r.h

/- The size of the result, as dimensions_limit() in codecs.c calculates it -/
def Request.outW (r : Request) : Nat :=
  if r.cover then bounded r.cutW r.x else fitWidth r.w r.h (bounded r.w r.x) (bounded r.h r.y)
def Request.outH (r : Request) : Nat :=
  if r.cover then bounded r.cutH r.y else fitHeight r.w r.h (bounded r.w r.x) (bounded r.h r.y)

/-- What passes all checks: files of up to 8 MiB with pictures of up to `pixels`
    pixels, whose result has up to 6 million. dimensions_limit() checks the
    pixels, and input.mjs the files. -/
structure Request.Accepted (r : Request) (pixels : Nat) : Prop where
  file : r.bytes ≤ mostFile
  picture : acceptable r.w r.h pixels = 1
  result : r.outW * r.outH ≤ mostResult
  /-- Only a box with both sides can be filled. BOUNDS_KNOWN() checks it. -/
  box : r.cover → 1 ≤ r.x ∧ 1 ≤ r.y

/- ---- Sizes ---- -/

/- The code does nothing but call these rules, with the arguments that their
   descriptions tell. geometry.h is generated from them. -/

/-- Which sizes the rules let through, and which results they lead to -/
structure Sizes : Prop where
  /-- Pictures have 1 to 8192 pixels in both directions, and not too many. -/
  pictures : ∀ w h pixels : Nat, acceptable w h pixels = 1 ↔
    1 ≤ w ∧ w ≤ 8192 ∧ 1 ≤ h ∧ h ≤ 8192 ∧ w * h ≤ pixels
  /-- The sides of some still pictures can be longer, see `Limit`. -/
  largePictures : ∀ w h pixels : Nat, acceptableLarge w h pixels = 1 ↔
    1 ≤ w ∧ w ≤ 16384 ∧ 1 ≤ h ∧ h ≤ 16384 ∧ w * h ≤ pixels
  /-- Animations have up to 2000 frames, whose sums of pixels are limited. -/
  animations : ∀ frames pixels results : Nat, acceptableFrames frames pixels results = 1 ↔
    1 ≤ frames ∧ frames ≤ 2000 ∧ pixels ≤ mostFramePixels ∧ results ≤ mostFrameResults
  /-- The sum is right as far as the limit, whatever the number of frames and their parts. -/
  sums : ∀ (canvas most : Nat) (parts : List Nat),
    parts.foldl (addFrame · canvas · most) 0 =
      min (most + 1) (parts.map fun part => min canvas (part + canvas / 16)).sum
  /-- So nothing is refused that has few enough pixels if all frames count as a whole. -/
  whole : ∀ (canvas most : Nat) (parts : List Nat), parts.length * canvas ≤ most →
    parts.foldl (addFrame · canvas · most) 0 ≤ most
  /-- In AVIF files, all frames count as a whole. The sizes are those that passed the checks before. -/
  avif : ∀ frames w h outW outH : Nat, 1 ≤ w → 1 ≤ h → 1 ≤ outW → 1 ≤ outH →
    (acceptablePictures frames w h outW outH = 1 ↔
      1 ≤ frames ∧ frames ≤ 2000 ∧ frames * (w * h) ≤ mostPicturePixels ∧ frames * (outW * outH) ≤ mostFrameResults)
  /-- A result has at least one pixel, is never larger than the part of the picture that stays, and fits
      into the box. This part isn't larger than the picture. -/
  fits : ∀ r : Request, 1 ≤ r.w → 1 ≤ r.h →
    1 ≤ r.outW ∧ r.outW ≤ r.cutW ∧ r.cutW ≤ r.w ∧ (1 ≤ r.x → r.outW ≤ r.x) ∧
    1 ≤ r.outH ∧ r.outH ≤ r.cutH ∧ r.cutH ≤ r.h ∧ (1 ≤ r.y → r.outH ≤ r.y)
  /-- If the result has to fill the box, it does, unless the picture is too small for that. -/
  fills : ∀ r : Request, r.cover → 1 ≤ r.x → 1 ≤ r.y → r.x ≤ r.w → r.y ≤ r.h → r.outW = r.x ∧ r.outH = r.y
  /-- Its part of the picture has all columns or all rows. The other side has the length that gives it the shape of the box,
      rounded to the nearest pixel, but is at least one pixel. -/
  part : ∀ r : Request, r.cover → 1 ≤ r.x → 1 ≤ r.y →
    (r.cutH = r.h ∧ (r.cutW = r.w ∨ r.cutW = max 1 ((2 * (r.h * r.x) + r.y) / (2 * r.y)))) ∨
    (r.cutW = r.w ∧ r.cutH = max 1 ((2 * (r.w * r.y) + r.x) / (2 * r.x)))
  /-- The part is inside of the picture, at its start for 0 and at its end for 65536. -/
  begins : ∀ side part place : Nat, part ≤ side → place ≤ 65536 →
    partBegins side part place + part ≤ side ∧ partBegins side part 0 = 0 ∧ partBegins side part 65536 = side - part
  /-- Otherwise, one of its sides is as long as the picture and the box allow. The other one
      follows from the proportions, rounded down, but is at least one pixel. -/
  proportions : ∀ r : Request, r.cover = false → 1 ≤ r.w → 1 ≤ r.h →
    (r.outW = bounded r.w r.x ∧ r.outH = max 1 (r.h * r.outW / r.w)) ∨
    (r.outH = bounded r.h r.y ∧ r.outW = max 1 (r.w * r.outH / r.h))
  /-- The same picture on its side, for the box on its side, has the same result.
      So the orientation of a photo can be applied before or after resizing. -/
  turned : ∀ r : Request, 1 ≤ r.w → 1 ≤ r.h →
    let side : Request := ⟨r.bytes, r.h, r.w, r.y, r.x, r.cover⟩
    side.cutW = r.cutH ∧ side.cutH = r.cutW ∧ side.outW = r.outH ∧ side.outH = r.outW
  /-- The resizer accepts every picture that the readers accept, for each box and
      orientation. resize_new() fails if it doesn't, or if there is no memory. -/
  resizes : ∀ (r : Request) (pixels orientation : Nat), acceptableLarge r.w r.h pixels = 1 →
    r.outW ≤ 8192 ∧ r.cutW ≤ 8192 * r.outW → r.outH ≤ 8192 ∧ r.cutH ≤ 8192 * r.outH → 1 ≤ orientation → orientation ≤ 8 → resizable r.cutW r.cutH r.outW r.outH orientation 0 0 = 1
  /-- The same is true for a JPEG picture that was reduced while decoding, with any
      number of samples from the least one to 8: jpeg_scale() takes the next one
      that the reader has a transform for, or 8. -/
  resizesReduced : ∀ (r : Request) (pixels orientation samples : Nat), acceptableLarge r.w r.h pixels = 1 →
    r.outW ≤ 8192 ∧ r.cutW ≤ 8192 * r.outW → r.outH ≤ 8192 ∧ r.cutH ≤ 8192 * r.outH → 1 ≤ orientation → orientation ≤ 8 → leastSamples r.cutW r.cutH r.outW r.outH ≤ samples → samples ≤ 8 →
    resizable (reduced r.cutW samples) (reduced r.cutH samples) r.outW r.outH orientation
      (padding r.cutW samples) (padding r.cutH samples) = 1
  /-- That one is in the same range, and the reader has a transform for it. -/
  transform : ∀ (r : Request) (pixels : Nat), acceptableLarge r.w r.h pixels = 1 →
    let least := leastSamples r.cutW r.cutH r.outW r.outH
    least ≤ nextSamples least ∧ nextSamples least ∈ [1, 2, 4, 8]
  /-- With the least number, or more, no new pixel is smaller than a sample. -/
  samples : ∀ (r : Request) (pixels samples : Nat), acceptableLarge r.w r.h pixels = 1 →
    leastSamples r.cutW r.cutH r.outW r.outH ≤ samples → 8 * r.outW ≤ r.cutW * samples ∧ 8 * r.outH ≤ r.cutH * samples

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
  named _ x := x

/-- An argument, which is an int that isn't negative -/
def int (n : Nat) : Checked := ⟨n, n < 2 ^ 31⟩

def anyInt (n : Nat) : Prop := n < 2 ^ 31
/-- The side of a result, and of a source -/
def aSide (n : Nat) : Prop := 1 ≤ n ∧ n ≤ 8192
def aSource (n : Nat) : Prop := 1 ≤ n ∧ n ≤ 16384

/-- C calculates what the claims are about: the values are the same as for natural
    numbers, and no step overflows. Files can claim to have a picture of any size.
    The other rules are only used after acceptable() has checked it. -/
structure Exact : Prop where
  acceptable : ∀ w h pixels, anyInt w → anyInt h → anyInt pixels →
    (Rules.acceptable (int w) (int h) (int pixels)).ok ∧
    (Rules.acceptable (int w) (int h) (int pixels)).value = Rules.acceptable w h pixels
  acceptableLarge : ∀ w h pixels, anyInt w → anyInt h → anyInt pixels →
    (Rules.acceptableLarge (int w) (int h) (int pixels)).ok ∧
    (Rules.acceptableLarge (int w) (int h) (int pixels)).value = Rules.acceptableLarge w h pixels
  addFrame : ∀ sum canvas part most, sum ≤ most + 1 → canvas ≤ 2 ^ 26 → part ≤ canvas → most ≤ 2 ^ 29 →
    (Rules.addFrame (int sum) (int canvas) (int part) (int most)).ok ∧
    (Rules.addFrame (int sum) (int canvas) (int part) (int most)).value = Rules.addFrame sum canvas part most
  acceptableFrames : ∀ frames pixels results, anyInt frames → anyInt pixels → anyInt results →
    (Rules.acceptableFrames (int frames) (int pixels) (int results)).ok ∧
    (Rules.acceptableFrames (int frames) (int pixels) (int results)).value = Rules.acceptableFrames frames pixels results
  acceptablePictures : ∀ frames w h outW outH, anyInt frames → aSource w → aSource h → aSource outW → aSource outH →
    (Rules.acceptablePictures (int frames) (int w) (int h) (int outW) (int outH)).ok ∧
    (Rules.acceptablePictures (int frames) (int w) (int h) (int outW) (int outH)).value =
      Rules.acceptablePictures frames w h outW outH
  bounded : ∀ side bound, anyInt side → anyInt bound →
    (Rules.bounded (int side) (int bound)).ok ∧ (Rules.bounded (int side) (int bound)).value = Rules.bounded side bound
  fitWidth : ∀ w h x y, aSource w → aSource h → aSource x → aSource y →
    (Rules.fitWidth (int w) (int h) (int x) (int y)).ok ∧
    (Rules.fitWidth (int w) (int h) (int x) (int y)).value = Rules.fitWidth w h x y
  fitHeight : ∀ w h x y, aSource w → aSource h → aSource x → aSource y →
    (Rules.fitHeight (int w) (int h) (int x) (int y)).ok ∧
    (Rules.fitHeight (int w) (int h) (int x) (int y)).value = Rules.fitHeight w h x y
  partSide : ∀ w h x y, aSource w → aSource h → aSide x → aSide y →
    (Rules.partSide (int w) (int h) (int x) (int y)).ok ∧
    (Rules.partSide (int w) (int h) (int x) (int y)).value = Rules.partSide w h x y
  partBegins : ∀ side part place, aSource side → part ≤ side → place ≤ 65536 →
    (Rules.partBegins (int side) (int part) (int place)).ok ∧
    (Rules.partBegins (int side) (int part) (int place)).value = Rules.partBegins side part place
  leastSamples : ∀ w h outW outH, aSource w → aSource h → aSource outW → aSource outH →
    (Rules.leastSamples (int w) (int h) (int outW) (int outH)).ok ∧
    (Rules.leastSamples (int w) (int h) (int outW) (int outH)).value = Rules.leastSamples w h outW outH
  nextSamples : ∀ least, anyInt least →
    (Rules.nextSamples (int least)).ok ∧ (Rules.nextSamples (int least)).value = Rules.nextSamples least
  reduced : ∀ side samples, aSource side → samples ≤ 8 →
    (Rules.reduced (int side) (int samples)).ok ∧
    (Rules.reduced (int side) (int samples)).value = Rules.reduced side samples
  padding : ∀ side samples, aSource side → samples ≤ 8 →
    (Rules.padding (int side) (int samples)).ok ∧
    (Rules.padding (int side) (int samples)).value = Rules.padding side samples
  resizable : ∀ w h outW outH orientation padX padY, anyInt w → anyInt h → anyInt outW → anyInt outH →
    anyInt orientation → anyInt padX → anyInt padY →
    (Rules.resizable (int w) (int h) (int outW) (int outH) (int orientation) (int padX) (int padY)).ok ∧
    (Rules.resizable (int w) (int h) (int outW) (int outH) (int orientation) (int padX) (int padY)).value =
      Rules.resizable w h outW outH orientation padX padY
  largestFrame : ∀ w h, aSource w → aSource h →
    (Rules.largestFrame (int w) (int h)).ok ∧ (Rules.largestFrame (int w) (int h)).value = Rules.largestFrame w h

/- ---- What malloc() does ---- -/

/- Allocator.lean has the algorithms of malloc(), free() and realloc() as programs.
   test/memory.test.mjs makes the same random calls there and in raster.wasm, and
   compares all addresses and failures. What follows is about these programs. -/

/-- A call of the code -/
inductive Call
  /-- malloc() or calloc() -/
  | request (bytes : Nat)
  /-- memalign(), for an address that is a multiple of 16 -/
  | aligned (bytes : Nat)
  | free (address : Nat)
  | reallocate (address bytes : Nat)

/-- The answer, which is the address of a block or none, and the heap afterwards -/
def Call.run (h : Heap) : Call → Option Nat × Heap
  | .request bytes => h.request 8 bytes
  | .aligned bytes => h.request 16 bytes
  | .free address => (none, h.free address)
  | .reallocate address bytes => h.reallocate address bytes

/-- How much the code asks for -/
def Call.bytes : Call → Nat
  | .request bytes | .aligned bytes | .reallocate _ bytes => bytes
  | .free _ => 0

/-- A moment of a conversion: the heap, and the blocks that count, with the newest one
    first -/
structure Moment where
  heap : Heap
  counted : List Block

/-- Each block counts with 40 bytes more than the code asked for. -/
def Moment.sum (m : Moment) : Nat := (m.counted.map fun block => block.bytes + 40).sum

/-- A call that gets memory adds a block. It counts until it is free and all newer ones
    are free as well. So a large block which is free again still counts as long as a
    small one from later is in use, because the memory in front of that one could be
    lost. realloc() is a new block, and the old one is free. -/
def Moment.next (m : Moment) (call : Call) : Moment :=
  let (answer, heap) := call.run m.heap
  let counted := if answer.isSome then ⟨m.heap.next, call.bytes⟩ :: m.counted else m.counted
  ⟨heap, counted.dropWhile fun block => heap.blocks.all (·.number ≠ block.number)⟩

def Moment.after (m : Moment) (calls : List Call) : Moment := calls.foldl Moment.next m

/-- The largest sum from this moment until all of these calls are done -/
def Moment.peak (m : Moment) : List Call → Nat
  | [] => m.sum
  | call :: rest => max m.sum ((m.next call).peak rest)

/-- A new instance of the module. Its heap starts behind the data and the stack, at a
    multiple of 16, and can grow up to the 64 MiB. memory.test.mjs makes sure that
    firstAddress isn't in front of the real start. -/
def New (m : Moment) : Prop :=
  ∃ first, first % 16 = 0 ∧ first ≤ firstAddress ∧ m = ⟨fresh first memory, []⟩

/-- The parts of a heap, and the address of each one -/
def placed : Nat → List Region → List (Nat × Region)
  | _, [] => []
  | address, r :: rest => (address, r) :: placed (address + r.size) rest

/-- The memory of blocks, whatever the code requests and frees in a new instance -/
structure Allocation : Prop where
  /-- A block gets its own part of the heap, behind the four bytes for its size. So no
      two blocks overlap. -/
  own : ∀ (start : Moment) (calls : List Call) (call : Call) (address : Nat), New start →
    let before := (start.after calls).heap
    let after := (call.run before).2
    (call.run before).1 = some address → address % 8 = 0 ∧
      ∃ part, (address - 4, part) ∈ placed after.first after.regions ∧ part.block = some ⟨before.next, call.bytes⟩
  /-- The parts are large enough for the blocks, and for the sizes at both ends. -/
  room : ∀ (start : Moment) (calls : List Call), New start → ∀ part ∈ (start.after calls).heap.regions, ∀ block,
    part.block = some block → block.bytes + 8 ≤ part.size
  /-- The heap never goes past the end of the memory. -/
  inside : ∀ (start : Moment) (calls : List Call), New start → (start.after calls).heap.finish ≤ memory
  /-- Nothing needs more than what counts: the heap is never larger than the largest sum
      up to now, and 128 bytes. -/
  cost : ∀ (start : Moment) (calls : List Call), New start →
    (start.after calls).heap.finish ≤ start.heap.first + 128 + start.peak calls
  /-- What is over doesn't matter any more. If all blocks are free that the code requested
      since a moment, then not more counts than at that moment, however large they were
      and wherever they had their place. -/
  over : ∀ (start : Moment) (earlier later : List Call), New start →
    let before := start.after earlier
    let now := before.after later
    (∀ block ∈ now.heap.blocks, block.number < before.heap.next) → now.sum ≤ before.sum

/- ---- 64 MiB are enough ---- -/

/- The module has 64 MiB for its data, its stack and all blocks. If the code doesn't get a
   block that it can't do without, the conversion ends with status 413. The claims say for
   which files this never happens.

   A conversion has up to two attempts. The first one takes the fastest way. If a request
   fails there, attempt() in optimizer.mjs starts the careful attempt in a new instance,
   which takes the ways with the least memory. The plans in Rules.lean are for that one.
   They list all blocks that it can't do without.

   Other blocks are optional: the code asks for them, and goes on without them if there is
   no memory. In the careful attempt, these are only the encoders that try to make a frame
   of an animation smaller, add_lossless() and add_lossy() in webp.c. Their blocks are free
   again before the next one that is in the plan, so `Allocation.over` says that they can't
   take its memory away. Everything else that is optional belongs to the first attempt, like
   the lanes and the copies of the reader in jpeg-reader.c, or the lossless and the lossy
   encoder for a still picture.

   Lean can't see whether the C code requests what a plan says. native/test/memory.mjs
   counts the blocks of careful conversions in the same way as `Moment.next`, and compares
   the sum with the plan at each request. test/memory.test.mjs runs conversions in a module
   which has only as much memory as the plan says. -/

/-- A moment when a stage can start. Anything can have happened in this instance, but only
    blocks are left that the plan knows. What comes now counts from zero. -/
def Starts (stage : Stage Nat) (m : Moment) : Prop :=
  (∃ start calls, New start ∧ m = ⟨(start.after calls).heap, []⟩) ∧
  m.heap.blocks.length ≤ numberOf stage.left ∧ (m.heap.blocks.map Block.bytes).sum ≤ bytesOf stage.left

/-- The memory is enough for a stage: whatever the code did since it started, a request
    gets its memory if the plan has room for it. This means that the sum with this request
    isn't larger than the most that counts in the plan, and that the plan has a block of
    this size or a larger one. For an address that is a multiple of 16, both need 8 bytes
    more: planned_aligned() in planned.h has them. -/
def Enough (stage : Stage Nat) : Prop :=
  ∀ (start : Moment) (calls : List Call) (bytes : Nat), Starts stage start →
    let now := start.after calls
    (now.sum + bytes + 40 ≤ stage.most → bytes ≤ stage.largest →
      (now.heap.request 8 bytes).1 ≠ none ∧
      ∀ address, now.heap.has address → (now.heap.reallocate address bytes).1 ≠ none) ∧
    (now.sum + bytes + 48 ≤ stage.most → bytes + 8 ≤ stage.largest → (now.heap.request 16 bytes).1 ≠ none)

/-- The memory is enough for reading a file and resizing its picture. This starts in a new
    instance. The plan isn't empty: it has room for the file and the result at least. -/
structure Reads (source : Nat) (r : Request) (stage : Stage Nat) : Prop where
  enough : Enough stage
  alone : stage.left = []
  room : source + frame r.outW r.outH ≤ stage.most

/-- The memory is enough for writing a file with this many bytes. The plan has the result
    and a color profile, which are left from reading, and room for the file. -/
structure Writes (outW outH bytes : Nat) (stage : Stage Nat) : Prop where
  enough : Enough stage
  left : 2 ≤ numberOf stage.left ∧ frame outW outH + mostProfile ≤ bytesOf stage.left
  room : bytes ≤ stage.most

/-- For which files, results and formats the memory is always enough. The limits are those
    of the first column of the table in docs/api.md. For files with more pixels, up to the
    second column, nothing is claimed: they can end with status 413. The same is true for
    all SVG files, whose layers can need any amount of memory, and for what the modules for
    AVIF and HEIC files need themselves. -/
structure Memories : Prop where
  /- Still pictures. The result has any size that fits into a box, see `Request`. -/
  png : ∀ r : Request, r.Accepted Limit.png.accepted → Reads r.bytes r (readPng r.bytes r.w r.h r.cutW r.cutH r.outW r.outH)
  interlacedPng : ∀ r : Request, r.Accepted Limit.png.always →
    Reads r.bytes r (readInterlacedPng r.bytes r.w r.h r.cutW r.cutH r.outW r.outH)
  /-- By jpeg-reader.c -/
  jpeg : ∀ r : Request, r.Accepted Limit.jpeg.always → Reads r.bytes r (readJpeg r.bytes r.w r.h r.cutW r.cutH r.outW r.outH)
  /-- With more than 128 scans -/
  rareJpeg : ∀ r : Request, r.Accepted Limit.rareJpeg.always →
    Reads r.bytes r (readRareJpeg r.bytes r.w r.h r.cutW r.cutH r.outW r.outH)
  webp : ∀ r : Request, r.Accepted Limit.webpStill.always → Reads r.bytes r (readWebp r.bytes r.w r.h r.cutW r.cutH r.outW r.outH)
  gif : ∀ r : Request, r.Accepted Limit.gifStill.always → Reads r.bytes r (readGif r.bytes r.w r.h r.cutW r.cutH r.outW r.outH)
  bmp : ∀ r : Request, r.Accepted Limit.bmp.always → Reads r.bytes r (readBmp r.bytes r.w r.h r.cutW r.cutH r.outW r.outH)
  /-- With one frame -/
  apng : ∀ r : Request, r.Accepted Limit.apng.always → Reads r.bytes r (readApng r.bytes r.w r.h r.cutW r.cutH r.outW r.outH)
  /-- The strips or tiles of a TIFF file can be as large as its picture. The file needs one
      of the decoders. Its pixels have up to 16 bytes, like four samples with floating
      point. Nothing is claimed for JPEG data with a part for each sample. -/
  tiffRows : ∀ (r : Request) (partH depth : Nat), r.Accepted Limit.tiff.always →
    acceptable r.w partH Limit.tiff.always = 1 → depth ≤ 16 → ∀ decoder ∈ tiffDecoders r.bytes r.w partH depth,
    Reads r.bytes r (readTiffRows r.bytes r.w r.h r.cutW r.cutH r.outW r.outH depth decoder)
  tiffWhole : ∀ (r : Request) (partW partH depth : Nat), r.Accepted Limit.tiff.always →
    acceptable partW partH Limit.tiff.always = 1 → depth ≤ 16 →
    ∀ decoder ∈ tiffPlanes r.bytes partW partH depth :: tiffDecoders r.bytes partW partH depth,
    Reads r.bytes r (readTiffWhole r.bytes r.w r.h r.cutW r.cutH r.outW r.outH partW depth decoder)
  /-- Strips of JPEG data that become a file -/
  tiffJpeg : ∀ r : Request, r.Accepted Limit.tiff.always → Reads r.bytes r (readTiffJpeg r.bytes r.w r.h r.cutW r.cutH r.outW r.outH)
  /-- Pixels from the modules for AVIF and HEIC files -/
  pixels : ∀ r : Request, r.Accepted mostWholePixels → Reads (4 * (r.w * r.h)) r (readPixels r.w r.h r.cutW r.cutH r.outW r.outH)
  /- Animations, which are written while they are read -/
  gifMovie : ∀ r : Request, r.Accepted Limit.gif.always → Reads r.bytes r (gifMovie r.bytes r.w r.h r.cutW r.cutH r.outW r.outH)
  webpMovie : ∀ r : Request, r.Accepted Limit.webp.always → Reads r.bytes r (webpMovie r.bytes r.w r.h r.cutW r.cutH r.outW r.outH)
  apngMovie : ∀ r : Request, r.Accepted Limit.apng.always → Reads r.bytes r (apngMovie r.bytes r.w r.h r.cutW r.cutH r.outW r.outH)
  pixelMovie : ∀ r : Request, r.Accepted mostRarePixels → Reads (4 * (r.w * r.h)) r (pixelMovie r.w r.h r.cutW r.cutH r.outW r.outH)
  /- Animations whose frames go to another module -/
  gifPictures : ∀ r : Request, r.Accepted Limit.gif.always →
    Reads r.bytes r (gifPictures r.bytes r.w r.h r.cutW r.cutH r.outW r.outH)
  webpPictures : ∀ r : Request, r.Accepted Limit.webp.always →
    Reads r.bytes r (webpPictures r.bytes r.w r.h r.cutW r.cutH r.outW r.outH)
  apngPictures : ∀ r : Request, r.Accepted Limit.apng.always →
    Reads r.bytes r (apngPictures r.bytes r.w r.h r.cutW r.cutH r.outW r.outH)
  /- Files of any accepted size. No file from the simple writers for WebP and PNG is larger
     than `rawFile`. -/
  writeWebp : ∀ outW outH bytes : Nat, aSide outW → aSide outH → outW * outH ≤ mostResult →
    bytes ≤ rawFile outW outH → Writes outW outH bytes (writeWebp outW outH bytes)
  writePng : ∀ outW outH bytes : Nat, aSide outW → aSide outH → outW * outH ≤ mostResult →
    bytes ≤ rawFile outW outH → Writes outW outH bytes (writePng outW outH bytes)
  /-- Nobody has proven that no JPEG file is larger. The largest one that we have seen has
      19.4 million bytes: noise at the largest size and the highest quality. -/
  writeJpeg : ∀ outW outH bytes : Nat, aSide outW → aSide outH → outW * outH ≤ mostResult →
    bytes ≤ mostJpegFile → Writes outW outH bytes (writeJpeg outW outH bytes)
  /-- Pixels for the modules that write other formats -/
  writePixels : ∀ outW outH : Nat, aSide outW → aSide outH → outW * outH ≤ mostResult →
    Writes outW outH 0 (writePixels outW outH)
  /-- `Enough` isn't true for any plan. A block that is as large as the whole memory can't
      have a place. -/
  notAny : ¬ Enough ⟨[], [⟨[⟨1, memory⟩], []⟩]⟩

/- ---- Weights ---- -/

/- The tables of weights have the same number of pairs for each new column or row: the most
   that one of them needs. lanczos.c, areas.c and planes.c also make sure that these are no
   more than the plans have room for. These claims say that this limit is never passed, so
   that no weight is lost. A new sample is as long as num / den old ones, and num / den
   rounded down is what the rules get. native/test/weights.c compares the tables themselves
   with exact weights. -/

structure Weights : Prop where
  /-- areas_window() in areas.c has at most so many old samples for a new one. A pair has at
      least one of them. -/
  areas : ∀ i old new : Nat, 0 < new → ((i + 1) * old + new - 1) / new - i * old / new ≤ areaEach (old / new)
  /-- The kernel of lanczos_window() reaches three new samples to both sides of its center.
      All places are multiples of 1 / unit here. The code calculates them with doubles, so
      each end can be wrong, by less than 3 / den. The real error is below 2 ^ -30, and den
      is below 2 ^ 20. There can be up to two more old samples: one at the start so that it's
      even, or one at each end of the picture where a block lacks a part. -/
  lanczos : ∀ (num den unit : Nat) (center radius wrong first last : Int) (more : Nat), 0 < unit → den ≤ num → 0 < den →
    radius * den = 3 * num * unit → wrong * den < 3 * unit →
    center - radius - wrong ≤ unit * first → unit * last ≤ center + radius + wrong → more ≤ 2 →
    (last - first + 1 + more + 1) / 2 ≤ (lanczosEach (num / den) : Nat)
  /-- Two new samples with a table together. The second one is a step behind the first one. -/
  twos : ∀ (num den unit : Nat) (center radius step wrong first last : Int) (more : Nat), 0 < unit → den ≤ num → 0 < den →
    radius * den = 3 * num * unit → step * den = num * unit → wrong * den < 3 * unit →
    center - radius - wrong ≤ unit * first → unit * last ≤ center + step + radius + wrong → more ≤ 2 →
    (last - first + 1 + more + 1) / 2 ≤ (twosEach (num / den) : Nat)
  /-- The kernel isn't shorter if the new samples are smaller than the old ones. That happens
      for colors. -/
  short : ∀ (unit : Nat) (center step wrong first last : Int), 0 < unit → 0 ≤ step → step ≤ unit → 2 * wrong < unit →
    center - 3 * unit - wrong ≤ unit * first →
    (unit * last ≤ center + 3 * unit + wrong → (last - first + 1 + 1 + 1) / 2 ≤ (lanczosEach 0 : Nat)) ∧
    (unit * last ≤ center + step + 3 * unit + wrong → (last - first + 1 + 1 + 1) / 2 ≤ (twosEach 0 : Nat))

/- ---- The size of an animation ---- -/

/- An animation that has more than 12 MiB ends with status 413: see start_frame() in webp.c,
   and png_movie_add() in png-writer.c. The claims say when this can't happen, however little
   the frames compress. The bounds are those of `Format.most` in Spec/Limits.lean.

   movie_add() compares the frames of a careful attempt with largestFrame(), and writes
   those that are larger in the simple way. In the first attempt, some lossy frames wait
   together for their encoder, and their size is only known when their pixels are gone. If
   the file gets too large with them, start_frame() asks for the careful attempt. -/

/-- A frame of w × h pixels that is written in the simple way: the header of the frame, the
    one of its chunk, the picture, and a byte that makes the size even -/
def plainFrame (w h : Nat) : Nat := frameHeader + 8 + (4 * w * h + plainHead) + 1

/-- The most that deflate.c writes for this many bytes. It cuts them into blocks. Each one but
    the last has at least 1000 bytes, and is stored as it is if codes don't make it smaller.
    That takes up to 6 bytes more. The stream has a header and a checksum. -/
def stored (bytes : Nat) : Nat := bytes + 6 * (bytes / 1000 + 1) + 6

/-- A frame in an animated PNG file, whose rows have a byte in front of their pixels: a
    chunk of 38 bytes that describes it, and one with the data, which has 16 bytes more.
    native/test/png-writer.c and test/memory.test.mjs compare both sizes with frames of
    noise. -/
def storedFrame (w h : Nat) : Nat := 38 + stored ((4 * w + 1) * h) + 16

/-- The bytes of all frames, whose sides are given -/
def together (size : Nat → Nat → Nat) (frames : List (Nat × Nat)) : Nat := (frames.map fun (w, h) => size w h).sum

structure Movies : Prop where
  webpFrame : ∀ w h : Nat, plainFrame w h ≤ largestFrame w h
  /-- There is always room for a WebP file with this many pixels in all of its frames, see
      docs/api.md. -/
  enough : ∀ frames w h : Nat, frames ≤ mostFrames → frames * (w * h) ≤ 3000000 →
    frames * largestFrame w h + mostProfile + 1024 ≤ mostMovie
  pngFrame : ∀ w h : Nat, storedFrame w h ≤ (4 * w + 1) * h * 101 / 100 + 256
  /-- The frames of an animation have parts of its canvas. The whole file fits if there is
      room for as many pictures of the whole canvas, the color profile and 1024 bytes more. A
      WebP file has 44 bytes in front of the first frame, and a chunk with the profile. -/
  webp : ∀ (frames : List (Nat × Nat)) (w h profile : Nat), (∀ f ∈ frames, f.1 ≤ w ∧ f.2 ≤ h) →
    frames.length * largestFrame w h + profile + 1024 ≤ mostMovie →
    44 + together largestFrame frames + (8 + profile + 1) ≤ mostMovie
  /-- A PNG file has 65 bytes besides the frames, and no profile. -/
  png : ∀ (frames : List (Nat × Nat)) (w h : Nat), (∀ f ∈ frames, f.1 ≤ w ∧ f.2 ≤ h) →
    frames.length * ((4 * w + 1) * h * 101 / 100 + 256) + 1024 ≤ mostMovie →
    65 + together storedFrame frames ≤ mostMovie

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

/- ---- Pieces of an output ---- -/

/- The list follows the links from the first piece. Even empty pieces and those
   kept for later by output_rewind() own their blocks. A place is in a piece
   after a prefix of this list. It is valid only as long as that prefix and the
   bytes before the place stay. native/test/output.c compares the linked file
   with a flat array. The correspondence of the C pointers with this list is
   still an obligation of the code. -/

structure Piece where
  header : Block
  separate : Option Block
  room : Nat
  data : Bytes

/-- A piece has five 32-bit fields. Its data can follow them, or have a block
    of its own. Discarding bytes at the start can leave some room unused. -/
def Piece.fits (p : Piece) : Prop :=
  p.data.length ≤ p.room ∧ match p.separate with
    | none => 20 + p.room ≤ p.header.bytes
    | some b => 20 ≤ p.header.bytes ∧ p.room ≤ b.bytes

def Piece.blocks (p : Piece) : List Block := p.header :: p.separate.toList

/-- Each block counts once. The other blocks can belong to any other part of
    the conversion. Their order on the heap does not matter. -/
def Live (ps : List Piece) (m : Moment) : Prop :=
  (∀ p ∈ ps, p.fits) ∧ ∃ other, (ps.flatMap Piece.blocks ++ other).Perm m.heap.blocks

def fileBytes (ps : List Piece) : Bytes := ps.flatMap Piece.data

/-- The number of the byte at a place, as in output_end() and copy_part(). -/
def position (past : List Piece) (offset : Nat) : Nat := (fileBytes past).length + offset

/-- Subtraction of two uint32_t positions, even when the source is earlier. -/
def distance32 (source from_ : Nat) : Nat := (2 ^ 32 + source - from_) % 2 ^ 32

structure Pieces : Prop where
  /-- piece_at(). The heap includes the head and any separate block. -/
  pieceAt : ∀ ps m, Live ps m → ∀ p ∈ ps,
    20 + (if p.separate.isSome then p.room else 0) ≤ (m.heap.blocks.map Block.bytes).sum
  /-- fits_memory(). The last piece has used bytes and room for n more.
      For a separate block just taken over, used is zero. -/
  fitsMemory : ∀ start calls past p rest, New start → Live (past ++ p :: rest) (start.after calls) →
    ∀ used n, used + n ≤ p.room → (position past used + n) % 2 ^ 32 ≥ position past used
  /-- pieces_left(). The copy has followed one link per step, even for
      pieces without bytes. It can have reached the end of the list. -/
  piecesLeft : ∀ start calls past rest, New start → Live (past ++ rest) (start.after calls) →
    0 < (2 ^ 32 - 1) / 20 - past.length
  /-- source_at(). When the byte is in the suffix of the piece that starts
      at the given place, it is the same byte as in the whole file. -/
  sourceAt : ∀ start calls past p rest, New start → Live (past ++ p :: rest) (start.after calls) →
    ∀ offset source, offset ≤ p.data.length →
    let bytes := fileBytes (past ++ p :: rest)
    let d := distance32 source (position past offset)
    source < bytes.length → d < p.data.length - offset →
      source = position past (offset + d) ∧ bytes[source]? = p.data[offset + d]?
  /-- After the part of a piece still to copy, the next byte is the first
      one in the next piece. Going past an empty piece counts as a step too. -/
  advance : ∀ (past : List Piece) (p : Piece) offset, offset ≤ p.data.length →
    position past offset + (p.data.length - offset) = position (past ++ [p]) 0 ∧
    (past ++ [p]).length = past.length + 1

/- ---- All of them ---- -/

/-- Everything that is proven, see All.lean -/
structure All : Prop where
  sizes : Sizes
  exact : Exact
  allocation : Allocation
  memories : Memories
  weights : Weights
  movies : Movies
  smaller : Smaller
  dictionary : Dictionary
  pieces : Pieces

end Kotsubu.Claims
