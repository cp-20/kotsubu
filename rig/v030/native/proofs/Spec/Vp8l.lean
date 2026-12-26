import Spec.Files

/-! # Lossless WebP pictures (VP8L)

RFC 9649, section 3. All numbers of sections and tables are from there. Google
publishes the same text as "Specification for WebP Lossless Bitstream".

A picture goes through up to four transforms, which make its pixels easier to
compress. What is left is a stream of pixels, of copies of earlier pixels, and of
colors from a small cache, written with prefix codes. The data of the transforms
are small pictures, stored in the same way.

This file has the parts in the order of the document: how to undo the
transforms, what an image consists of, prefix codes, and then how all of this
follows each other in a file. -/

namespace Kotsubu.Spec.Vp8l

/- ---- 3.2: Bits ---- -/

/-- Something that reads bits. It gets the file and the place of the next bit,
    and gives the place behind the last one that it has read. -/
abbrev Bits := ReaderT File (StateT Nat Read)

/-- ReadBits(n): the next n bits. The lowest one comes first, in each byte and in
    the number. -/
def readBits (n : Nat) : Bits Nat := fun f i => do return (← lowBits f i n, i + n)

/- ---- 3.5.1: Predictor transform ---- -/

/-- DIV_ROUND_UP -/
def divRoundUp (num den : Nat) : Nat := (num + den - 1) / den

/-- The color whose components are all calculated in the same way. The function
    gets what takes one component from a color. -/
def each (value : (Color → UInt8) → UInt8) : Color := ⟨value (·.r), value (·.g), value (·.b), value (·.a)⟩

/-- The sum of each component. Only its lowest 8 bits stay. -/
def add (p q : Color) : Color := each fun of => of p + of q

/-- Clamp: the nearest number from 0 to 255 -/
def clampByte (a : Int) : UInt8 := (max 0 (min 255 a)).toNat.toUInt8

def average2 (p q : Color) : Color := each fun of => (((of p).toNat + (of q).toNat) / 2).toUInt8

/-- L or T, whichever is closer to L + T - TL if we add the differences of all
    components, and T if both are equally close -/
def select (L T TL : Color) : Color :=
  let far (c : Color) : Nat :=
    let part (of : Color → UInt8) : Nat :=
      ((of L).toNat + (of T).toNat - (of TL).toNat - (of c).toNat : Int).natAbs
    part (·.a) + part (·.r) + part (·.g) + part (·.b)
  if far L < far T then L else T

def clampAddSubtractFull (a b c : Color) : Color :=
  each fun of => clampByte ((of a).toNat + (of b).toNat - (of c).toNat)

/-- The division is the one of C, which rounds towards zero. -/
def clampAddSubtractHalf (a b : Color) : Color :=
  each fun of => clampByte ((of a).toNat + ((of a).toNat - (of b).toNat : Int).tdiv 2)

/-- What a prediction mode gives for a pixel, from the pixels to its left, above
    it, above to the right and above to the left (table 2) -/
def predict (mode : Nat) (L T TR TL : Color) : Color :=
  match mode with
  | 0 => ⟨0, 0, 0, 255⟩
  | 1 => L
  | 2 => T
  | 3 => TR
  | 4 => TL
  | 5 => average2 (average2 L TR) T
  | 6 => average2 L TL
  | 7 => average2 L T
  | 8 => average2 TL T
  | 9 => average2 T TR
  | 10 => average2 (average2 L TL) (average2 T TR)
  | 11 => select L T TL
  | 12 => clampAddSubtractFull L T TL
  | _ => clampAddSubtractHalf (average2 L T) TL

/-- The predicted value of the next pixel of a picture with w columns, if these
    are all pixels before it. The first pixel, the first row and the first column
    have their own rules. In the last column, the pixel above to the right would
    be outside. The first one of the same row takes its place, and that is also
    the next one in memory. -/
def prediction (w mode : Nat) (done : Array Color) : Color :=
  let i := done.size
  if i = 0 then ⟨0, 0, 0, 255⟩
  else if i < w then done[i - 1]!
  else if i % w = 0 then done[i - w]!
  else predict mode done[i - 1]! done[i - w]! done[i - w + 1]! done[i - w - 1]!

/-- PredictorTransformOutput for all pixels: each one is the sum of its predicted
    value and what the file has. The green component of `modes` is the mode for
    a block with a side of 2^sizeBits pixels. -/
def undoPredictor (sizeBits : Nat) (modes p : Grid Color) : Grid Color :=
  let done := p.values.foldl (init := #[]) fun done residual =>
    let x := done.size % p.w
    let y := done.size / p.w
    let mode := (modes.at (x / 2 ^ sizeBits) (y / 2 ^ sizeBits)).g.toNat
    done.push (add residual (prediction p.w mode done))
  .make p.w p.h fun x y => done[y * p.w + x]!

/- ---- 3.5.2: Color transform ---- -/

/-- Both are signed numbers. Only the lowest 8 bits of the result count. -/
def colorTransformDelta (t c : UInt8) : UInt8 := .ofInt ((t.toInt8.toInt * c.toInt8.toInt) >>> 5)

/-- InverseTransform. The components of an element are red_to_blue (in red),
    green_to_blue (in green) and green_to_red (in blue). -/
def undoColorPixel (element p : Color) : Color :=
  let red := p.r + colorTransformDelta element.b p.g
  let blue := p.b + colorTransformDelta element.g p.g + colorTransformDelta element.r red
  ⟨red, p.g, blue, p.a⟩

def undoColor (sizeBits : Nat) (elements p : Grid Color) : Grid Color :=
  .make p.w p.h fun x y => undoColorPixel (elements.at (x / 2 ^ sizeBits) (y / 2 ^ sizeBits)) (p.at x y)

/- ---- 3.5.3: Subtract green transform ---- -/

/-- AddGreenToBlueAndRed -/
def addGreen (p : Color) : Color := ⟨p.r + p.g, p.g, p.b + p.g, p.a⟩

/- ---- 3.5.4: Color indexing transform ---- -/

/-- width_bits for a table with this number of colors (table 3). A pixel of the
    file has the numbers of 2^width_bits colors. -/
def widthBits (colors : Nat) : Nat :=
  if colors ≤ 2 then 3 else if colors ≤ 4 then 2 else if colors ≤ 16 then 1 else 0

/-- The color table. The file has the difference of each color to the one before. -/
def colorTable (differences : List Color) : Array Color :=
  ((differences.scanl add ⟨0, 0, 0, 0⟩).drop 1).toArray

/-- Replace numbers by their colors in a picture with w columns. The numbers are in
    the green component, and the one of the leftmost pixel is in the lowest bits.
    A number behind the end of the table means transparent black. -/
def undoColorIndexing (table : Array Color) (w : Nat) (p : Grid Color) : Grid Color :=
  let together := 2 ^ widthBits table.size
  let bits := 8 / together
  .make w p.h fun x y =>
    let green := (p.at (x / together) y).g.toNat
    table[green / 2 ^ (bits * (x % together)) % 2 ^ bits]?.getD ⟨0, 0, 0, 0⟩

/- ---- 3.5: Transforms ---- -/

/-- A transform with its data (table 1) -/
inductive Transform where
  /-- The modes of the blocks, whose sides have 2^sizeBits pixels -/
  | predictor (sizeBits : Nat) (modes : Grid Color)
  /-- The elements of such blocks -/
  | color (sizeBits : Nat) (elements : Grid Color)
  | subtractGreen
  /-- The color table, and the width of the picture with these colors -/
  | colorIndexing (table : Array Color) (w : Nat)

/-- The picture as it was before the encoder used this transform -/
def Transform.undo (p : Grid Color) : Transform → Grid Color
  | predictor sizeBits modes => undoPredictor sizeBits modes p
  | color sizeBits elements => undoColor sizeBits elements p
  | subtractGreen => p.map addGreen
  | colorIndexing table w => undoColorIndexing table w p

/- ---- 3.6.2.2: Lengths and distances ---- -/

/-- The length or distance that begins with this prefix code (table 4). The rest
    of it has no code. -/
def readValue (prefixCode : Nat) : Bits Nat := do
  if prefixCode < 4 then return prefixCode + 1
  let extraBits := (prefixCode - 2) / 2
  let offset := (2 + prefixCode % 2) * 2 ^ extraBits
  return offset + (← readBits extraBits) + 1

/-- The smallest and the largest value of a prefix code: only zeros or ones follow -/
def values (prefixCode : Nat) : List Nat :=
  ([0, 255] : List UInt8).map fun b => match readValue prefixCode ⟨.replicate 3 b⟩ 0 with
    | .ok (value, _) => value
    | .error _ => 0

-- The lines of table 4. For code 23 it says 3072, but that belongs to code 22.
#guard [0, 1, 2, 3, 4, 5, 6, 7].map values = [[1, 1], [2, 2], [3, 3], [4, 4], [5, 6], [7, 8], [9, 12], [13, 16]]
#guard [23, 38, 39].map values = [[3073, 4096], [524289, 786432], [786433, 1048576]]
-- The values of a code begin where those of the code before end.
#guard (List.range 39).all fun code => (values code)[1]! + 1 = (values (code + 1))[0]!

/- ---- 3.6.2.2.1: Distance mapping ---- -/

/-- The distance codes from 1 to 120 are pixels nearby: this many columns to the
    left, and this many rows above. -/
def distanceMap : List (Int × Int) := [
  (0, 1),  (1, 0),  (1, 1),  (-1, 1), (0, 2),  (2, 0),  (1, 2),
  (-1, 2), (2, 1),  (-2, 1), (2, 2),  (-2, 2), (0, 3),  (3, 0),
  (1, 3),  (-1, 3), (3, 1),  (-3, 1), (2, 3),  (-2, 3), (3, 2),
  (-3, 2), (0, 4),  (4, 0),  (1, 4),  (-1, 4), (4, 1),  (-4, 1),
  (3, 3),  (-3, 3), (2, 4),  (-2, 4), (4, 2),  (-4, 2), (0, 5),
  (3, 4),  (-3, 4), (4, 3),  (-4, 3), (5, 0),  (1, 5),  (-1, 5),
  (5, 1),  (-5, 1), (2, 5),  (-2, 5), (5, 2),  (-5, 2), (4, 4),
  (-4, 4), (3, 5),  (-3, 5), (5, 3),  (-5, 3), (0, 6),  (6, 0),
  (1, 6),  (-1, 6), (6, 1),  (-6, 1), (2, 6),  (-2, 6), (6, 2),
  (-6, 2), (4, 5),  (-4, 5), (5, 4),  (-5, 4), (3, 6),  (-3, 6),
  (6, 3),  (-6, 3), (0, 7),  (7, 0),  (1, 7),  (-1, 7), (5, 5),
  (-5, 5), (7, 1),  (-7, 1), (4, 6),  (-4, 6), (6, 4),  (-6, 4),
  (2, 7),  (-2, 7), (7, 2),  (-7, 2), (3, 7),  (-3, 7), (7, 3),
  (-7, 3), (5, 6),  (-5, 6), (6, 5),  (-6, 5), (8, 0),  (4, 7),
  (-4, 7), (7, 4),  (-7, 4), (8, 1),  (8, 2),  (6, 6),  (-6, 6),
  (8, 3),  (5, 7),  (-5, 7), (7, 5),  (-7, 5), (8, 4),  (6, 7),
  (-6, 7), (7, 6),  (-7, 6), (8, 5),  (7, 7),  (-7, 7), (8, 6),
  (8, 7)]

-- These are all pixels up to 8 columns to the left, 7 to the right and 7 rows
-- above that come before the current one. The closest ones are first. Among
-- equally close ones those in closer columns are first, and then left ones.
#guard
  let near := (List.range 8).flatMap fun (y : Nat) => (List.range 16).map fun (x : Nat) => ((x : Int) - 7, (y : Int))
  let order (p : Int × Int) := (p.1 * p.1 + p.2 * p.2) * 100 + 2 * p.1.natAbs + (if p.1 < 0 then 1 else 0)
  distanceMap = (near.filter fun (x, y) => y > 0 ∨ x > 0).mergeSort fun p q => order p ≤ order q

/-- How many pixels before the current one a copy begins, in a picture with w
    columns -/
def distanceOf (w distanceCode : Nat) : Nat :=
  if distanceCode > 120 then distanceCode - 120
  else
    let (x, y) := distanceMap[distanceCode - 1]!
    (max 1 (x + y * w)).toNat

/- ---- 3.6.2.3: Color cache ---- -/

/-- color_cache_size. We write 0 for color_cache_code_bits if there is no cache. -/
def cacheSize (cacheBits : Nat) : Nat := if cacheBits = 0 then 0 else 2 ^ cacheBits

/-- A pixel as a number of 32 bits (3.2) -/
def argb (c : Color) : Nat := ((c.a.toNat * 256 + c.r.toNat) * 256 + c.g.toNat) * 256 + c.b.toNat

/-- The place of a color in the cache -/
def cacheIndex (cacheBits : Nat) (c : Color) : Nat := 0x1e35a7bd * argb c % 2 ^ 32 / 2 ^ (32 - cacheBits)

/- ---- 3.7.2.1: Prefix codes ---- -/

/-- A prefix code is a binary tree: a symbol, or what follows after a 0 and after
    a 1. -/
inductive Code where
  | symbol (s : Nat)
  | next (zero one : Code)
  deriving Repr, DecidableEq, Inhabited

/-- Read a symbol. If a code has only one, it takes no bits. -/
def Code.read : Code → Bits Nat
  | symbol s => pure s
  | next zero one => do if (← readBits 1) = 0 then zero.read else one.read

/-- The symbols that have a code, with the lengths of their codes. The document
    calls the codes canonical, as those of DEFLATE (RFC 1951, 3.2.2): shorter codes
    come first, and among codes of the same length smaller symbols. -/
def leaves (lengths : List Nat) : List (Nat × Nat) :=
  (List.range 15).flatMap fun n => lengths.zipIdx.filter fun (length, _) => length = n + 1

/-- The tree whose leaves have these depths, from left to right, if we are in this
    depth already. It gives also the leaves which are left. Codes have up to 15
    bits, so there are never more than 15 `levels` left. -/
def tree : (levels depth : Nat) → List (Nat × Nat) → Option (Code × List (Nat × Nat))
  | _, _, [] => none
  | levels, depth, (length, s) :: rest =>
    if length = depth then some (.symbol s, rest)
    else match levels with
      | 0 => none
      | levels + 1 => do
        let (zero, rest) ← tree levels (depth + 1) ((length, s) :: rest)
        let (one, rest) ← tree levels (depth + 1) rest
        return (.next zero one, rest)

/-- The code whose symbols 0, 1, 2, ... have codes of these lengths, where 0 means
    that there is none. The tree has to be complete, but a single symbol is
    complete too.

    The document marks a single symbol with the length 1. Decoders take any other
    length for the same, so we do that too. -/
def codeOf (lengths : List Nat) : Read Code :=
  match leaves lengths with
  | [(_, s)] => return .symbol s
  | leaves => match tree 15 0 leaves with
    | some (code, []) => return code
    | _ => .error (.damaged "a prefix code is a complete binary tree")

-- The example of RFC 1951, 3.2.2: 00, 010, 011, 100, 101, 110, 1110 and 1111
#guard (codeOf [3, 3, 3, 3, 3, 2, 4, 4]).toOption = some
  (.next (.next (.symbol 5) (.next (.symbol 0) (.symbol 1)))
    (.next (.next (.symbol 2) (.symbol 3)) (.next (.symbol 4) (.next (.symbol 6) (.symbol 7)))))
#guard (codeOf [0, 0, 1]).toOption = some (.symbol 2)
#guard [[], [0, 0], [1, 2], [1, 1, 1], [2, 2, 2], [1, 2, 3, 3, 3]].all fun lengths => (codeOf lengths).toOption = none

/-- 3.7.2.1.1: one or two symbols, whose codes have one bit. Two equal ones are
    allowed, and count as a single one.

    Eight bits can also have the number of a symbol that doesn't exist: there are only
    40 for distances. Such a code is wrong, even if no pixel needs it. Most decoders
    don't notice. -/
def readSimpleCode (size : Nat) : Bits Code := do
  let numSymbols := (← readBits 1) + 1
  let isFirst8Bits ← readBits 1
  let first ← readBits (1 + 7 * isFirst8Bits)
  let symbols ← if numSymbols = 2 then pure [first, ← readBits 8] else pure [first]
  rule "the symbols of a prefix code belong to its alphabet" (symbols.all (· < size))
  codeOf ((List.range size).map fun s => if symbols.contains s then 1 else 0)

def kCodeLengthCodeOrder : List Nat := [17, 18, 0, 1, 2, 3, 4, 5, 16, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

#guard kCodeLengthCodeOrder.isPerm (List.range 19)

/-- The lengths of the codes of `left` symbols. At most `maxSymbol` numbers follow,
    and the symbols behind them have no code. `last` is the last length that isn't
    zero. max_symbol counts these numbers, and not the symbols, as all decoders
    and encoders do. -/
def readLengths (lengthCode : Code) : (maxSymbol left last : Nat) → Bits (List Nat)
  | 0, left, _ => return .replicate left 0
  | _, 0, _ => return []
  | maxSymbol + 1, left, last => do
    let (count, length) ← match ← lengthCode.read with
      | 16 => pure (3 + (← readBits 2), last)
      | 17 => pure (3 + (← readBits 3), 0)
      | 18 => pure (11 + (← readBits 7), 0)
      | length => pure (1, length)
    rule "repeated lengths end inside of the alphabet" (count ≤ left)
    let rest ← readLengths lengthCode maxSymbol (left - count) (if length = 0 then last else length)
    return .replicate count length ++ rest

/-- 3.7.2.1.2 -/
def readNormalCode (size : Nat) : Bits Code := do
  let numCodeLengths := 4 + (← readBits 4)
  let codeLengthCodeLengths ← (kCodeLengthCodeOrder.take numCodeLengths).mapM fun s => return (s, ← readBits 3)
  let maxSymbol ← if (← readBits 1) = 0 then pure size else
    let lengthNBits := 2 + 2 * (← readBits 3)
    pure (2 + (← readBits lengthNBits))
  rule "max_symbol isn't larger than the alphabet" (maxSymbol ≤ size)
  let lengthCode ← codeOf ((List.range 19).map fun s => (codeLengthCodeLengths.lookup s).getD 0)
  codeOf (← readLengths lengthCode maxSymbol size 8)

/-- A prefix code for the symbols below `size` -/
def readCode (size : Nat) : Bits Code := do
  if (← readBits 1) = 1 then readSimpleCode size else readNormalCode size

/-- A prefix code group. The first code is for green, but also for lengths of
    copies and for the color cache. -/
structure Group where
  green : Code
  red : Code
  blue : Code
  alpha : Code
  distance : Code
  deriving Inhabited

def readGroup (cacheBits : Nat) : Bits Group := do
  let green ← readCode (256 + 24 + cacheSize cacheBits)
  let red ← readCode 256
  let blue ← readCode 256
  let alpha ← readCode 256
  let distance ← readCode 40
  return { green, red, blue, alpha, distance }

/- ---- 3.7.2.3: Pixels ---- -/

/-- What all pixels of an image need: its size, its cache and the codes for the
    pixel in column x of row y -/
structure Coding where
  w : Nat
  h : Nat
  cacheBits : Nat
  group : (x y : Nat) → Group

/-- The pixels so far, and the colors in the cache -/
structure Decoded where
  pixels : Array Color
  cache : Array Color

/-- One more pixel. Each of them is also written into the cache (3.6.2.3), even if
    it came from there. This only matters if nothing has been written to its
    place before: then it's 0, and belongs to the first place. -/
def Decoded.push (c : Coding) (d : Decoded) (color : Color) : Decoded where
  pixels := d.pixels.push color
  cache := d.cache.setIfInBounds (cacheIndex c.cacheBits color) color

/-- Copies of earlier pixels, one after the other. So the copied part may begin
    in the middle of the copy itself. -/
def Decoded.copy (c : Coding) (d : Decoded) (distance : Nat) : (length : Nat) → Decoded
  | 0 => d
  | length + 1 => (d.push c d.pixels[d.pixels.size - distance]!).copy c distance length

/-- Read the next pixel, or the next copy. -/
def readNext (c : Coding) (d : Decoded) : Bits Decoded := do
  let position := d.pixels.size
  let group := c.group (position % c.w) (position / c.w)
  let s ← group.green.read
  if s < 256 then
    let red ← group.red.read
    let blue ← group.blue.read
    let alpha ← group.alpha.read
    return d.push c ⟨red.toUInt8, s.toUInt8, blue.toUInt8, alpha.toUInt8⟩
  else if s < 256 + 24 then
    let length ← readValue (s - 256)
    let distance := distanceOf c.w (← readValue (← group.distance.read))
    rule "a copy begins inside of the image" (distance ≤ position)
    rule "a copy ends inside of the image" (position + length ≤ c.w * c.h)
    return d.copy c distance length
  else return d.push c d.cache[s - (256 + 24)]!

/-- Read until all pixels are there. Each step gives at least one, so w · h
    `steps` are enough (`readRest_full` in WebpMeaning.lean). -/
def readRest (c : Coding) : (steps : Nat) → Decoded → Bits Decoded
  | 0, d => return d
  | steps + 1, d => do if d.pixels.size < c.w * c.h then readRest c steps (← readNext c d) else return d

def readPixels (c : Coding) : Bits (Grid Color) := do
  let d ← readRest c (c.w * c.h) ⟨#[], .replicate (cacheSize c.cacheBits) ⟨0, 0, 0, 0⟩⟩
  return .make c.w c.h fun x y => d.pixels[y * c.w + x]!

/- ---- 3.8.3: Structure of the image data ---- -/

/-- color-cache-info (3.6.2.3): color_cache_code_bits, or 0 without a cache -/
def readCacheInfo : Bits Nat := do
  if (← readBits 1) = 0 then return 0
  let cacheBits ← readBits 4
  rule "color_cache_code_bits is a number from 1 to 11" (1 ≤ cacheBits ∧ cacheBits ≤ 11)
  return cacheBits

/-- entropy-coded-image: the data of a transform, or an entropy image -/
def readEntropyCodedImage (w h : Nat) : Bits (Grid Color) := do
  let cacheBits ← readCacheInfo
  let group ← readGroup cacheBits
  readPixels { w, h, cacheBits, group := fun _ _ => group }

/-- meta-prefix (3.7.2.2): prefix_bits, and the meta prefix code of each square with 2^prefix_bits
    columns and rows, or none if all pixels have the same codes. It is the number of a group. -/
def readMetaPrefix (w h : Nat) : Bits (Option (Nat × Grid Nat)) := do
  if (← readBits 1) = 0 then return none
  let prefixBits := (← readBits 3) + 2
  let entropyImage ← readEntropyCodedImage (divRoundUp w (2 ^ prefixBits)) (divRoundUp h (2 ^ prefixBits))
  return some (prefixBits, entropyImage.map fun p => p.r.toNat * 256 + p.g.toNat)

/-- meta-prefix and prefix-codes (3.7.2.2): the codes for each pixel. A file has all groups
    up to the largest number, also those that no pixel uses. -/
def readGroups (w h cacheBits : Nat) : Bits (Nat → Nat → Group) := do
  let some (prefixBits, metaPrefixCodes) ← readMetaPrefix w h |
    let group ← readGroup cacheBits
    return fun _ _ => group
  let numPrefixGroups := metaPrefixCodes.values.foldl max 0 + 1
  let groups ← (List.range numPrefixGroups).mapM fun _ => readGroup cacheBits
  let groups := groups.toArray
  return fun x y => groups[metaPrefixCodes.at (x / 2 ^ prefixBits) (y / 2 ^ prefixBits)]!

/-- spatially-coded-image: the main image, which may use different codes for its
    parts -/
def readSpatiallyCodedImage (w h : Nat) : Bits (Grid Color) := do
  let cacheBits ← readCacheInfo
  let group ← readGroups w h cacheBits
  readPixels { w, h, cacheBits, group }

/- ---- 3.8.2: Structure of transforms ---- -/

/-- The data of a transform of this type, for a picture with w columns and h
    rows. It gives also the width of the picture that is left. -/
def readTransform (w h type : Nat) : Bits (Transform × Nat) := do
  match type with
  | 0 =>
    let sizeBits := (← readBits 3) + 2
    let modes ← readEntropyCodedImage (divRoundUp w (2 ^ sizeBits)) (divRoundUp h (2 ^ sizeBits))
    rule "there are 14 prediction modes" (modes.values.all fun p => p.g < 14)
    return (.predictor sizeBits modes, w)
  | 1 =>
    let sizeBits := (← readBits 3) + 2
    let elements ← readEntropyCodedImage (divRoundUp w (2 ^ sizeBits)) (divRoundUp h (2 ^ sizeBits))
    return (.color sizeBits elements, w)
  | 2 => return (.subtractGreen, w)
  | _ =>
    let colorTableSize := (← readBits 8) + 1
    let differences ← readEntropyCodedImage colorTableSize 1
    return (.colorIndexing (colorTable differences.values.toList) w, divRoundUp w (2 ^ widthBits colorTableSize))

/-- optional-transform: all transforms in the order of the file, and the width of
    the picture that is left. Each type is used only once, so there are never more
    than four, and five `steps` are enough (`readTransforms_enough` in
    WebpMeaning.lean). -/
def readTransforms (h : Nat) : (steps : Nat) → (used : List Nat) → (w : Nat) → Bits (List Transform × Nat)
  | 0, _, w => return ([], w)
  | steps + 1, used, w => do
    if (← readBits 1) = 0 then return ([], w)
    let type ← readBits 2
    rule "each transform is used only once" (!used.contains type)
    let (transform, w) ← readTransform w h type
    let (transforms, w) ← readTransforms h steps (type :: used) w
    return (transform :: transforms, w)

/- ---- 3.8.1: Basic structure ---- -/

/-- image-stream: a picture of a known size. The last transform is undone first. -/
def readImageStream (w h : Nat) : Bits (Grid Color) := do
  let (transforms, inner) ← readTransforms h 5 [] w
  let pixels ← readSpatiallyCodedImage inner h
  return transforms.foldr (fun transform p => transform.undo p) pixels

/-- image-header (3.4) and image-stream. The bit alpha_is_used is only a hint, and
    "SHOULD NOT impact decoding": the alpha of a pixel counts in any case. What
    follows behind the last pixel doesn't matter. -/
def readImage : Bits (Grid Color) := do
  rule "lossless data begins with 0x2f" ((← readBits 8) = 0x2f)
  let imageWidth := (← readBits 14) + 1
  let imageHeight := (← readBits 14) + 1
  let _alphaIsUsed ← readBits 1
  rule "version_number is 0" ((← readBits 3) = 0)
  readImageStream imageWidth imageHeight

end Kotsubu.Spec.Vp8l

namespace Kotsubu.Spec

/-- The picture in the data of a VP8L chunk -/
def readVp8l (f : File) : Read Picture := do return (← Vp8l.readImage f 0).1

end Kotsubu.Spec
