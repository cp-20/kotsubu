import Spec.WriterStreams
import Spec.Strict

/-! # The codes a lossless WebP image actually uses

Transform images, the image selecting the groups, and the final image
each have their own tables and pixels. Only the last can switch groups.
Even a symbol taking zero bits counts as one table choice. -/

namespace Kotsubu.Spec.Writer

inductive PictureKind where
  | vp8l
  | alpha (w h : Nat)
  | mask (w h : Nat)

structure Group where
  green : Table
  red : Table
  blue : Table
  alpha : Table
  distance : Table

structure Image where
  /-- From the previous image's last bit, or the start of the chunk,
      up to the first code for the pixels of this image. -/
  header : List Bool
  groups : List Group
  tokens : List Token

private def extraBits (s : Nat) : Nat := if s < 4 then 0 else (s - 2) / 2

def Group.tables (g : Group) (k : Kind) (cache : Nat) : List Alphabet :=
  [⟨k, 280 + Vp8l.cacheSize cache, g.green, fun s =>
     if 256 ≤ s ∧ s < 280 then extraBits (s - 256) else 0⟩,
   ⟨k, 256, g.red, fun _ => 0⟩, ⟨k, 256, g.blue, fun _ => 0⟩,
   ⟨k, 256, g.alpha, fun _ => 0⟩, ⟨k, 40, g.distance, extraBits⟩]

private def sameTree (a : Alphabet) (code : Vp8l.Code) : Read Unit := do
  let tree ← Vp8l.codeOf (listed a.size a.table).toList
  rule "the header gives this tree" (tree = code)

private structure ImageHeader where
  w : Nat
  h : Nat
  cache : Nat
  groups : List Vp8l.Group
  choose : Nat → Nat → Nat
  start : Nat

/-- The tables for a transform or a group map -/
private def smallImage (file : File) (w h i : Nat) : Read ImageHeader := do
  let (cache, i) ← Vp8l.readCacheInfo file i
  let (g, start) ← Vp8l.readGroup cache file i
  return ⟨w, h, cache, [g], fun _ _ => 0, start⟩

private def mainImage (file : File) (w h i : Nat) : Read (List ImageHeader) := do
  let (cache, i) ← Vp8l.readCacheInfo file i
  let (selector, next) ← Vp8l.readMetaPrefix w h file i
  match selector with
  | none =>
    let (g, start) ← Vp8l.readGroup cache file next
    return [⟨w, h, cache, [g], fun _ _ => 0, start⟩]
  | some (bits, grid) =>
    let map ← smallImage file (Vp8l.divRoundUp w (2 ^ bits)) (Vp8l.divRoundUp h (2 ^ bits)) (i + 4)
    let count := grid.values.foldl max 0 + 1
    let readGroups : Vp8l.Bits (List Vp8l.Group) :=
      (List.range count).mapM fun _ => Vp8l.readGroup cache
    let (groups, start) ← readGroups file next
    return [map, ⟨w, h, cache, groups, fun x y => grid.at (x / 2 ^ bits) (y / 2 ^ bits), start⟩]

/-- The same four transforms as readTransforms. Use the definition to
    get the next width and bit position, and remember each embedded image. -/
private def images (file : File) (h : Nat) : Nat → Nat → Nat → Read (List ImageHeader)
  | 0, _, _ => .error (.damaged "at most four transforms")
  | fuel + 1, w, i => do
    if (← lowBit file i) = 0 then return ← mainImage file w h (i + 1)
    let kind ← lowBits file (i + 1) 2
    let ((_, width), next) ← Vp8l.readTransform w h kind file (i + 3)
    let rest ← images file h fuel width next
    match kind with
    | 0 | 1 =>
      let side := 2 ^ ((← lowBits file (i + 3) 3) + 2)
      return (← smallImage file (Vp8l.divRoundUp w side) (Vp8l.divRoundUp h side) (i + 6)) :: rest
    | 2 => return rest
    | _ => return (← smallImage file ((← lowBits file (i + 3) 8) + 1) 1 (i + 11)) :: rest

private def ImageHeader.check (a : ImageHeader) (file : File) (k : Kind) (record : Image)
    (last : Nat) : Read (List Bool) := do
  rule "the header ends before the pixels" (a.start = last + record.header.length)
  rule "there is a table for every group" (record.groups.length = a.groups.length)
  let tables := record.groups.flatMap fun g => g.tables k a.cache
  let trees := a.groups.flatMap fun g => [g.green, g.red, g.blue, g.alpha, g.distance]
  rule "there are five tables per group" (trees.length = tables.length)
  for (alphabet, tree) in tables.zip trees do sameTree alphabet tree
  let bits ← payload .webp tables.toArray record.tokens
  let groups := a.groups.toArray
  let coding : Vp8l.Coding := ⟨a.w, a.h, a.cache, fun x y => groups[a.choose x y]!⟩
  let mut d : Vp8l.Decoded := ⟨#[], .replicate (Vp8l.cacheSize a.cache) ⟨0, 0, 0, 0⟩⟩
  let mut i := a.start
  let mut steps := #[]
  for _ in [:a.w * a.h] do
    let pos := d.pixels.size
    if pos = a.w * a.h then break
    let g := a.choose (pos % a.w) (pos / a.w)
    let some group := groups[g]? | throw (.damaged "the selected group is present")
    let (s, _) ← group.green.read file i
    steps := steps.push (some (5*g))
    if s < 256 then
      steps := ((steps.push (some (5*g + 1))).push (some (5*g + 2))).push (some (5*g + 3))
    else if s < 280 then steps := steps.push (some (5*g + 4))
    else rule "the cache contains this entry" (s - 280 < d.cache.size)
    let (after, stop) ← Vp8l.readNext coding d file i
    d := after
    i := stop
  rule "all pixels were read" (d.pixels.size = a.w * a.h)
  rule "the decoder selected these tables" (steps.toList = choices record.tokens)
  rule "the interval ends after the last pixel" (i = a.start + bits.length)
  return record.header ++ bits

/-- The width and height of an ALPH chunk come from the frame around it.
    A VP8L chunk has its own size. The chunk excludes its RIFF pad byte. -/
def checkImages (kind : PictureKind) (records : List Image) (file : File) : Read Unit := do
  let (w, h, start, stop, k) ← match kind with
    | .vp8l => do
      Webp.strictVp8l file
      let (_, stop) ← Vp8l.readImage file 0
      pure ((← lowBits file 8 14) + 1, (← lowBits file 22 14) + 1, 40, stop, Kind.webp)
    | .alpha w h | .mask w h => do
      rule "a compressed alpha plane" ((← lowBits file 0 2) = 1 && 0 < w && 0 < h)
      Webp.strictAlpha w h file
      let (_, stop) ← Vp8l.readImageStream w h file 8
      pure (w, h, 8, stop, match kind with | .mask .. => Kind.mask | _ => .webp)
  let headers ← images file h 5 w start
  rule "each embedded image has a record" (records.length = headers.length)
  let mut pieces := #[]
  let mut position := 0
  for (header, record) in headers.zip records do
    let piece ← header.check file k record position
    position := position + piece.length
    pieces := pieces.push piece
  rule "the decoder stops at the last written bit" (position = stop)
  rule "the chunk has exactly the written bytes" (file.data = (pack .webp pieces.toList.flatten).data)

end Kotsubu.Spec.Writer
