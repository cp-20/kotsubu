import Spec.PngPixels

/-! # The rows between deflate and the pixels of a PNG file

`scan` follows the decompressed bytes, a row at a time, across arbitrary
boundaries between calls. The list groups the logical rows by pass, including
empty groups. It doesn't have to stay in memory. `sends` says which of their pixels
goes to one place of the picture. When resizing, that is the input of the
resizer, before it changes the size of the picture.

The claims at the end concern the bytes, the places, and their consequence
for the image. The header and color information are given. The reader can
stop before the end of inflate once all the rows are there. -/

namespace Kotsubu.Spec.Png.Places

abbrev Parts := List (List UInt8)
abbrev Record := List (Pass × Array ByteArray)

/-- Collect n bytes, leaving the first unused byte at the front. There can
    be empty parts, including when a call ends exactly at a row boundary. -/
def pull (n : Nat) : Parts → List UInt8 × Parts
  | [] => ([], [])
  | b :: bs =>
    if n ≤ b.length then (b.take n, b.drop n :: bs)
    else
      let (bytes, rest) := pull (n - b.length) bs
      (b ++ bytes, rest)

/-- The first byte chooses a filter. The others are exactly one row. -/
def decode (stride step : Nat) : Nat → ByteArray → Parts → Option (List ByteArray × Parts)
  | 0, _, parts => some ([], parts)
  | n + 1, above, parts => do
    let (chunk, rest) := pull stride parts
    guard (chunk.length = stride)
    let filter :: bytes := chunk | none
    let row := unfilter filter.toNat step ⟨bytes.toArray⟩ above
    let (more, rest) ← decode stride step n row rest
    return (row :: more, rest)

/-- In the order of the arithmetic in next_pass. -/
def across (w : Nat) (p : Pass) := (w + p.right - 1 - p.column) / p.right
def down (h : Nat) (p : Pass) := (h + p.down - 1 - p.row) / p.down

def stride (w bits : Nat) (p : Pass) := 1 + (across w p * bits + 7) / 8

def lines (w h : Nat) (p : Pass) := if across w p = 0 then 0 else down h p

def used (w h bits : Nat) (ps : List Pass) : Nat :=
  (ps.map fun p => lines w h p * stride w bits p).sum

/-- A pass with no rows or no columns takes no data. The first row of
    every other pass has zeros above it, even in the middle of a part. -/
def scan (w h bits : Nat) : List Pass → Parts → Option (Record × Parts)
  | [], parts => some ([], parts)
  | p :: ps, parts => do
    let size := stride w bits p
    let (found, rest) ← decode size ((bits + 7) / 8) (lines w h p) ⟨.replicate (size - 1) 0⟩ parts
    let (more, rest) ← scan w h bits ps rest
    return ((p, found.toArray) :: more, rest)

/- ---- Places ---- -/

structure Layout where
  w : Nat
  h : Nat
  interlaced : Bool
  resizing : Bool

/-- A row on the canvas or a row in the stream from the ring. The number of
    the latter counts rows as they leave the ring, before the next batch. -/
inductive Place where
  | canvas (row : Nat)
  | ring (row : Nat)
  deriving DecidableEq, Repr

/-- Where the reader puts row j of a pass. With the resizer, only the even
    rows of an interlaced picture have to stay. -/
def put (s : Layout) (p : Pass) (j : Nat) : Place :=
  let y := p.row + j * p.down
  if !s.resizing then .canvas y
  else if !s.interlaced || p.row = 1 then .ring j
  else .canvas (y / 2)

/-- What the consumer takes for row y. resize_last_pass alternates the two
    sources. take_rows supplies the last even row if it has no partner. -/
def take (s : Layout) (y : Nat) : Option Place :=
  if !s.resizing then some (.canvas y)
  else if !s.interlaced then some (.ring y)
  else if y < 2 * (s.h / 2) then
    some (if y % 2 = 0 then .canvas (y / 2) else .ring (y / 2))
  else if s.h % 2 = 1 ∧ y = s.h - 1 then some (.canvas ((s.h - 1) / 2))
  else none

/-- Is this pixel of this row the one sent to (x, y)? -/
def sends (s : Layout) (x y : Nat) (p : Pass) (i j : Nat) : Bool :=
  i < across s.w p && j < down s.h p &&
  p.column + i * p.right = x && some (put s p j) = take s y

def selected (s : Layout) (x y : Nat) (p : Pass) : Bool :=
  sends s x y p ((x - p.column) / p.right) ((y - p.row) / p.down)

/-- The meaning of a sample and of a color is the one in Look.image. Only
    the row and the place within it are the subject of this proof. -/
def picture (s : Layout) (l : Look) (found : Record) : Image :=
  let bytes := Array.ofFn fun v : Fin 256 => l.amount v 255
  let amount (v largest : Nat) := if largest ≤ 255 then bytes[v * (255 / largest)]! else l.amount v largest
  let pixel (x y : Nat) : Light :=
    match found.find? (fun r => selected s x y r.1) with
    | some (p, rs) =>
      let column := (x - p.column) / p.right
      l.light amount <| (List.range l.header.type.samples).map fun k =>
        sample rs[(y - p.row) / p.down]! l.header.depth (column * l.header.type.samples + k)
    | none => default
  .pixels (.make s.w s.h pixel)

def read (l : Look) (w h : Nat) (resizing : Bool) (parts : Parts) : Option Image :=
  let s : Layout := ⟨w, h, l.header.interlaced, resizing⟩
  (scan w h (l.header.type.samples * l.header.depth) (passes s.interlaced) parts).map fun (found, _) =>
    picture s l found

/-- The right inputs of the kernels and the right unused suffix. -/
def Bytes : Prop :=
  ∀ (data : File) (w h bits : Nat) (interlaced : Bool) (parts : Parts) (all : Record),
    parts.flatten = data.data.toList →
    allRows data w h bits (passes interlaced) 0 = .ok all →
    ∃ rest, scan w h bits (passes interlaced) parts = some (all, rest) ∧
      rest.flatten = data.data.toList.drop (used w h bits (passes interlaced))

/-- The reader also works when deflate stops after the last required byte,
    or anywhere in an unused suffix. `rest` contains only bytes received. -/
def PrefixBytes : Prop :=
  ∀ (data : File) (w h bits : Nat) (interlaced : Bool) (parts : Parts) (all : Record),
    parts.flatten <+: data.data.toList →
    used w h bits (passes interlaced) ≤ parts.flatten.length →
    allRows data w h bits (passes interlaced) 0 = .ok all →
    ∃ rest, scan w h bits (passes interlaced) parts = some (all, rest) ∧
      rest.flatten = parts.flatten.drop (used w h bits (passes interlaced))

/-- Exactly one pass writes each place. Its only write there is the pixel
    selected by the definition. Both directions matter, also for a zero color. -/
def Places : Prop :=
  ∀ (s : Layout) (x y : Nat), x < s.w → y < s.h →
    ((passes s.interlaced).filter (·.has x y)).length = 1 ∧
    ∀ p ∈ passes s.interlaced, ∀ i j,
      sends s x y p i j ↔ p.has x y ∧ i = (x - p.column) / p.right ∧ j = (y - p.row) / p.down

def Statement : Prop :=
  ∀ (l : Look) (w h : Nat) (resizing : Bool) (compressed data : File) (stop : Nat) (parts : Parts) (image : Image),
    inflate compressed 0 = .ok (data, stop) → parts.flatten = data.data.toList →
    l.image w h compressed = .ok image → read l w h resizing parts = some image

def PrefixStatement : Prop :=
  ∀ (l : Look) (w h : Nat) (resizing : Bool) (compressed data : File) (stop : Nat) (parts : Parts) (image : Image),
    inflate compressed 0 = .ok (data, stop) → parts.flatten <+: data.data.toList →
    used w h (l.header.type.samples * l.header.depth) (passes l.header.interlaced) ≤ parts.flatten.length →
    l.image w h compressed = .ok image → read l w h resizing parts = some image

end Kotsubu.Spec.Png.Places
