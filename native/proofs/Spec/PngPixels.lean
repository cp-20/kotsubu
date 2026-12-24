import Spec.PngColors

/-! # From the compressed data of a PNG file to its pixels -/

namespace Kotsubu.Spec.Png

/- ---- Interlacing (8) ---- -/

/-- Some of the pixels, which are stored like a picture of their own: those in every
    so many rows and columns, from the first ones on -/
structure Pass where
  row : Nat
  column : Nat
  down : Nat
  right : Nat

def Pass.has (p : Pass) (x y : Nat) : Bool :=
  p.row ≤ y && (y - p.row) % p.down == 0 && p.column ≤ x && (x - p.column) % p.right == 0

/-- Interlace method 0 has a single pass, and method 1 has seven. These are the
    numbers in the sample code of 13.10. -/
def passes (interlaced : Bool) : List Pass :=
  if interlaced then
    [⟨0, 0, 8, 8⟩, ⟨0, 4, 8, 8⟩, ⟨4, 0, 8, 4⟩, ⟨0, 2, 4, 4⟩, ⟨2, 0, 4, 2⟩, ⟨0, 1, 2, 2⟩, ⟨1, 0, 2, 1⟩]
  else [⟨0, 0, 1, 1⟩]

-- Each pixel is in one pass. This is the pattern of 8.1.
#guard (List.range 8).map (fun y => (List.range 8).flatMap fun x =>
    ((passes true).zipIdx 1).filterMap fun (p, i) => if p.has x y then some i else none) == [
  [1, 6, 4, 6, 2, 6, 4, 6],
  [7, 7, 7, 7, 7, 7, 7, 7],
  [5, 6, 5, 6, 5, 6, 5, 6],
  [7, 7, 7, 7, 7, 7, 7, 7],
  [3, 6, 4, 6, 3, 6, 4, 6],
  [7, 7, 7, 7, 7, 7, 7, 7],
  [5, 6, 5, 6, 5, 6, 5, 6],
  [7, 7, 7, 7, 7, 7, 7, 7]]

/-- How many of the numbers first, first + step, first + 2 · step, ... are below a
    limit -/
def count (limit first step : Nat) : Nat := (limit - first + step - 1) / step

/- ---- Filters (9) ---- -/

/-- The one of three bytes which is nearest to a + b - c (9.4) -/
def paeth (a b c : Nat) : Nat :=
  let p : Int := (a + b : Nat) - (c : Nat)
  let pa := (p - a).natAbs
  let pb := (p - b).natAbs
  let pc := (p - c).natAbs
  if pa ≤ pb ∧ pa ≤ pc then a
  else if pb ≤ pc then b
  else c

/-- What a filter has taken away from a byte (9.2, table 11). a, b and c are the bytes
    to the left, above, and above to the left. -/
def taken : (filter : Nat) → (a b c : Nat) → Nat
  | 1, a, _, _ => a
  | 2, _, b, _ => b
  | 3, a, b, _ => (a + b) / 2
  | 4, a, b, c => paeth a b c
  | _, _, _, _ => 0

/-- Undo the filter of a row. `step` is the number of bytes from a pixel to the next
    one, but at least 1. To the left of the first pixel, everything is 0. -/
def unfilter (filter step : Nat) (filtered above : ByteArray) : ByteArray :=
  filtered.foldl (init := .empty) fun row x =>
    let i := row.size
    let left (bytes : ByteArray) : Nat := if i < step then 0 else (bytes.get! (i - step)).toNat
    row.push (x.toNat + taken filter (left row) (above.get! i).toNat (left above)).toUInt8

/-- The next rows. Each has the number of its filter in front (7.3). -/
def rows (data : File) (bytes step : Nat) : (n i : Nat) → (above : ByteArray) → Read (List ByteArray)
  | 0, _, _ => return []
  | n + 1, i, above => do
    let filter ← byte data i
    rule "there are five types of filters" (filter ≤ 4)
    let row := unfilter filter step (← part data (i + 1) bytes) above
    return row :: (← rows data bytes step n (i + 1 + bytes) row)

/-- The rows of all passes, for a picture with w × h pixels. The data of one follows
    that of the one before. A pass without pixels has none. -/
def allRows (data : File) (w h bitsPerPixel : Nat) : List Pass → (i : Nat) → Read (List (Pass × Array ByteArray))
  | [], _ => return []
  | p :: more, i => do
    let columns := count w p.column p.right
    let n := if columns = 0 then 0 else count h p.row p.down
    let bytes := (columns * bitsPerPixel + 7) / 8
    let next := i + n * (1 + bytes)
    rule "there is data for all rows" (next ≤ data.size)
    -- Everything above the first row is 0.
    let some ← rows data bytes ((bitsPerPixel + 7) / 8) n i ⟨.replicate bytes 0⟩
    return (p, some.toArray) :: (← allRows data w h bitsPerPixel more next)

/- ---- Pixels ---- -/

/-- Sample number k of a row (7.2). The first one is in the highest bits. -/
def sample (row : ByteArray) (depth k : Nat) : Nat :=
  if depth = 16 then 256 * (row.get! (2 * k)).toNat + (row.get! (2 * k + 1)).toNat
  else (row.get! (k * depth / 8)).toNat / 2 ^ (8 - depth - k * depth % 8) % 2 ^ depth

-- 0x1b is 00 01 10 11, and 0x1234 is a sample with 16 bits.
#guard (List.range 4).map (sample ⟨#[0x1b]⟩ 2) == [0, 1, 2, 3]
#guard sample ⟨#[0, 0, 0x12, 0x34]⟩ 16 1 == 0x1234

/-- The w × h pixels in a zlib stream.

    There can be more data than their rows need. Decoders should ignore what follows
    the stream (11.2.3). And there are programs which cut pictures by changing the size
    in the header, and nothing else (13.4). So more rows don't matter either. -/
def Look.image (l : Look) (w h : Nat) (compressed : File) : Read Image := do
  let { depth, type, interlaced, .. } := l.header
  let (data, _) ← inflate compressed 0
  let all ← allRows data w h (type.samples * depth) (passes interlaced) 0
  -- Samples with 1, 2, 4 or 8 bits stand for the value of a byte. There are only 256 of these,
  -- and many more pixels. So a table saves most of the time that a gamma takes.
  let bytes := Array.ofFn fun v : Fin 256 => l.amount v 255
  let amount (v largest : Nat) := if largest ≤ 255 then bytes[v * (255 / largest)]! else l.amount v largest
  let pixel (x y : Nat) : Light :=
    match all.find? (·.1.has x y) with
    | some (p, rows) =>
      let column := (x - p.column) / p.right
      l.light amount <| (List.range type.samples).map fun k =>
        sample rows[(y - p.row) / p.down]! depth (column * type.samples + k)
    | none => default
  return .pixels (.make w h pixel) l.rounded

end Kotsubu.Spec.Png
