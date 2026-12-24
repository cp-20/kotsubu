import Spec.JpegCodes

/-! # The scans of a JPEG file

ITU-T T.81, annexes A.2, F.2 and G. Each component of a picture is cut into
squares of 8 × 8 samples, and each square has 64 levels. Files.lean says what they
mean. Their order in a file is a zigzag: longer waves come first.

A sequential file has all levels of a component in one scan. A progressive file
has a rough picture first, and more scans make it better: some have further
levels, without their lowest bits, and others add one bit to levels that were
there before. -/

namespace Kotsubu.Spec.Jpeg

/-- Figure A.6: where a level comes in the zigzag order, row by row -/
def zigzag : Array Nat := #[
   0,  1,  5,  6, 14, 15, 27, 28,
   2,  4,  7, 13, 16, 26, 29, 42,
   3,  8, 12, 17, 25, 30, 41, 43,
   9, 11, 18, 24, 31, 40, 44, 53,
  10, 19, 23, 32, 39, 45, 52, 54,
  20, 22, 33, 38, 46, 51, 55, 60,
  21, 34, 37, 47, 50, 56, 59, 61,
  35, 36, 48, 49, 57, 58, 62, 63]

/- It goes along the diagonals of the square, from the upper left to the lower
   right corner. Every second diagonal goes up. -/
#guard
  let diagonal (n : Nat) := (List.range (n + 1)).map fun i => if n % 2 = 0 then (n - i, i) else (i, n - i)
  let path := ((List.range 15).flatMap diagonal).filter fun (row, column) => row < 8 && column < 8
  path.map (fun (row, column) => zigzag[8 * row + column]!) == List.range 64

/-- Levels or steps in rows, instead of the zigzag order -/
def rows [Inhabited α] (values : Array α) : Array α := zigzag.map (values[·]!)

/-- A component of a scan (B.2.3) -/
structure Part where
  /-- Its sampling factors -/
  across : Nat
  down : Nat
  /-- The codes for its first levels (DC) and for all others (AC) -/
  dc : Code
  ac : Code
  deriving Inhabited

/-- Which bits of which levels a scan has (B.2.3) -/
structure Band where
  /-- Ss and Se: the first and the last level -/
  first : Nat
  last : Nat
  /-- Ah: 0 if this is the first scan with these levels, and otherwise the number
      of low bits that were missing before it -/
  high : Nat
  /-- Al: the number of low bits that are missing after it -/
  low : Nat

structure Scan extends Band where
  parts : List Part
  progressive : Bool
  /-- How many bits each sample has: 8 or 12 -/
  bits : Nat
  /-- Do those rules count, too, that no decoder needs? -/
  strict : Bool := false

/- ---- One square ---- -/

/-- Where a decoder is in a square -/
structure Cursor where
  /-- The next bit of the data -/
  bit : Nat
  /-- EOBRUN: so many squares have no further levels, beginning with this one
      (G.1.2.2) -/
  ends : Nat
  /-- K: the next level of the square, in zigzag order -/
  k : Nat
  /-- ZZ: all levels of the square -/
  levels : Array Int

/-- Write a level, and go to the next one. -/
def Cursor.put (c : Cursor) (level : Int) : Cursor :=
  { c with k := c.k + 1, levels := c.levels.setIfInBounds c.k level }

/-- The first level has 11 bits with its sign, or 15 if samples have 12 (F.1.1.4).
    Bits that are still missing can make it larger, but not smaller. -/
def Scan.fits (s : Scan) (level : Int) : Bool :=
  -(2 ^ (s.bits + 2)) < level + 2 ^ s.low && level < 2 ^ (s.bits + 2)

/-- The first level in its first scan (F.2.2.1, G.1.2.1). The file has its
    difference to the last square of the same component. -/
def Scan.firstDc (s : Scan) (code : Code) (data : File) (before : Int) (c : Cursor) : Read Cursor := do
  let (n, bit) ← code.decode data c.bit
  let level := before + extend (← highBits data bit n) n * 2 ^ s.low
  rule "the first level has at most 11 bits, or 15 if samples have 12" (s.fits level)
  return { c with bit := bit + n }.put level

/-- A later scan has one more bit of it (G.1.2.1). -/
def Scan.laterDc (s : Scan) (data : File) (c : Cursor) : Read Cursor := do
  let level := c.levels[0]! + (← highBit data c.bit) * 2 ^ s.low
  rule "the first level has at most 11 bits, or 15 if samples have 12" (s.fits level)
  return { c with bit := c.bit + 1 }.put level

/-- EOBn: this square and some behind it have no further levels (Table G.1). A
    sequential file only has EOB0, which is for this square alone (Figure F.1). -/
def Scan.endOfBand (s : Scan) (data : File) (n : Nat) (c : Cursor) : Read Cursor := do
  rule "only progressive files have a common end of several squares" (s.progressive || n = 0)
  return { c with bit := c.bit + n, ends := 2 ^ n + (← highBits data c.bit n) }

/-- The other levels in their first scan (Figures F.13 and F.14, G.1.2.2): the
    next code says how many zeros come first, and how many bits the level has. -/
def Scan.firstAc (s : Scan) (code : Code) (data : File) (c : Cursor) : Read Cursor := do
  let (value, bit) ← code.decode data c.bit
  let zeros := value / 16
  let n := value % 16
  if n = 0 then
    if zeros < 15 then s.endOfBand data zeros { c with bit }
    else
      -- ZRL. Encoders only write it if there is a level behind the 16 zeros
      -- (Figures F.2 and G.3). At the end, decoders don't agree what is next.
      rule "16 zeros aren't the end of a square" (c.k + 16 ≤ s.last)
      return { c with bit, k := c.k + 16 }
  else
    rule "other levels have at most 10 bits, or 14 if samples have 12" (n + s.low ≤ s.bits + 2)
    rule "no square has more levels than its scan" (c.k + zeros ≤ s.last)
    let level := extend (← highBits data bit n) n * 2 ^ s.low
    return { c with bit := bit + n, k := c.k + zeros }.put level

/-- Go to the next level that is still zero, but leave out so many `zeros` before
    it. Those on the way which aren't zero get one more bit (G.1.2.3, rule b). A 1
    moves them away from zero. -/
def Scan.correct (s : Scan) (data : File) : (most zeros : Nat) → Cursor → Read Cursor
  | 0, _, c => .ok c
  | most + 1, zeros, c => do
    let level := c.levels[c.k]!
    if s.last < c.k then return c
    else if level ≠ 0 then
      let more := (← highBit data c.bit) * 2 ^ s.low
      s.correct data most zeros ({ c with bit := c.bit + 1 }.put (level + level.sign * more))
    else if zeros = 0 then return c
    else s.correct data most (zeros - 1) { c with k := c.k + 1 }

/-- The other levels in a later scan (G.1.2.3): the next code has a level which was
    zero before. The bits for others on the way come behind its sign. -/
def Scan.laterAc (s : Scan) (code : Code) (data : File) (c : Cursor) : Read Cursor := do
  let (value, bit) ← code.decode data c.bit
  let zeros := value / 16
  let n := value % 16
  if n = 0 ∧ zeros < 15 then s.endOfBand data zeros { c with bit }
  else
    rule "a later scan has a single bit of each level" (n ≤ 1)
    rule "other levels have at most 10 bits, or 14 if samples have 12" (n = 0 || n + s.low ≤ s.bits + 2)
    let level := extend (← highBits data bit n) n * 2 ^ s.low
    let c ← s.correct data 64 zeros { c with bit := bit + n }
    rule "no square has more levels than its scan" (c.k ≤ s.last)
    -- For ZRL, `level` is the last one of 16 zeros.
    rule "16 zeros aren't the end of a square" (n = 1 || c.k < s.last)
    return c.put level

/-- Read codes until the last level, or until the square ends. Each code moves on
    by one level at least, so 64 of them are enough. -/
def Scan.codes (s : Scan) (next : Cursor → Read Cursor) : (most : Nat) → Cursor → Read Cursor
  | 0, c => .ok c
  | most + 1, c => if s.last < c.k ∨ 0 < c.ends then .ok c else do s.codes next most (← next c)

/-- All that a scan has of a square. `before` is the first level of the last square
    of the same component (PRED, F.2.1.3.1). -/
def Scan.square (s : Scan) (p : Part) (data : File) (before : Int) (c : Cursor) : Read Cursor := do
  let c ← if s.first > 0 then pure c
    else if s.high = 0 then s.firstDc p.dc data before c
    else s.laterDc data c
  let c ← if s.high = 0 then s.codes (s.firstAc p.ac data) 64 c
    else do
      let c ← s.codes (s.laterAc p.ac data) 64 c
      -- If the square has ended, there are still bits for its other levels.
      s.correct data 64 64 c
  return { c with ends := c.ends - 1 }

/- ---- All squares ---- -/

/-- A square in a scan: the number of its component there, its column and its row -/
structure Place where
  part : Nat
  x : Nat
  y : Nat
  deriving Repr, DecidableEq

/-- The columns and rows of a grid, from left to right, and from top to bottom -/
def places (w h : Nat) : List (Nat × Nat) := (List.range (w * h)).map fun i => (i % w, i / w)

/-- The squares of each MCU, if the scan only has one component with this many
    squares: each one is an MCU (A.2.2). -/
def alone (w h : Nat) : List (List Place) := (places w h).map fun (x, y) => [{ part := 0, x, y }]

/-- The squares of each MCU, if the scan has several components (A.2.3). `w` and `h`
    are the numbers of MCUs in a row and in a column. -/
def interleaved (parts : List Part) (w h : Nat) : List (List Place) :=
  (places w h).map fun (x, y) =>
    parts.zipIdx.flatMap fun (p, part) =>
      (places p.across p.down).map fun (dx, dy) => { part, x := x * p.across + dx, y := y * p.down + dy }

-- The second MCU in Figure A.3
#guard
  let parts : List Part := [(2, 2), (2, 1), (1, 2), (1, 1)].map fun (across, down) => { across, down, dc := {}, ac := {} }
  (interleaved parts 3 2)[1]!.map (fun p => (p.part, p.y, p.x)) ==
    [(0, 0, 2), (0, 0, 3), (0, 1, 2), (0, 1, 3), (1, 0, 2), (1, 0, 3), (2, 0, 1), (2, 1, 1), (3, 0, 1)]

/-- The levels of all squares of a component, in zigzag order -/
abbrev Squares := Grid (Array Int)

def blank : Array Int := .replicate 64 0

/-- Replace the levels of a square. -/
def Squares.put (g : Squares) (x y : Nat) (levels : Array Int) : Squares where
  w := g.w
  h := g.h
  values := if x < g.w then g.values.setIfInBounds (y * g.w + x) levels else g.values
  size := by split <;> simp [g.size]

/-- What a decoder knows between two squares -/
structure Memory where
  /-- The next bit of the data -/
  bit : Nat := 0
  /-- EOBRUN: so many squares have no further levels -/
  ends : Nat := 0
  /-- For each component of the scan, PRED and all squares -/
  before : Array Int
  squares : Array Squares

/-- Read a square. -/
def Scan.next (s : Scan) (data : File) (m : Memory) (p : Place) : Read Memory := do
  let levels := (m.squares[p.part]?.bind (·.get? p.x p.y)).getD blank
  let c ← s.square s.parts[p.part]! data m.before[p.part]! { bit := m.bit, ends := m.ends, k := s.first, levels }
  return {
    bit := c.bit, ends := c.ends
    before := m.before.setIfInBounds p.part c.levels[0]!
    squares := m.squares.modify p.part (·.put p.x p.y c.levels) }

/-- The squares of a restart interval (E.2.4). Its data ends with its last byte.
    Encoders should fill up this byte with ones (F.1.2.3), but some don't. Like
    libjpeg, usual readers don't look at these bits. -/
def Scan.interval (s : Scan) (data : File) (places : List Place) (squares : Array Squares) : Read (Array Squares) := do
  let m ← places.foldlM (s.next data) { before := squares.map fun _ => 0, squares }
  rule "a common end of squares is inside of a restart interval" (m.ends = 0)
  -- A few cameras write more. Many programs show such pictures, but libjpeg warns.
  rule "there is nothing behind the last square of a restart interval" ((m.bit + 7) / 8 = data.size)
  let rest := 8 * data.size - m.bit
  rule "the last byte is filled up with ones" (!s.strict || (← highBits data m.bit rest) + 1 = 2 ^ rest)
  return m.squares

/-- All restart intervals of a scan (E.2.3). Each has n MCUs, except that the last
    one has the remaining ones. -/
def Scan.intervals (s : Scan) (n : Nat) : List File → List (List Place) → Array Squares → Read (Array Squares)
  | [], units, squares => do
    rule "a scan has all restart intervals" units.isEmpty
    return squares
  | data :: others, units, squares => do
    rule "a restart marker is between two restart intervals" (!units.isEmpty)
    s.intervals n others (units.drop n) (← s.interval data (units.take n).flatten squares)

end Kotsubu.Spec.Jpeg
