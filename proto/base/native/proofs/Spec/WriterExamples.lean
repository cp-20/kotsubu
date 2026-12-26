import Spec.WriterTokens

/-! # Examples and deliberately wrong results for the writer claims

Check the hypotheses too, so a change that excludes an example fails the
test. For a faulty result, change one thing after running the writer. -/

namespace Kotsubu.Spec.Writer.Examples

def check (k : Kind) (uses : List Nat) : Bool :=
  let table := make k uses
  k.accepts uses && rightLengths k uses table &&
    agrees k.format uses.length table (number k.format table)

/- ---- Lengths ---- -/

-- Every vector of four counts from zero through three.
def four : List (List Nat) :=
  (List.range 256).map fun i => (List.range 4).map fun j => i / 4 ^ j % 4

#guard four.all fun uses => [Kind.deflate, .deflateLengths, .webp, .jpeg].all (check · uses)
#guard (four.drop 1).all fun uses => check .mask uses && check .webpLengths uses
#guard (four.filter fun u => 2 ≤ (used u).length).all (check .maskLengths)

-- No distances and one distance. A second symbol makes a complete code.
#guard make .deflate (.replicate 30 0) = [(0, 1), (1, 1)]
#guard make .deflate (.replicate 29 0 ++ [17]) = [(0, 1), (29, 1)]
#guard !rightLengths .deflate [0, 0, 17] [(2, 1)]
-- A symbol that is present must get a code, even if its replacement fits.
#guard !rightLengths .deflate [1, 1, 0] [(0, 1), (2, 1)]
#guard !rightLengths .webp [0, 0] [] && !rightLengths .jpeg [0, 0] [(0, 1)]
#guard !rightLengths .webp [0, 3] [(1, 2)] && !rightLengths .jpeg [0, 3] [(1, 2)]
#guard make .webp (.replicate 255 0 ++ [3]) = [(255, 1)]
#guard make .webp (.replicate 256 0 ++ [3]) = [(0, 1), (256, 1)]
#guard check .webp (.replicate 1303 0 ++ [3])

-- Underfull and overfull trees. A JPEG code needs room for the all-ones path.
#guard !valid .deflate 3 [(0, 2), (1, 2), (2, 2)]
#guard !valid .webp 3 [(0, 1), (1, 1), (2, 1)]
#guard !valid .jpeg 2 [(0, 1), (1, 1)] && !valid .jpeg 2 [(1, 1), (1, 2)]

-- Complete trees one bit too deep. The last one still fits JPEG if
-- its all-ones path is left out.
def deep (n : Nat) : Table := ((List.range' 1 n) ++ [n]).mapIdx fun s len => (s, len)

#guard valid .deflate 9 (deep 8) && !valid .deflateLengths 9 (deep 8) && !valid .webpLengths 9 (deep 8)
#guard valid .webp 12 (deep 11) && !valid .mask 12 (deep 11)
#guard valid .jpeg 16 (deep 16).dropLast && !valid .jpeg 17 (deep 17).dropLast
#guard !valid .deflate 17 (deep 16) && !valid .webp 17 (deep 16)

-- A chain of joins whose depths would exceed each limit.
def skewed : List Nat := (List.range 19).map (2 ^ ·)

#guard [Kind.deflate, .deflateLengths, .webp, .webpLengths, .mask, .maskLengths, .jpeg].all (check · skewed)
#guard check .mask ((List.range 280).map fun i => if i = 0 then 100000 else if i ≥ 255 then 1 else 0)
#guard check .jpeg (.replicate 256 1)

/- ---- Numbering ---- -/

-- RFC 1951, 3.2.2. The codes in the file start with 10, 0, 110 and 111.
def lengths : Table := [(0, 2), (1, 1), (2, 3), (3, 3)]
def right : Book := [(0, ⟨2, 1⟩), (1, ⟨1, 0⟩), (2, ⟨3, 3⟩), (3, ⟨3, 7⟩)]

#guard [Format.deflate, .webp].all fun f => number f lengths = right && agrees f 4 lengths right
-- Wrong bit order, a bit beyond the length, and an exchange of equal-length codes.
#guard !agrees .deflate 4 lengths ((0, ⟨2, 2⟩) :: right.tail)
#guard !agrees .webp 4 lengths ((0, ⟨2, 5⟩) :: right.tail)
#guard !agrees .webp 4 lengths (right.take 2 ++ [(2, ⟨3, 7⟩), (3, ⟨3, 3⟩)])
#guard !agrees .webp 16 [(15, 1)] [(15, ⟨1, 0⟩)]

-- JPEG uses HUFFVAL order, even when symbol numbers decrease.
def dc : Table := [(7, 2), (3, 2), (1, 2)]
#guard agrees .jpeg 12 dc [(7, ⟨2, 0⟩), (3, ⟨2, 1⟩), (1, ⟨2, 2⟩)]
#guard !agrees .jpeg 12 dc [(1, ⟨2, 0⟩), (3, ⟨2, 1⟩), (7, ⟨2, 2⟩)]

/- ---- Tokens ---- -/

def passes (f : Format) (tables : Array Alphabet) (tokens : List Token) : Bool :=
  tables.all (fun a => a.kind.format = f && valid a.kind a.size a.table) && tokens.all (·.fits tables) &&
    (write f tables tokens).any fun bits => (List.range 8).all fun offset =>
      recovers f tables tokens (.replicate offset true) bits [false, true, true]

-- A block with a literal, length 21, distance 15 and end of block. The
-- length and the distance have two extra bits each.
def literals : Alphabet :=
  ⟨.deflate, 286, [(65, 1), (256, 2), (269, 2)], fun s =>
    if s ≤ 256 then 0 else Deflate.lengthTable[s - 257]!.1⟩
def distances : Alphabet := ⟨.deflate, 30, [(0, 1), (7, 1)], fun s => Deflate.distanceTable[s]!.1⟩
def block : List Token := [
  { code := some (0, 65) }, ⟨some (0, 269), ⟨2, 2⟩⟩, ⟨some (1, 7), ⟨2, 2⟩⟩, { code := some (0, 256) }]

#guard passes .deflate #[literals, distances] block
#guard
  let bits := (write .deflate #[literals, distances] block).get!
  let codes (a : Alphabet) := Deflate.codes (listed a.size a.table)
  let got := Deflate.compressed (pack .deflate bits) 32768 (codes literals) (codes distances) 4 0 ⟨.replicate 14 65⟩
  got.toOption.map (fun (data, stop) => (data.data, stop)) = some (Array.replicate 36 65, bits.length)

-- Fixed codes include the two reserved distances, even though only 30
-- entries are needed in the writer's table.
#guard
  let table := (List.range 32).map (·, 5)
  valid .deflate 32 table && agrees .deflate 32 table (number .deflate table) &&
    listed 32 table = Deflate.fixedDistances && !valid .deflate 30 (table.take 30)

-- A mask with 65 identical bytes. Reading one zero per occurrence would
-- leave eight bytes or more after the last pixel.
def mask : Array Alphabet := #[{ kind := .mask, size := 280, table := [(15, 1)] }]
def row : List Token := .replicate 65 { code := some (0, 15) }
#guard passes .webp mask row && write .webp mask row = some []
#guard !recovers .webp mask row [] (.replicate 65 false) []

-- A single symbol in a code of lengths takes no bits, but a run of
-- zeros still needs the seven extra bits which say how many.
def runs : Array Alphabet := #[⟨.webpLengths, 19, [(18, 1)], fun _ => 7⟩]
def zeros : List Token := [⟨some (0, 18), ⟨7, 11⟩⟩]
#guard passes .webp runs zeros
#guard (Vp8l.readLengths (.symbol 18) 1 22 8 (pack .webp (write .webp runs zeros).get!) 0).toOption =
  some (List.replicate 22 0, 7)
-- Reverse the extra bits, or omit a bit that would have been zero anyway.
#guard !recovers .webp runs zeros [] ((Word.mk 7 11).bits .webp).reverse []
#guard !recovers .webp runs zeros [] ((Word.mk 6 11).bits .webp) []

-- Plain bits interleaved with two coded differences. The first FF needs
-- an escape and the last byte needs ones in the unused places.
def means : Array Alphabet := #[⟨.jpeg, 12, dc, id⟩]
def scan : List Token := [⟨none, ⟨8, 255⟩⟩, ⟨some (0, 3), ⟨3, 6⟩⟩, ⟨some (0, 1), ⟨1, 0⟩⟩]
#guard passes .jpeg means scan
#guard (pack .jpeg (write .jpeg means scan).get!).data = #[255, 0, 0b01110100]
#guard (pack .jpeg (write .jpeg means (scan.take 2)).get!).data = #[255, 0, 0b01110111]
#guard (unpack .jpeg ⟨#[255, 0x74]⟩).toOption.isNone
#guard !passes .jpeg means [⟨some (0, 3), ⟨2, 2⟩⟩] && !passes .jpeg means [⟨some (0, 3), ⟨3, 8⟩⟩]

end Kotsubu.Spec.Writer.Examples
