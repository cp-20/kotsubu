import Spec.Basic

/-! # Zlib streams

PNG files keep their pixels and color profiles in zlib streams (RFC 1950): two
bytes about the format, data that is compressed with "deflate" (RFC 1951), and a
checksum. Deflate makes data smaller in two ways. If some bytes were there
before, it only says where. And it writes frequent symbols with fewer bits.

The section numbers are those of RFC 1951, and at the end those of RFC 1950.
Functions that read something return it together with the place behind it. Places
are numbers of bits, and the lowest bit of a byte comes first (3.1.1). -/

namespace Kotsubu.Spec.Deflate

/- ---- Codes for symbols (3.2.2) ---- -/

/-- The codes for the symbols 0, 1, 2 and so on. The first pair is about codes
    with one bit, the second about those with two bits, and so on. It has the
    smallest one of these codes, as a number, and all symbols which have one.
    Their codes are consecutive numbers. -/
abbrev Codes := List (Nat × Array Nat)

/-- The codes of those symbols which have `n` bits or more. `code` is the smallest
    one with n bits. All shorter codes are smaller than the start of a longer one,
    so the next length begins with what follows, and a zero behind it. -/
def codesFrom (lengths : Array Nat) (n code : Nat) : (more : Nat) → Codes
  | 0 => []
  | more + 1 =>
    let symbols := (Array.range lengths.size).filter fun s => lengths[s]! == n
    (code, symbols) :: codesFrom lengths (n + 1) (2 * (code + symbols.size)) more

/-- The codes, from the number of bits for each symbol. That is at most 15, or 0
    for a symbol without a code. -/
def codes (lengths : Array Nat) : Codes := codesFrom lengths 1 0 15

-- Both examples in 3.2.2
#guard (codes #[2, 1, 3, 3]).take 3 == [(0b0, #[1]), (0b10, #[0]), (0b110, #[2, 3])]
#guard (codes #[3, 3, 3, 3, 3, 2, 4, 4]).take 4 ==
  [(0, #[]), (0b00, #[5]), (0b010, #[0, 1, 2, 3, 4]), (0b1110, #[6, 7])]

/-- Does every sequence of bits start with exactly one code? A code with n bits is
    the start of 2^(15 - n) sequences with 15 bits. The Huffman algorithm, which
    3.2.1 describes, only makes such codes. -/
def complete (lengths : Array Nat) : Bool :=
  (lengths.map fun n => if n = 0 then 0 else 2 ^ (15 - n)).sum == 2 ^ 15

/-- Is there no code, or only one? This one has a single bit, whose other value has
    no meaning. 3.2.7 allows this for distances. zlib and our code also allow it for
    literals, in a block which has nothing but its end. -/
def atMostOne (lengths : Array Nat) : Bool := lengths.sum ≤ 1

/-- Read a symbol. The first bit of its code counts the most (3.1.1). `value` is
    what the bits before this place say, and `codes` has the longer codes. -/
def symbol (f : File) : (codes : Codes) → (i : Nat) → (value : Nat := 0) → Read (Nat × Nat)
  | [], _, _ => .error (.damaged "each code belongs to a symbol")
  | (first, symbols) :: longer, i, value => do
    let value := 2 * value + (← lowBit f i)
    match if first ≤ value then symbols[value - first]? else none with
    | some s => return (s, i + 1)
    | none => symbol f longer (i + 1) value

/- ---- Blocks without compression (3.2.4) ---- -/

/-- Such a block starts with the next whole byte. Its length is there twice, once
    with all bits inverted. -/
def stored (f : File) (i : Nat) (out : ByteArray) : Read (ByteArray × Nat) := do
  let start := (i + 7) / 8
  let length ← little f start 2
  let inverted ← little f (start + 2) 2
  rule "both lengths of a stored block are the same" (length + inverted = 65535)
  return (out ++ (← part f (start + 4) length), 8 * (start + 4 + length))

/- ---- Lengths and distances (3.2.5) ---- -/

/-- For the symbols from 257 on: the number of extra bits, and the smallest length -/
def lengthTable : Array (Nat × Nat) := #[
  (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (1, 11), (1, 13),
  (1, 15), (1, 17), (2, 19), (2, 23), (2, 27), (2, 31), (3, 35), (3, 43), (3, 51), (3, 59),
  (4, 67), (4, 83), (4, 99), (4, 115), (5, 131), (5, 163), (5, 195), (5, 227), (0, 258)]

/-- The same for the symbols of distances, from 0 on. 30 and 31 have no meaning. -/
def distanceTable : Array (Nat × Nat) := #[
  (0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 7), (2, 9), (2, 13), (3, 17), (3, 25),
  (4, 33), (4, 49), (5, 65), (5, 97), (6, 129), (6, 193), (7, 257), (7, 385), (8, 513), (8, 769),
  (9, 1025), (9, 1537), (10, 2049), (10, 3073), (11, 4097), (11, 6145), (12, 8193), (12, 12289),
  (13, 16385), (13, 24577)]

/-- Does each symbol begin where the values of the one before it end? -/
def gapless (table : List (Nat × Nat)) (stop : Nat) : Bool :=
  (table.zip (table.tail ++ [(0, stop)])).all fun ((extra, smallest), (_, next)) => smallest + 2 ^ extra == next

-- 258 has a symbol of its own. The one before it could also mean 258: the RFC
-- doesn't list that, but all programs read it.
#guard gapless (lengthTable.toList.take 28) 259
#guard gapless distanceTable.toList 32769

/-- Read the extra bits of a symbol and return its value. Like in all numbers, the
    lowest bit comes first (3.1.1). That's how programs understand 3.2.5, which says
    that the highest bit is first when somebody writes down such bits. -/
def value (f : File) (table : Array (Nat × Nat)) (s i : Nat) : Read (Nat × Nat) :=
  match table[s]? with
  | none => .error (.damaged "only symbols with a meaning are used")
  | some (extra, smallest) => do return (smallest + (← lowBits f i extra), i + extra)

/-- Add n bytes. Each is a copy of the one which is so many bytes before it. That
    one can be one of the new bytes, too (3.2.3). -/
def copy (out : ByteArray) (distance : Nat) : (n : Nat) → ByteArray
  | 0 => out
  | n + 1 => copy (out.push (out.get! (out.size - distance))) distance n

-- The example in 3.2.3
#guard (copy ⟨#[88, 89]⟩ 2 5).toList == [88, 89, 88, 89, 88, 89, 88]

/-- The data of a compressed block, up to its end (3.2.3). Every step reads at least
    one bit, so `steps` only has to be as large as the number of all bits. -/
def compressed (f : File) (window : Nat) (literals distances : Codes) :
    (steps i : Nat) → (out : ByteArray) → Read (ByteArray × Nat)
  | 0, _, _ => .error (.damaged "nothing is missing at the end")
  | steps + 1, i, out => do
    let (s, i) ← symbol f literals i
    if s < 256 then compressed f window literals distances steps i (out.push s.toUInt8)
    else if s = 256 then return (out, i)
    else
      let (length, i) ← value f lengthTable (s - 257) i
      let (s, i) ← symbol f distances i
      let (distance, i) ← value f distanceTable s i
      rule "no distance goes back behind the start" (distance ≤ out.size)
      rule "no distance is larger than the window" (distance ≤ window)
      compressed f window literals distances steps i (copy out distance length)

/- ---- Fixed codes (3.2.6) ---- -/

/-- The lengths of the codes for literals and lengths. 286 and 287 have codes, but no
    meaning. -/
def fixedLiterals : Array Nat := .replicate 144 8 ++ .replicate 112 9 ++ .replicate 24 7 ++ .replicate 8 8

/-- And those of the codes for distances -/
def fixedDistances : Array Nat := .replicate 32 5

#guard complete fixedLiterals && complete fixedDistances
-- The codes in the table of the RFC. Those with 8 bits are for 0 to 143, and then
-- for 280 to 287.
#guard ((codes fixedLiterals).drop 6).take 3 == [(0b0000000, Array.range' 256 24),
  (0b00110000, Array.range' 0 144 ++ Array.range' 280 8), (0b110010000, Array.range' 144 112)]
#guard 0b00110000 + 143 == 0b10111111 && 0b00110000 + 144 == 0b11000000 && 0b110010000 + 111 == 0b111111111

/- ---- Codes in the block (3.2.7) ---- -/

/-- The lengths of codes are written with codes, too. Their symbols come in this
    order. -/
def order : List Nat := [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15]

#guard order.length == 19 && (List.range 19).all order.contains

/-- The next lengths, from one symbol. `last` is the length before them. -/
def someLengths (f : File) (codes : Codes) (last : Option Nat) (i : Nat) : Read (Array Nat × Nat) := do
  let (s, i) ← symbol f codes i
  match s, last with
  | 16, some n => return (.replicate (3 + (← lowBits f i 2)) n, i + 2)
  | 16, none => .error (.damaged "there is a length to repeat")
  | 17, _ => return (.replicate (3 + (← lowBits f i 3)) 0, i + 3)
  | 18, _ => return (.replicate (11 + (← lowBits f i 7)) 0, i + 7)
  | n, _ => return (#[n], i)

/-- All lengths. There are `count`, and `done` has the first ones. Every step adds at
    least one, so `count` steps are enough. -/
def allLengths (f : File) (codes : Codes) (count : Nat) : (steps i : Nat) → (done : Array Nat) → Read (Array Nat × Nat)
  | 0, i, done => do
    rule "there are as many lengths as the block says" (done.size = count)
    return (done, i)
  | steps + 1, i, done => do
    if done.size = count then return (done, i)
    rule "there are as many lengths as the block says" (done.size < count)
    let (more, i) ← someLengths f codes done.back? i
    allLengths f codes count steps i (done ++ more)

/-- What a stream may use. Usually, that is everything which is possible. -/
structure Allowed where
  /-- How far a distance may go back -/
  window : Nat := 32768
  /-- How many codes for distances a block may list. The last two of 32 never have a meaning
      (3.2.7), and zlib refuses blocks that list them. -/
  distances : Nat := 32

/-- The codes for literals and lengths, and those for distances -/
def codesInBlock (f : File) (allowed : Allowed) (i : Nat) : Read ((Codes × Codes) × Nat) := do
  let literals := (← lowBits f i 5) + 257
  let distances := (← lowBits f (i + 5) 5) + 1
  let listed := (← lowBits f (i + 10) 4) + 4
  rule "there are at most 286 codes for literals and lengths" (literals ≤ 286)
  rule "there are not more codes for distances than have a meaning" (distances ≤ allowed.distances)
  let first ← (List.range listed).mapM fun k => lowBits f (i + 14 + 3 * k) 3
  let first := (Array.range 19).map fun s => ((order.zip first).lookup s).getD 0
  rule "the codes for lengths of codes are complete" (complete first)
  let count := literals + distances
  let (lengths, i) ← allLengths f (codes first) count count (i + 14 + 3 * listed) #[]
  let (literals, distances) := (lengths.extract 0 literals, lengths.extract literals count)
  rule "there is a code for the end of a block" (literals[256]! ≠ 0)
  rule "the codes for literals and lengths are complete" (complete literals || atMostOne literals)
  rule "the codes for distances are complete" (complete distances || atMostOne distances)
  return ((codes literals, codes distances), i)

/- ---- All blocks (3.2.3) ---- -/

/-- Add the data of a block. -/
def block (f : File) (allowed : Allowed) (i : Nat) (out : ByteArray) : Read (ByteArray × Nat) := do
  match ← lowBits f (i + 1) 2 with
  | 0 => stored f (i + 3) out
  | 1 => compressed f allowed.window (codes fixedLiterals) (codes fixedDistances) (8 * f.size) (i + 3) out
  | 2 =>
    let ((literals, distances), i) ← codesInBlock f allowed (i + 3)
    compressed f allowed.window literals distances (8 * f.size) i out
  | _ => .error (.damaged "there are three types of blocks")

/-- Add the data of all blocks. The first bit of the last one is set. Every block has
    at least one bit, so `steps` only has to be as large as the number of all bits. -/
def blocks (f : File) (allowed : Allowed) : (steps i : Nat) → (out : ByteArray) → Read (ByteArray × Nat)
  | 0, _, _ => .error (.damaged "nothing is missing at the end")
  | steps + 1, i, out => do
    let (out, next) ← block f allowed i out
    if (← lowBit f i) = 1 then return (out, next) else blocks f allowed steps next out

/- ---- The stream (RFC 1950, 2.2) ---- -/

/-- The Adler-32 checksum -/
def adler32 (data : ByteArray) : Nat :=
  let (s1, s2) := data.foldl (init := (1, 0)) fun (s1, s2) b =>
    let s1 := (s1 + b.toNat) % 65521
    (s1, (s2 + s1) % 65521)
  s2 * 65536 + s1

#guard adler32 "Wikipedia".toUTF8 == 0x11e60398

end Deflate

open Deflate in
/-- The data of the zlib stream which starts at byte i, and the place of its checksum.

    Its header has a size for the window: distances aren't larger. There are files whose
    header says too little, and browsers and most other programs read them. So this rule only
    counts for `strict` readers, and so does the one about unused codes for distances. -/
def unchecked (f : File) (i : Nat) (strict : Bool := false) : Read (ByteArray × Nat) := do
  let cmf ← byte f i
  let flg ← byte f (i + 1)
  rule "the method of compression is deflate" (cmf % 16 = 8)
  rule "the window has at most 32768 bytes" (cmf / 16 ≤ 7)
  rule "the start of a zlib stream is a multiple of 31" ((cmf * 256 + flg) % 31 = 0)
  rule "a zlib stream doesn't need a dictionary" (flg / 32 % 2 = 0)
  let allowed : Allowed := if strict then { window := 2 ^ (cmf / 16 + 8), distances := 30 } else {}
  let (data, bit) ← blocks f allowed (8 * f.size) (8 * (i + 2)) .empty
  return (data, (bit + 7) / 8)

/-- The data of the zlib stream which starts at byte i, and the byte behind it.
    Whatever follows doesn't belong to the stream. -/
def inflate (f : File) (i : Nat) (strict : Bool := false) : Read (ByteArray × Nat) := do
  let (data, stop) ← unchecked f i strict
  rule "the Adler-32 checksum is right" ((← big f stop 4) = Deflate.adler32 data)
  return (data, stop + 4)

end Kotsubu.Spec
