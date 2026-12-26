import Spec.Basic

/-! # LZW in GIF files

Appendix F of "Graphics Interchange Format, Version 89a" (CompuServe, 1990). It
packs the color indices of an image. Each code stands for a string of indices,
and also adds one to the table: the string of the code before it, and the first
index of its own. So the table grows in the same way as that of the encoder, and
isn't in the file. -/

namespace Kotsubu.Spec

/-- What a decoder knows between two codes -/
structure Lzw where
  /-- Enough bits for every index: the "code size" of the image -/
  bits : Nat
  /-- The string of each code. At first, there are only those with one index.
      The clear code and the end code follow them, without a string. -/
  table : Array (List Nat)
  /-- The string of the code before. There is none at the start, and behind a
      clear code. -/
  last : Option (List Nat)
  deriving Repr, DecidableEq

namespace Lzw

def start (bits : Nat) : Lzw where
  bits := bits
  table := ((List.range (2 ^ bits)).map fun index => [index]).toArray ++ #[[], []]
  last := none

/-- This code sets everything back to the start. -/
def clear (s : Lzw) : Nat := 2 ^ s.bits

/-- The "End of Information" code -/
def stop (s : Lzw) : Nat := 2 ^ s.bits + 1

/-- The largest code that can be next. If there is a string before, that's the
    next free one, because a code can already use what it adds itself. Otherwise
    it's the end code. -/
def largest (s : Lzw) : Nat := if s.last.isSome then s.table.size else s.table.size - 1

/-- The number of bits of the next code. There are enough for the largest one, but
    at most 12. This starts with one more than the code size. -/
def width (s : Lzw) : Nat := min 12 (s.largest.log2 + 1)

/-- The string of a code, and what the decoder knows after it. The table never
    gets more than 4096 strings. When it's full, it stays as it is up to the next
    clear code. The end code doesn't come here: `read` stops before. -/
def step (s : Lzw) (code : Nat) : Read (List Nat × Lzw) := do
  if code = s.clear then return ([], start s.bits)
  rule "each LZW code is in the table" (code ≤ s.largest)
  let last := s.last.getD []
  -- The next free code stands for the string that it adds. This one begins with
  -- the string before, so both have the same first index.
  let string := s.table.getD code (last ++ last.take 1)
  let grows := s.last.isSome && s.table.size < 4096
  let table := if grows then s.table.push (last ++ string.take 1) else s.table
  return (string, { s with table, last := some string })

/-- The first `count` indices from the codes behind bit number i, with those that
    were found before it. There are at most `most` more codes.

    Nothing behind these indices matters. An end code has to follow, but there are
    files without it, or with more indices than pixels. All of giflib, ffmpeg,
    Firefox and Chromium stop here. But a file with fewer indices is damaged. Some
    programs refuse it, and others leave out the rest of the image. -/
def read (data : File) (count : Nat) :
    (most : Nat) → (s : Lzw) → (i : Nat) → (found : Array Nat) → Read (Array Nat)
  | 0, _, _, _ => .error (.damaged "there is an index for each pixel")
  | most + 1, s, i, found => do
    if count ≤ found.size then return found.extract 0 count
    rule "there is an index for each pixel" (i + s.width ≤ 8 * data.size)
    let code ← lowBits data i s.width
    rule "there is an index for each pixel" (code ≠ s.stop)
    let (string, next) ← s.step code
    read data count most next (i + s.width) (found ++ string)

/- ---- Examples ---- -/

/-- What the decoder knows after these codes -/
private def after (bits : Nat) (codes : List Nat) : Option Lzw :=
  (codes.foldlM (fun (s : Lzw) code => return (← s.step code).2) (start bits)).toOption

/-- The widths of all codes in a row -/
private def widths (bits : Nat) (codes : List Nat) : List (Option Nat) :=
  (List.range (codes.length + 1)).map fun n => (after bits (codes.take n)).map width

-- "Starting at <code size> + 1 bits": the codes 0 to 3 are indices, 4 clears the
-- table, 5 is the end, and the first string that a code adds is 6.
#guard widths 2 [4, 1, 2, 3, 0] = [3, 3, 3, 3, 4, 4].map some
#guard (after 2 [4, 1, 2, 3, 0]).map (·.table.toList.drop 6) = some [[1, 2], [2, 3], [3, 0]]
-- "The Clear code can appear at any point."
#guard after 2 [4, 1, 2, 3, 0, 4] = some (start 2)
-- Each of these codes uses the string that it adds.
#guard (after 2 [4, 1, 6, 7, 8]).map (·.table.toList.drop 6) = some [[1, 1], [1, 1, 1], [1, 1, 1, 1]]
-- Code 7 is behind the next free one. And right behind a clear code, a code can't
-- use what it adds, because it adds nothing.
#guard after 2 [4, 1, 7] = none
#guard after 2 [4, 6] = none
-- With 4096 strings, the table is full, and codes keep their 12 bits.
#guard (after 8 (.replicate 3838 0)).map (fun s => (s.table.size, s.width)) = some (4095, 12)
#guard (after 8 (.replicate 5000 0)).map (fun s => (s.table.size, s.width)) = some (4096, 12)

end Lzw

/-- The indices of an image with so many pixels -/
def lzw (bits : Nat) (data : File) (count : Nat) : Read (Array Nat) := do
  -- "Black & white images which have one color bit must be indicated as having a
  -- code size of 2." But some programs write 1. This has a clear meaning, too, and
  -- giflib, ffmpeg and Chromium read it in the same way.
  rule "the LZW code size is from 1 to 8" (1 ≤ bits && bits ≤ 8)
  -- No code has less than two bits.
  Lzw.read data count (4 * data.size + 1) (.start bits) 0 #[]

-- The codes 4, 1, 6, 1 with 3 bits each, and 5 with 4 bits
#guard (lzw 2 ⟨#[0x8c, 0x53]⟩ 4).toOption = some #[1, 1, 1, 1]
#guard (lzw 2 ⟨#[0x8c, 0x53]⟩ 3).toOption = some #[1, 1, 1]
#guard (lzw 2 ⟨#[0x8c, 0x53]⟩ 5).toOption = none

end Kotsubu.Spec
