import Spec.Basic

/-! # The segments of a JPEG file

ITU-T T.81 (ISO/IEC 10918-1), annex B. A file is a sequence of segments. Each of
them begins with a marker: a byte FF, and another one that says what the segment
is. Numbers with more than one byte have the most important one first. -/

namespace Kotsubu.Spec.Jpeg

/-- A marker, and what belongs to it -/
structure Segment where
  /-- The second byte of the marker (Table B.1) -/
  marker : Nat
  /-- The parameters behind the length of the segment (B.1.1.4) -/
  data : File
  /-- What is behind the header of a scan: its entropy-coded segments (B.1.1.5) -/
  coded : List File := []

/- The functions here go through a file from place i on. Each step moves on by at
   least one byte, so `most` = the size of the file is always enough of them. -/

def missing : Read α := .error (.damaged "nothing is missing at the end")

/-- The first byte that isn't FF, and the place behind it -/
def skipFill (f : File) (i : Nat) : (most : Nat) → Read (Nat × Nat)
  | 0 => missing
  | most + 1 => do
    let b ← byte f i
    if b = 0xff then skipFill f (i + 1) most else return (b, i + 1)

/-- The marker at this place, and the place behind it (B.1.1.2). It can have more
    bytes FF in front of it, which mean nothing. -/
def marker (f : File) (i : Nat) : Read (Nat × Nat) := do
  rule "each segment begins with a marker" ((← byte f i) = 0xff)
  let (code, next) ← skipFill f (i + 1) f.size
  rule "a marker isn't FF 00" (code ≠ 0)
  return (code, next)

/-- The place behind SOI, the marker in front of everything (B.2.1) -/
def start (f : File) : Read Nat :=
  match marker f 0 with
  | .ok (0xd8, next) => return next
  | _ => .error (.damaged "a file begins with SOI")

/-- An entropy-coded segment, and the place of the marker behind it (B.1.1.5). A
    byte FF of the data has a byte 00 behind it, which says that this isn't a
    marker, and which isn't part of the data (F.1.2.3). -/
def entropyCoded (f : File) (i : Nat) (data : File) : (most : Nat) → Read (File × Nat)
  | 0 => missing
  | most + 1 => do
    let b ← byte f i
    if b ≠ 0xff then entropyCoded f (i + 1) (data.push b.toUInt8) most
    else if (← byte f (i + 1)) = 0 then entropyCoded f (i + 2) (data.push 0xff) most
    else return (data, i)

/-- All entropy-coded segments of a scan, and the place behind them (B.2.1). The
    markers between them are RST0 to RST7, and then again RST0. -/
def allCoded (f : File) (i number : Nat) : (most : Nat) → Read (List File × Nat)
  | 0 => missing
  | most + 1 => do
    let (data, stop) ← entropyCoded f i .empty f.size
    let (code, next) ← marker f stop
    if code < 0xd0 ∨ 0xd7 < code then return ([data], stop)
    rule "restart markers count from 0 to 7, and again from 0" (code = 0xd0 + number % 8)
    let (others, stop) ← allCoded f next (number + 1) most
    return (data :: others, stop)

/-- The segments up to EOI, the end of the image. What is behind it doesn't belong
    to the picture: cameras and phones put other pictures and videos there. -/
def segments (f : File) (i : Nat) : (most : Nat) → Read (List Segment)
  | 0 => missing
  | most + 1 => do
    let (code, i) ← marker f i
    if code = 0xd9 then return []
    -- These have no parameters. TEM is only for private use, SOI is in front of
    -- everything, and restart markers are inside of scans.
    rule "TEM, SOI and restart markers aren't between segments" (code ≠ 0x01 ∧ (code < 0xd0 ∨ 0xd8 < code))
    let length ← big f i 2
    rule "the length of a segment includes its own two bytes" (2 ≤ length)
    let data ← part f (i + 2) (length - 2)
    -- SOS: the start of a scan
    let (coded, next) ← if code = 0xda then allCoded f (i + length) 0 f.size else pure ([], i + length)
    return { marker := code, data, coded } :: (← segments f next most)

/- An image with a comment "a", a scan with two entropy-coded segments, and fill
   bytes. The scan's header is too short, which nobody checks here. -/
#guard match segments ⟨#[0xff, 0xfe, 0, 3, 97, 0xff, 0xff, 0xda, 0, 2, 1, 0xff, 0, 0xff, 0xd0, 2, 0xff, 0xff, 0xd9, 9]⟩ 0 20 with
  | .ok [a, b] => (a.marker, a.data.toList, b.marker, b.data.toList, b.coded.map (·.toList)) ==
      (0xfe, [97], 0xda, [], [[1, 0xff], [2]])
  | _ => false

end Kotsubu.Spec.Jpeg
