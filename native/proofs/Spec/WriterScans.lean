import Spec.WriterStreams
import Spec.WriterPhoto

/-! # The tables, codes and correction bits of the JPEG scans

A token of the writer can combine a new level with correction bits. In
the record the code carries its required bits and the corrections are
plain bits. The same rule joins two writer tokens when the second has
the rest of the required bits. No correction count goes to the reader. -/

namespace Kotsubu.Spec.Writer

def Mode.shift : Mode → Nat
  | .means => 11
  | .first => 8
  | .last => 23
  | .everything => 7

/-- The meaning of one 16- or 32-bit argument of pack, before separating
    any correction bits. The low 23 bits of a LAST token include seven
    spare bits. A set spare bit must also fail the fit check below. -/
def Mode.token (mode : Mode) (t : Nat) : Read Token := do
  rule "the token fits its storage" (t < 2 ^ (if mode = .last then 32 else 16))
  let kind := t / 2 ^ mode.shift
  let set := kind / 256
  let hi := kind / 16 % 16
  let lo := kind % 16
  let plain := if mode = .last then 16 else mode.shift
  let (code, width) :=
    if mode = .means then (some (hi % 2, lo), lo)
    else if mode = .last ∧ set ≠ 0 then (some (2, 0), lo)
    else if lo = 15 then (none, min (hi + 1) plain)
    else if mode = .everything ∧ lo = 11 then (some (set, hi), min hi plain)
    else if lo = 0 then (some (2 + set, 16 * hi), if mode = .everything ∨ hi = 15 then 0 else min hi plain)
    else (some (2 + set, 16 * hi + if mode = .last then 1 else lo), min lo plain)
  let value := t % 2 ^ mode.shift
  rule "plain bits do not overlap the code" (value < 2 ^ width)
  return ⟨code, ⟨width, value⟩⟩

/-- Preserve every table choice, symbol and bit, including their order.
    A raw bit can move between adjacent tokens without changing this list. -/
def atoms (ts : List Token) : List (Sum (Nat × Nat) Bool) :=
  ts.flatMap fun t => t.code.toList.map Sum.inl ++ (t.extra.bits .jpeg).map Sum.inr

structure Scan where
  dc0 : Table := []
  dc1 : Table := []
  ac0 : Table := []
  ac1 : Table := []
  raw : List Nat
  tokens : List Token

/-- A nonzero size, a run of 16 zeros, or the additional bits of EOBRUN. -/
def acBits (s : Nat) : Nat :=
  if s % 16 ≠ 0 then s % 16 else if s = 240 then 0 else s / 16

def Scan.tables (t : Scan) : Array Alphabet := #[
  ⟨.jpeg, 256, t.dc0, id⟩, ⟨.jpeg, 256, t.dc1, id⟩,
  ⟨.jpeg, 256, t.ac0, acBits⟩, ⟨.jpeg, 256, t.ac1, acBits⟩]

private def sameDht (t : Table) (code : Jpeg.Code) : Bool :=
  let c := dht t
  c.counts = code.counts && c.values = code.values

/-- A scan of one component uses slots 0 and 2, even if its table is
    called 1 in the file. In a scan of all components, chroma shares
    slots 1 and 3. Check against the selectors in SOS and the latest DHT. -/
private def Scan.checkTables (t : Scan) (s : Jpeg.Scan) : Read Unit := do
  for (part, j) in s.parts.zipIdx do
    if s.first = 0 && s.high = 0 then
      rule "the scan uses the transmitted DC table" (sameDht (if j = 0 then t.dc0 else t.dc1) part.dc)
    if s.last > 0 then
      rule "the scan uses the transmitted AC table" (sameDht (if j = 0 then t.ac0 else t.ac1) part.ac)

private def scanSteps (s : Jpeg.Scan) (data : File) (m : Jpeg.Memory) (place : Jpeg.Place) :
    Read (List (Option Nat) × Nat) := do
  let part := s.parts[place.part]!
  let slot := min place.part 1
  let levels := (m.squares[place.part]?.bind (·.get? place.x place.y)).getD Jpeg.blank
  let mut c : Jpeg.Cursor := { bit := m.bit, ends := m.ends, k := s.first, levels }
  let mut steps := #[]
  if s.first = 0 then
    if s.high = 0 then
      let (n, _) ← part.dc.decode data c.bit
      rule "a DC difference fits the precision" (n ≤ s.bits + 3)
      c ← s.firstDc part.dc data m.before[place.part]! c
      steps := steps.push (some slot)
    else
      c ← s.laterDc data c
      steps := steps.push none
  for _ in [:64] do
    if s.last < c.k || 0 < c.ends then break
    let (value, after) ← part.ac.decode data c.bit
    c ← if s.high = 0 then s.firstAc part.ac data c else s.laterAc part.ac data c
    let start := after + acBits value
    rule "the decoder took all required AC bits" (start ≤ c.bit)
    steps := steps.push (some (2 + slot)) ++ Array.replicate (c.bit - start) none
  if s.high ≠ 0 then
    let corrected ← s.correct data 64 64 c
    steps := steps ++ Array.replicate (corrected.bit - c.bit) none
    c := corrected
  return (steps.toList, c.bit)

private def Scan.check (t : Scan) (state : Jpeg.State) (segment : Jpeg.Segment) : Read File := do
  let some frame := state.frame | throw (.damaged "the frame precedes its scans")
  let [data] := segment.coded | throw (.damaged "the writer uses one interval per scan")
  rule "the writer has no restart markers" (state.interval = 0)
  let head := segment.data
  let n ← byte head 0
  let ids ← (List.range n).mapM fun i => byte head (1 + 2 * i)
  rule "a sequential scan ends with level 63" (frame.progressive || (← byte head (head.size - 2)) = 63)
  let band ← Jpeg.readBand frame n head (1 + 2 * n)
  let channels ← (frame.channels.filter (ids.contains ·.id)).mapM (·.start state.steps band frame.baseline)
  let parts ← state.parts frame band channels head
  let s : Jpeg.Scan := { toBand := band, parts, progressive := frame.progressive, bits := frame.bits, strict := true }
  t.checkTables s
  let mode : Mode := if !s.progressive then .everything else if s.first = 0 then .means
    else if s.high = 0 then .first else .last
  let raw ← t.raw.mapM mode.token
  rule "splitting corrections keeps all codes and bits" (atoms raw = atoms t.tokens)
  let bits ← payload .jpeg t.tables t.tokens
  rule "the entropy-coded segment has exactly these data bytes" (data.data = (packedBytes .jpeg bits).toArray)
  let squares := (channels.map (·.squares)).toArray
  let mut m : Jpeg.Memory := { before := squares.map fun _ => 0, squares }
  let mut steps := #[]
  for p in (frame.units channels parts).flatten do
    let (next, stop) ← scanSteps s data m p
    m ← s.next data m p
    rule "the steps agree with the decoder" (m.bit = stop)
    steps := steps.push next
  rule "the scan is complete" (m.bit = bits.length && m.ends = 0)
  rule "the decoder selected these codes and corrections" (steps.toList.flatten = choices t.tokens)
  return pack .jpeg bits

/-- The precise DHT and SOS of write_scan_header. In particular, a
    scan of one chroma component uses table 1 even in slot 0 or 2.
    Equal tables are in the file only once: brightness and colors have
    table 0 together, and a scan of Cr has that of the same scan of Cb,
    if it is the one before it. -/
def Scan.headers (t : Scan) (p : ScanPlan) (gray : Bool) (before : Option (Scan × ScanPlan)) : List Header :=
  let kept := before.any fun (s, q) => q.component = 1 && p = { q with component := 2 } && s.ac0 = t.ac0
  let entries := [(t.dc0, false), (t.dc1, t.dc1 = t.dc0), (t.ac0, kept), (t.ac1, t.ac1 = t.ac0)].zipIdx.flatMap fun ((table, known), i) =>
    if table.isEmpty || known then [] else
      let c := dht table
      let id := if p.all then i % 2 else min 1 p.component
      ((i / 2 * 16 + id) :: c.counts ++ c.values.toList).map Nat.toUInt8
  let own (a b : Table) := if b = a then 0 else 1
  (if entries.isEmpty then [] else [(0xc4, entries)]) ++ [(0xda, p.sos gray (16 * own t.dc0 t.dc1 + own t.ac0 t.ac1))]

/-- Those of all scans, in their order -/
def JpegPlan.scanHeaders (p : JpegPlan) (scans : List Scan) : List (List Header) :=
  let all := scans.zip p.scans
  all.zipIdx.map fun ((t, plan), i) => t.headers plan p.gray (if i = 0 then none else all[i - 1]?)

/-- The actual file, from SOI to EOI. Reassemble each segment to check
    the original escaped bytes, as the segment reader removes FF stuffing.
    Run the strict decoder on every header and carry the squares through
    scans, since a correction is due only for an already nonzero level. -/
def checkScans (plan : JpegPlan) (scans : List Scan) (file : File) : Read Unit := do
  let segments ← Jpeg.segments file (← Jpeg.start file) file.size
  let photo ← Jpeg.photo segments true
  rule "the decoded levels and quantization steps match the plan" (plan.agrees photo)
  rule "one scan per planned band" (scans.length = plan.scans.length)
  let headers := plan.headers ++ (plan.scanHeaders scans).flatten
  rule "the exact picture and scan headers" (segments.map (fun s => (s.marker, s.data.data.toList)) = headers)
  let coded := (segments.flatMap fun s => s.coded.map (·.size)).sum
  let mut state : Jpeg.State := { strict := true, coded, lines := Jpeg.linesBehind segments }
  let mut out := ByteArray.mk #[255, 216]
  let mut rest := scans
  for seg in segments do
    let n := seg.data.size + 2
    out := out ++ ⟨#[255, seg.marker.toUInt8, (n / 256).toUInt8, n.toUInt8]⟩ ++ seg.data
    if seg.marker = 218 then
      let scan :: tail := rest | throw (.damaged "each SOS has a record")
      out := out ++ (← scan.check state seg)
      rest := tail
    state := { (← state.next seg) with last := seg.marker }
  rule "each record has an SOS" rest.isEmpty
  rule "the original bytes contain exactly the scans written" (file.data = (out ++ ⟨#[255, 217]⟩).data)

end Kotsubu.Spec.Writer
