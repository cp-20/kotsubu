import Spec.Vp8HeaderPlaces

/-! # Checks of the claims about the VP8 header and modes

These examples run the programs and the definition separately. A failed
read of the definition fails the example as well. -/

namespace Kotsubu.Spec.Vp8.Places.Examples

-- test/readers/vp8-modes.mjs compares the compiled tables with the ones here.

/- ---- The two paths for small squares ---- -/

private def good (d : Decoder) : Bool := 128 ≤ d.range && d.range ≤ 255 && d.value < d.range

private def oneSquare (d : Decoder) (p : Array Nat) (pos : Nat) : Bool := Id.run do
  let .ok (m, e) := bmodeTree.read p d | return false
  let c := coderOf d
  let b := Buffer.mk pos c.range (word d.data c (8 * pos - c.bit))
  let slow := nextSmall (bool d.data) id (p[·]!) c
  let (v, last) := nextSmall bufferedBool (moreBits d.data) (packedProbs p) b
  return decide (Holds d.data c b) && pos + 8 ≤ d.data.size && good d && good e &&
    slow = (smallNumber m, coderOf e) && v = slow.1 && decide (Holds d.data slow.2 last) &&
    pos ≤ last.pos && last.pos ≤ pos + 8 && e.used ≤ d.used + 49

-- All leaves. These bools take one bit each.
#guard (List.range 128).all fun v =>
  oneSquare ⟨noise 8 12, 8, 128, v⟩ (.replicate 9 128) 4

-- All seven decisions take seven bits. The second load has to restore
-- four bits already missing from the value. Omitting the load must fail.
private def shortWord : Bool :=
  let data : File := ⟨.replicate 12 255⟩
  let p : Array Nat := .replicate 9 255
  let c := Coder.mk 8 128 127
  let b := Buffer.mk 4 128 (word data c 24)
  let (v, wrong) := nextSmall bufferedBool id (packedProbs p) b
  let (m, last) := nextSmall bufferedBool (moreBits data) (packedProbs p) b
  let expected := Coder.mk 57 128 127
  oneSquare ⟨data, 8, 128, 127⟩ p 4 && m = 9 && last.pos = 8 && decide (Holds data expected last) &&
    !(v = 9 && decide (Holds data expected wrong))

#guard shortWord

-- The other branch after four decisions of seven bits each. This time the
-- fourth decision is zero and its probability is zero.
#guard oneSquare ⟨⟨#[0, 255, 252, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, 8, 128, 127⟩ #[255, 255, 255, 0, 0, 0, 0, 0, 0] 4

private def neighbour (seed : Nat) : Option MbHeader :=
  if seed % 7 = 0 then none else
  let modes : Array BMode := #[.dc, .tm, .ve, .he, .ld, .rd, .vr, .vl, .hd, .hu]
  some { (default : MbHeader) with bModes := (Array.range 16).map fun i => modes[(seed + 3 * i) % 10]! }

/-- Exactly 140 more bytes, with each possible number of bits in the word. -/
private def squares (seed : Nat) : Bool := Id.run do
  let above := neighbour seed
  let left := neighbour (seed / 7)
  let up := upOf above
  let side := sideOf left
  let data := noise seed 148
  let range := 128 + seed * 17 % 128
  let d := Decoder.mk data (64 - seed % 56) range (seed * 31 % range)
  let .ok (ms, e) := readBModes above left d | return false
  let c := coderOf d
  let b := Buffer.mk 8 range (word data c (seed % 56))
  let (slow, next) := readSmall data up side c
  let (fast, last) := surely data up side b
  return decide (Holds data c b) && good d && good e && e.data == data && ms.size = 16 &&
    slow = squaresOf ms && next = coderOf e && fast = slow && decide (Holds data next last) &&
    b.pos ≤ last.pos && next.bit ≤ c.bit + 16 * 9 * 7

#guard (List.range (8 * 56)).all squares

/- ---- Reading the header and the rows ---- -/

-- Raw key frames from native/test/readers/writers/vp8.mjs with empty levels.
-- One DC macroblock, then four macroblocks with four different segments.
private def tiny : File := ⟨#[240, 0, 0, 157, 1, 42, 1, 0, 1, 0, 0, 0, 80, 0, 0, 13, 192, 0]⟩

private def four : File := ⟨#[
  246, 7, 0, 157, 1, 42, 17, 128, 17, 192, 62, 7, 0, 245, 127, 160, 224, 63, 161, 160,
  56, 15, 252, 31, 202, 144, 80, 196, 76, 242, 60, 181, 147, 231, 240, 16, 0, 98, 255, 224,
  0, 112, 254, 70, 1, 191, 125, 235, 182, 209, 48, 64, 15, 17, 107, 114, 188, 230, 248, 137,
  81, 127, 65, 152, 73, 189, 65, 126, 158, 251, 223, 3, 128, 2, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]⟩

-- Pad those same partitions to 2048 and 65538 bytes. Both sizes now need
-- the high byte, and there are enough bytes to build the tables of levels.
private def longParts : File :=
  let f := four.data
  ⟨#[22, 0, 1] ++ f.extract 3 73 ++ .replicate (2048 - 63) 0 ++
    #[2, 0, 1] ++ f.extract 76 82 ++ .replicate 65536 0 ++ f.extract 82 f.size⟩

private def checkBlocks (h : Header) (w : Nat) (ms : Array MbHeader) (d e : Decoder) : Read Bool := do
  let mut state := d
  for i in [:ms.size] do
    let (above, left) := neighbours w ms i
    let (m, after) ← macroblockHeader h above left state
    let found := nextModes (modeProbsOf h) state.data (upOf above) (sideOf left) (coderOf state)
    if found ≠ (neighboursOf m, coderOf after) || !good after || m.bModes.size ≠ 16 || m.segment ≥ 4 then
      return false
    state := after
  return coderOf state = coderOf e && state.data == d.data

private def checkLevels (f : File) (o : Opened) (frame : Frame) (ds : List Decoder) : Bool :=
  let data := o.levelData f
  let (s, last) := o.levels f
  let rows := (o.rows f).1
  let n := frame.w * frame.h
  data == ds.toArray.map (·.data) && data.map start = ds.toArray.map coderOf && ds.all good &&
    data.all (·.size > 0) && data.size = o.settings.lastPart + 1 && last.size = frame.header.partitions &&
    s.status = .complete && frame.residues.size = n && s.found.size = n &&
    (List.range n).all fun i =>
      let r := frame.residues[i]!
      let kind := rows.kind i
      let found := s.found[i]!
      kind = levelKind frame.mbs[i]! && kind.hasY2 = r.y2.isSome && found.status = .complete &&
        (List.range 25).all fun b =>
          let values := Residue.block r (r.y2.getD []) b
          found.full b = !values.isEmpty &&
            (List.range 16).all fun k =>
              found.levels b k = placed (if kind.hasY2 ∧ 1 ≤ b ∧ b < 17 then 1 else 0) values k

private def checkFrame (f : File) (keep : Nat) : Read Bool := do
  let t ← readTag f
  let frame ← readFrame f t
  let data ← part f tagSize t.firstPartSize
  let first ← Decoder.start data
  let (_, a) ← (literal 2).run first
  let (s, b) ← (optional updateSegmentation {}).run a
  let (segments, after) := readSegments data (coderOf a)
  let (h, d) ← frameHeader.run first
  let (ms, e) ← (macroblockHeaders h frame.w frame.h).run d
  let files ← tokenPartitions f (tagSize + t.firstPartSize) h.partitions
  let ds ← files.mapM Decoder.start
  let some o := vp8Open f t.width t.height keep | return false
  let blocks ← checkBlocks h frame.w ms d e
  return start data = coderOf first && good first && good d && good e && d.data == data && e.data == data &&
    segments = Segments.mk s.probs s.absolute s.quantizer s.filterLevel && after = coderOf b &&
    decide (FrameResult f t keep frame d e files o) && files.length = h.partitions &&
    (o.parts.spans.toList.take h.partitions).map (·.data f) == files && files.map start = ds.map coderOf &&
    byContext o.settings.chances = h.coeffProbs &&
    [3000, o.parts.bytes, o.parts.bytes + 1].all (fun n => o.tableInputs n = tableInputsOf h files n) &&
    (List.range 17).all (fun y => y &&& o.settings.lastPart = y % h.partitions) &&
    blocks && ms.size = frame.w * frame.h && checkLevels f o frame ds

#guard (checkFrame tiny 0).toOption == some true
#guard (checkFrame four 17).toOption == some true
#guard (checkFrame longParts 100).toOption == some true

-- The last color decision has all its bits. Normalizing afterwards moves
-- the coder one bit beyond the partition. No further decision needs it.
private def lastColor : File := ⟨#[16, 1, 0, 157, 1, 42, 1, 0, 1, 0, 0, 0, 80, 0, 0, 36, 71, 236, 0]⟩

private def lastBit : Read Bool := do
  let _ ← readVp8 lastColor
  let t ← readTag lastColor
  let data ← part lastColor tagSize t.firstPartSize
  let (h, d) ← frameHeader.run (← Decoder.start data)
  let (_, e) ← (macroblockHeader h none none).run d
  return e.used = 8 * data.size + 1 && (← checkFrame lastColor 1)

#guard lastBit.toOption == some true

/-- Make the first partition from arbitrary bytes, then add as many token
    partitions as the definition asks for. A run of zeroes gives every block
    an end token, even if its probability was changed. Make the partitions
    different sizes so that interchanging them shows up. -/
private def picture (seed : Nat) : Read File := do
  let data := noise seed 256
  let h ← frameHeader.run' (← Decoder.start data)
  let w := 1 + 16 * (seed % 5)
  let height := 1 + 16 * (seed / 5 % 9)
  let tag : Array UInt8 := #[(16 + 2 * (seed % 4)).toUInt8, 32, 0, 0x9d, 1, 42, w.toUInt8, 0, height.toUInt8, 0]
  let sizes := (Array.range (h.partitions - 1)).flatMap fun i => #[(i + 4).toUInt8, 1, 0]
  let levels := (Array.range h.partitions).flatMap fun i => Array.replicate (260 + i) (0 : UInt8)
  return ⟨tag ++ data.data ++ sizes ++ levels⟩

private def pictureHolds (seed : Nat) : Read Bool := do
  checkFrame (← picture seed) (seed * 3 % 79)

#guard (List.range 48).all fun seed => (pictureHolds seed).toOption == some true

-- With one partition, the second row must continue the first decoder. Including
-- the seven unused spans would select an empty partition for that row.
private def reused (seed : Nat) : Read Bool := do
  let f ← picture seed
  let t ← readTag f
  let frame ← readFrame f t
  if frame.header.partitions ≠ 1 || frame.h < 2 then return false
  let files ← tokenPartitions f (tagSize + t.firstPartSize) 1
  let ds ← files.mapM Decoder.start
  let some o := vp8Open f t.width t.height 0 | return false
  let wrong := { o with settings := { o.settings with lastPart := 7 } }
  return o.parts.spans.size = 8 && (o.levelData f).size = 1 && (wrong.levelData f).size = 8 &&
    checkLevels f o frame ds && !checkLevels f wrong frame ds

#guard (List.range 48).any fun seed => (reused seed).toOption == some true

private def probabilities (seed : Nat) : Read Bool := do
  let d ← Decoder.start (noise seed 256)
  let (p, e) ← tokenProbUpdate.run d
  let (rows, c) := readChances d.data (coderOf d)
  return rows = p.flatten.flatten && byContext rows = p && rows.size = 96 && rows.all (fun a => a.size = 11 && a.all (· < 256)) &&
    c = coderOf e && good e && e.data == d.data

#guard (List.range 16).all fun seed => (probabilities seed).toOption == some true

/- ---- Planted mistakes ---- -/

private def onlyRight [DecidableEq α] (expected actual : α) (wrong : List α) : Bool :=
  actual = expected && wrong.all fun v => v ≠ expected

/-- The same comparisons as for `OpenFrames`, `NextModes` and `ModeRows`.
    Leave out an update at either end of the table, forget a segment, move a
    partition, lose a bit, change a mode or return the wrong edge. -/
private def faults : Read Bool := do
  let t ← readTag four
  let data ← part four tagSize t.firstPartSize
  let (h, d) ← frameHeader.run (← Decoder.start data)
  let files ← tokenPartitions four (tagSize + t.firstPartSize) h.partitions
  let some o := vp8Open four t.width t.height 17 | return false
  let s := o.settings
  let badHeader (p : Settings) := { o with settings := p }
  let first := o.parts.spans[0]!
  let header := onlyRight (openedOf t 17 h d files) o [
    badHeader { s with chances := s.chances.set! 0 defaultCoeffProbs[0]![0]![0]! },
    badHeader { s with chances := s.chances.set! 95 defaultCoeffProbs[3]![7]![2]! },
    badHeader { s with steps := s.steps.set! 3 s.steps[0]! },
    badHeader { s with limits := s.limits.set! 2 s.limits[0]! },
    badHeader { s with modes := { s.modes with segments := none } },
    badHeader { s with lastPart := h.partitions },
    { o with parts := { o.parts with spans := o.parts.spans.set! 0 { first with stop := first.stop + 1 } } },
    { o with coder := { o.coder with bit := o.coder.bit + 1 } }]
  let (m, e) ← (macroblockHeader h none none).run d
  let (n, c) := nextModes s.modes data dcEdge dcEdge o.coder
  let badMode (mode : Modes) := ({ n with next := mode }, c)
  let one := onlyRight (neighboursOf m, coderOf e) (n, c) [
    badMode { n.next with segment := 0 }, badMode { n.next with skipped := false },
    badMode { n.next with color := 1 }, badMode { n.next with brightness := 0 },
    badMode { n.next with small := n.next.small.set! 3 6 },
    ({ n with up := n.side }, c), ({ n with side := n.up }, c)]
  let (ms, last) ← (macroblockHeaders h 2 2).run d
  let (rows, final) := o.rows four
  let all := onlyRight (rowsOf 2 ms, coderOf last) (rows, final) [
    ({ rows with above := .replicate 2 dcEdge }, final),
    ({ rows with modes := rows.modes.reverse }, final), (rows, c)]
  return header && one && all

#guard faults.toOption == some true

-- Looking only at the settings, modes and number of macroblocks misses
-- each of these mistakes, even on a valid frame with one pixel.
private def wrongOpening : Read Bool := do
  let t ← readTag tiny
  let frame ← readFrame tiny t
  let data ← part tiny tagSize t.firstPartSize
  let (h, d) ← frameHeader.run (← Decoder.start data)
  let (_, e) ← (macroblockHeaders h 1 1).run d
  let files ← tokenPartitions tiny (tagSize + t.firstPartSize) h.partitions
  let some o := vp8Open tiny 1 1 0 | return false
  let incomplete (v : Opened) :=
    v.layout.across = frame.w && v.layout.down = frame.h && v.settings = settingsOf frame.header &&
    (v.rows tiny).1 = rowsOf frame.w frame.mbs
  let right (v : Opened) := decide (FrameResult tiny t 0 frame d e files v)
  let wrong := [{ o with width := 16 }, { o with height := 16 },
    { o with parts := ⟨0, #[]⟩ }, { o with layout := { o.layout with u := 0, v := 0 } }]
  return right o && wrong.all fun v => incomplete v && !right v

#guard wrongOpening.toOption == some true

end Kotsubu.Spec.Vp8.Places.Examples
