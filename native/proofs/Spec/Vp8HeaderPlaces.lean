import Spec.Vp8ModePlaces
import Spec.Vp8LevelRows

/-! # From the first bytes of a VP8 key frame to its modes and probabilities

The reader in vp8/decoder.c keeps the results of the header calculations, such
as steps for each kind of block and limits for the filter, in place of the
fields that the definition keeps. The claims compare what it gives to the
rest of the reader, assuming that the requests for memory succeed. -/

namespace Kotsubu.Spec.Vp8.Places

open Jpeg.Places (bitsAt)

/- ---- The compressed header ---- -/

def decision (data : File) (p : Nat) : StateM Coder Bool := bool data p

def nextBits (data : File) (count : Nat) : StateM Coder Nat :=
  extra data (.replicate count 128) 0

def nextSigned (data : File) (count : Nat) : StateM Coder Int := do
  if !(← decision data 128) then return 0
  let v : Int := ← nextBits data count
  return if ← decision data 128 then -v else v

structure Segments where
  probs : Option (Array Nat) := none
  absolute : Bool := false
  step : Array Int := #[0, 0, 0, 0]
  level : Array Int := #[0, 0, 0, 0]
  deriving Repr, DecidableEq

def readSegments (data : File) : StateM Coder Segments := do
  if !(← decision data 128) then return {}
  let hasMap ← decision data 128
  let mut s : Segments := {}
  if ← decision data 128 then
    let absolute ← decision data 128
    let step ← (Array.range 4).mapM fun _ => nextSigned data 7
    let level ← (Array.range 4).mapM fun _ => nextSigned data 6
    s := { absolute, step, level }
  if !hasMap then return s
  let probs ← (Array.range 3).mapM fun _ => do
    if ← decision data 128 then nextBits data 8 else return 255
  return { s with probs := some probs }

def ReadSegments : Prop :=
  ∀ (d e : Decoder) (s : Segmentation), (coderOf d).good →
    optional updateSegmentation {} d = .ok (s, e) →
    readSegments d.data (coderOf d) = (⟨s.probs, s.absolute, s.quantizer, s.filterLevel⟩, coderOf e) ∧
    (coderOf e).good ∧ e.data = d.data

def clamped (v : Int) (most : Nat) : Nat := min most v.toNat

/-- One copy of the numbers that `smoothing_of` puts into all 16 lanes. -/
structure Smoothing where
  outer : Nat
  inner : Nat
  interior : Nat
  rough : Nat
  level : Nat
  deriving Repr, DecidableEq

def smoothing (level sharpness : Nat) (simple : Bool) : Smoothing :=
  let k := if sharpness > 4 then 2 else if sharpness > 0 then 1 else 0
  let v := level >>> k
  let v := if sharpness ≠ 0 && v > 9 - sharpness then 9 - sharpness else v
  let v := if v = 0 then 1 else v
  { outer := 2 * level + v + 4, inner := 2 * level + v, interior := if simple then 255 else v
    rough := if simple then 0 else if level ≥ 40 then 3 else if level ≥ 15 then 2 else 1
    level }

def readSmoothing (data : File) (s : Segments) : StateM Coder (Bool × Array (Array Smoothing)) := do
  let simple ← decision data 128
  let level ← nextBits data 6
  let sharpness ← nextBits data 3
  let mut changes : Array Int := .replicate 8 0
  if ← decision data 128 then
    if ← decision data 128 then
      changes ← (Array.range 8).mapM fun _ => nextSigned data 6
  let most := if level = 0 then 0 else 63
  let limits := (Array.range 4).map fun i =>
    let n := clamped (s.level[i]! + if s.absolute then 0 else (level : Int)) 63
    let base := (n : Int) + changes[0]!
    #[smoothing (clamped base most) sharpness simple, smoothing (clamped (base + changes[4]!) most) sharpness simple]
  return (simple, limits)

/-- The four kinds in state.h: WITHOUT_FIRST, SECOND, COLOR, COMPLETE. -/
abbrev ByKind := Array (Nat × Nat)

def readSteps (data : File) (s : Segments) : StateM Coder (Array ByKind) := do
  let base ← nextBits data 7
  let changes ← (Array.range 5).mapM fun _ => nextSigned data 4
  return (Array.range 4).map fun i =>
    let index := s.step[i]! + if s.absolute then 0 else (base : Int)
    let others := waveSteps[clamped index 127]!
    let second := waveSteps[clamped (index + changes[2]!) 127]! * 155 / 100
    #[(1, others),
      (2 * meanSteps[clamped (index + changes[1]!) 127]!, if second < 8 then 8 else second),
      (meanSteps[clamped (index + changes[3]!) 117]!, waveSteps[clamped (index + changes[4]!) 127]!),
      (meanSteps[clamped (index + changes[0]!) 127]!, others)]

abbrev CoeffProbs := Array (Array (Array (Array Nat)))

/-- Only 11 of the 16 bytes of a row and 3 of the 4 rows per band are used. -/
def readChanges (data : File) (updates usual : Array Nat) : StateM Coder (Array Nat) :=
  (Array.range 11).mapM fun i => do
    if ← decision data updates[i]! then nextBits data 8 else return usual[i]!

def readChances (data : File) : StateM Coder (Array (Array Nat)) :=
  (Array.range (4 * 8 * 3)).mapM fun i =>
    let row (table : CoeffProbs) := table[i / 24]![i / 3 % 8]![i % 3]!
    readChanges data (row coeffUpdateProbs) (row defaultCoeffProbs)

/-- How the reader of levels addresses the rows written by `read_chances`. -/
def byContext (rows : Array (Array Nat)) : CoeffProbs :=
  (Array.range 4).map fun kind => (Array.range 8).map fun band =>
    (Array.range 3).map fun context => rows[24 * kind + 3 * band + context]!

/-- The 1056 probabilities, in the order in which C visits them. `small` is
    the condition of the claims about levels in Vp8Places.lean. -/
def Probabilities : Prop :=
  ∀ (d e : Decoder) (p : CoeffProbs), (coderOf d).good → tokenProbUpdate d = .ok (p, e) →
    let (rows, next) := readChances d.data (coderOf d)
    rows = p.flatten.flatten ∧ byContext rows = p ∧ next = coderOf e ∧
    (∀ k : Nat, small p[k]!) ∧ (coderOf e).good ∧ e.data = d.data

structure Settings where
  modes : ModeProbs
  simple : Bool
  limits : Array (Array Smoothing)
  lastPart : Nat
  steps : Array ByKind
  chances : Array (Array Nat)
  deriving Repr, DecidableEq

/-- The reads of the first partition. Opening the other partitions only needs
    its end and `lastPart`, so we can do that separately. -/
def readHeader (data : File) : StateM Coder Settings := do
  let _ ← nextBits data 2
  let s ← readSegments data
  let (simple, limits) ← readSmoothing data s
  let lastPart := (1 <<< (← nextBits data 2)) - 1
  let steps ← readSteps data s
  let _ ← nextBits data 1
  let chances ← readChances data
  let skip ← if ← decision data 128 then some <$> nextBits data 8 else pure none
  return { modes := ⟨s.probs, skip⟩, simple, limits, lastPart, steps, chances }

/-- The simple filter has no limit on the same side of an edge. For the normal
    one, C tests ≥ instead of > for the threshold of a rough edge. -/
def limitsOf (h : Header) (i : Nat) (small : Bool) : Smoothing :=
  let level := h.filterLevelOf i small
  let t := thresholds level h.sharpness
  ⟨t.mbedgeLimit, t.subBedgeLimit, if h.simpleFilter then 255 else t.interiorLimit,
    if h.simpleFilter then 0 else t.hevThreshold + 1, level⟩

def stepsOfHeader (s : Steps) : ByKind :=
  #[(1, s.waves), (s.secondMean, s.secondWaves), (s.colorMean, s.colorWaves), (s.mean, s.waves)]

def settingsOf (h : Header) : Settings :=
  { modes := modeProbsOf h, simple := h.simpleFilter
    limits := (Array.range 4).map fun i => #[limitsOf h i false, limitsOf h i true]
    lastPart := h.partitions - 1
    steps := (Array.range 4).map fun i => stepsOfHeader (h.steps i)
    chances := h.coeffProbs.flatten.flatten }

/-- Every segment, for both sizes of prediction and all four kinds of levels.
    The next bool is the start of the first macroblock. -/
def FrameHeader : Prop :=
  ∀ (d e : Decoder) (h : Header), (coderOf d).good → frameHeader d = .ok (h, e) →
    readHeader d.data (coderOf d) = (settingsOf h, coderOf e) ∧ (coderOf e).good ∧ e.data = d.data ∧
    (modeProbsOf h).valid ∧ (∀ k : Nat, small h.coeffProbs[k]!) ∧ h.partitions ∈ [1, 2, 4, 8]

/- ---- The plain bytes and the partitions ---- -/

def little16 (f : File) (i : Nat) : Nat := (f.get! i).toNat + 256 * (f.get! (i + 1)).toNat

def little24 (f : File) (i : Nat) : Nat := little16 f i + 65536 * (f.get! (i + 2)).toNat

def firstPart (f : File) (w h : Nat) : Option Nat :=
  if f.size < 10 then none else
  let tag := little24 f 0
  let first := tag >>> 5
  if tag &&& 1 ≠ 0 || (tag >>> 1) &&& 7 > 3 || (tag >>> 4) &&& 1 = 0 ||
    f.get! 3 ≠ 0x9d || f.get! 4 ≠ 1 || f.get! 5 ≠ 0x2a ||
    little16 f 6 &&& 0x3fff ≠ w || little16 f 8 &&& 0x3fff ≠ h || first > f.size - 10
  then none else some first

def FirstPart : Prop :=
  ∀ (f data : File) (t : Tag), readTag f = .ok t → part f tagSize t.firstPartSize = .ok data →
    firstPart f t.width t.height = some t.firstPartSize ∧ f.extract 10 (10 + t.firstPartSize) = data

/-- The logical state of a new partition. The word in `start_bools` still has
    to load all eight bits of the first byte. -/
def start (data : File) : Coder := ⟨8, 255, bitsAt data 0 8⟩

def StartBools : Prop :=
  ∀ (data : File) (d : Decoder), Decoder.start data = .ok d →
    start data = coderOf d ∧ d.data = data ∧ (coderOf d).good ∧ 0 < data.size ∧
    Short data (coderOf d) 8 (2 ^ 63)

structure Span where
  first : Nat
  stop : Nat
  deriving Repr, DecidableEq, Inhabited

def Span.data (s : Span) (f : File) : File := f.extract s.first s.stop

structure Parts where
  bytes : Nat
  spans : Array Span
  deriving Repr, DecidableEq

/-- `sizes` is the end of the first partition. C initializes even the unused
    places behind the last partition. -/
def openParts (f : File) (sizes last : Nat) : Option Parts := do
  let first := sizes + 3 * last
  guard (first < f.size)
  let (spans, _) ← (List.range 8).foldlM (init := (#[], first)) fun (spans, pos) i => do
    let left := f.size - pos
    let n := if i < last then min (little24 f (sizes + 3 * i)) left else left
    guard (i ≠ last ∨ 0 < n)
    return (spans.push (Span.mk pos (pos + n)), pos + n)
  return { bytes := f.size - first, spans }

def partsOf (sizes : Nat) (files : List File) : Parts :=
  let first := sizes + 3 * (files.length - 1)
  let (spans, stop) := files.foldl (init := (#[], first)) fun (spans, pos) file =>
    (spans.push (Span.mk pos (pos + file.size)), pos + file.size)
  ⟨stop - first, spans ++ .replicate (8 - files.length) ⟨stop, stop⟩⟩

/-- `tokenPartitions` by itself can give an empty last partition. A valid
    frame starts a decoder on each of them, which also rules that out. -/
def TokenPartitions : Prop :=
  ∀ (f : File) (sizes count : Nat) (files : List File) (ds : List Decoder),
    count ∈ [1, 2, 4, 8] → tokenPartitions f sizes count = .ok files → files.mapM Decoder.start = .ok ds →
    let parts := partsOf sizes files
    openParts f sizes (count - 1) = some parts ∧ files.length = count ∧
    (parts.spans.toList.take count).map (·.data f) = files ∧ files.map start = ds.map coderOf ∧
    ∀ y : Nat, y &&& (count - 1) = y % count

/- ---- Opening a frame ---- -/

structure Layout where
  across : Nat
  down : Nat
  kept : Nat
  room : Nat
  stride : Nat
  colorStride : Nat
  u : Nat
  v : Nat
  deriving Repr, DecidableEq

def layout (w h keep : Nat) : Layout :=
  let across := (w + 15) / 16
  let down := (h + 15) / 16
  let kept := (min keep h + 15) / 16
  let room := min down (2 * (kept + 2))
  let stride := (16 * across + 63) / 64 * 64 + 64
  let all := 24 * room * stride + stride
  let u := (all - stride) / 6 * 4
  ⟨across, down, kept, room, stride, stride / 2, u, u + u / 4⟩

def layoutOf (t : Tag) (keep : Nat) : Layout :=
  let rows := (t.height + 15) / 16
  let kept := min rows ((keep + 15) / 16)
  let room := min rows (2 * kept + 4)
  let stride := 64 * ((t.width + 63) / 64 + 1)
  ⟨(t.width + 15) / 16, rows, kept, room, stride, stride / 2, 16 * room * stride, 20 * room * stride⟩

/-- What `vp8_open` gives the readers of modes and levels. The layout is in
    bytes and rows, independent of the addresses returned by the allocator. -/
structure Opened where
  /-- The width checked by first_part and the height kept for the last row. -/
  width : Nat
  height : Nat
  layout : Layout
  first : Span
  coder : Coder
  settings : Settings
  parts : Parts
  deriving Repr, DecidableEq

def vp8Open (f : File) (w h keep : Nat) : Option Opened := do
  let n ← firstPart f w h
  let first := Span.mk 10 (10 + n)
  let data := first.data f
  let (settings, coder) := readHeader data (start data)
  let parts ← openParts f first.stop settings.lastPart
  return { width := w, height := h, layout := layout w h keep, first, coder, settings, parts }

def openedOf (t : Tag) (keep : Nat) (h : Header) (d : Decoder) (files : List File) : Opened :=
  let stop := tagSize + t.firstPartSize
  ⟨t.width, t.height, layoutOf t keep, ⟨tagSize, stop⟩, coderOf d, settingsOf h, partsOf stop files⟩

/-- The arguments to `level_tables`, if the token partitions have at least
    FEW_BYTES bytes. Only WITHOUT_FIRST skips band zero. -/
def Opened.tableInputs (o : Opened) (fewBytes : Nat) : Array (Array (Array (Array Nat)) × Nat) :=
  if o.parts.bytes < fewBytes then #[] else
  let chances := byContext o.settings.chances
  (Array.range 4).map fun k => (chances[k]!, if k = 0 then 1 else 0)

def tableInputsOf (h : Header) (files : List File) (fewBytes : Nat) : Array (Array (Array (Array Nat)) × Nat) :=
  if (files.map (·.size)).sum < fewBytes then #[] else h.coeffProbs.zip #[1, 0, 0, 0]

/-- In the order of `readFrame`, leaving out the macroblocks. In particular
    `d` is the state before the first mode, not at the end of the header bytes. -/
def OpenFrames : Prop :=
  ∀ (f : File) (t : Tag) (keep : Nat) (data : File) (first d : Decoder) (h : Header)
    (files : List File) (ds : List Decoder),
    readTag f = .ok t → part f tagSize t.firstPartSize = .ok data → Decoder.start data = .ok first →
    frameHeader first = .ok (h, d) → tokenPartitions f (tagSize + t.firstPartSize) h.partitions = .ok files →
    files.mapM Decoder.start = .ok ds →
    let o := openedOf t keep h d files
    vp8Open f t.width t.height keep = some o ∧ d.data = data ∧ (coderOf d).good ∧ (modeProbsOf h).valid ∧
    byContext o.settings.chances = h.coeffProbs ∧ (∀ k : Nat, small h.coeffProbs[k]!) ∧
    ∀ fewBytes : Nat, o.tableInputs fewBytes = tableInputsOf h files fewBytes

def Opened.rows (o : Opened) (f : File) : Rows × Coder :=
  readRows o.settings.modes (o.first.data f) o.layout.across o.layout.down o.coder

/-- The entire state after opening, and what all rows give. In particular
    equal numbers of macroblocks need not mean equal sizes in pixels. -/
abbrev FrameResult (f : File) (t : Tag) (keep : Nat) (frame : Frame) (d e : Decoder)
    (files : List File) (o : Opened) : Prop :=
  o = openedOf t keep frame.header d files ∧ o.layout.across = frame.w ∧ o.layout.down = frame.h ∧
  o.rows f = (rowsOf frame.w frame.mbs, coderOf e)

/-- Only the first `lastPart + 1` spans supply levels. The rest are empty
    entries in the array of eight in C. -/
def Opened.levelData (o : Opened) (f : File) : Array File :=
  ((o.parts.spans.toList.take (o.settings.lastPart + 1)).map (·.data f)).toArray

/-- The two facts used by the reader of levels, from the stored mode numbers. -/
def Modes.kind (m : Modes) : Kind := ⟨m.skipped, m.brightness != 10⟩

def Rows.kind (r : Rows) (i : Nat) : Kind := (r.modes[i]?.map Modes.kind).getD default

def Opened.levels (o : Opened) (f : File) : Reading × Array Coder :=
  let data := o.levelData f
  levelRows (byContext o.settings.chances) data (o.rows f).1.kind o.layout.across o.layout.down (data.map start)

/-- The starts, probabilities, kinds and residues of this read. These are the
    inputs and the hypotheses of `LevelRows` in Spec/Vp8LevelRows.lean. -/
structure LevelInputs (f data : File) (frame : Frame) (first : Decoder)
    (files : List File) (ds : List Decoder) (o : Opened) : Prop where
  firstData : first.data = data
  firstStart : start data = coderOf first
  firstGood : (coderOf first).good
  firstSize : 0 < data.size
  firstShort : Short data (coderOf first) 8 (2 ^ 63)
  starts : files.mapM Decoder.start = .ok ds
  count : o.settings.lastPart + 1 = frame.header.partitions
  countOk : o.settings.lastPart + 1 ∈ [1, 2, 4, 8]
  number : ds.toArray.size = o.settings.lastPart + 1
  positive : 0 < ds.toArray.size
  nonempty : ∀ file ∈ files, 0 < file.size
  good : ∀ k, k < ds.toArray.size → (coderOf ds.toArray[k]!).good
  short : ∀ d ∈ ds, Short d.data (coderOf d) 8 (2 ^ 63)
  slices : o.levelData f = files.toArray
  sources : o.levelData f = ds.toArray.map (·.data)
  initial : (o.levelData f).map start = ds.toArray.map coderOf
  chances : byContext o.settings.chances = frame.header.coeffProbs
  small : ∀ k : Nat, Places.small frame.header.coeffProbs[k]!
  kinds : (o.rows f).1.kind = fun i => levelKind frame.mbs[i]!
  read : readResidues frame.header frame.w frame.h frame.mbs ds.toArray = .ok frame.residues

/-- Run the program for the levels on just what the header and modes supplied. -/
def FrameLevels (f : File) (frame : Frame) (o : Opened) : Prop :=
  let s := (o.levels f).1
  s.status = .complete ∧ frame.residues.size = frame.w * frame.h ∧ s.found.size = frame.w * frame.h ∧
    ∀ i, i < frame.w * frame.h → s.found[i]!.gives frame.mbs[i]!.yMode.isSome frame.residues[i]!

/-- Together, on every frame for which the definition also gets the levels.
    The witnesses are the intermediate results of that very read. -/
def HeadersAndModes : Prop :=
  ∀ (f : File) (t : Tag) (keep : Nat) (frame : Frame), readTag f = .ok t → readFrame f t = .ok frame →
    ∃ data first d e files ds o, part f tagSize t.firstPartSize = .ok data ∧ Decoder.start data = .ok first ∧
      frameHeader first = .ok (frame.header, d) ∧
      macroblockHeaders frame.header frame.w frame.h d = .ok (frame.mbs, e) ∧
      tokenPartitions f (tagSize + t.firstPartSize) frame.header.partitions = .ok files ∧
      vp8Open f t.width t.height keep = some o ∧ FrameResult f t keep frame d e files o ∧
      LevelInputs f data frame first files ds o ∧ FrameLevels f frame o

end Kotsubu.Spec.Vp8.Places
