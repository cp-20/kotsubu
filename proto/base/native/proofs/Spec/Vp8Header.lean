import Spec.Vp8Bits
import Spec.Vp8Tables

/-! # The header of a VP8 frame (RFC 6386, 9 and 19)

A few plain bytes come first. Then there is the first partition: the frame header
with everything that is the same for the whole frame, and after it the modes of
the macroblocks. The other partitions have the levels.

Fields have the names of 19.2. What frames after a key frame have is left out:
WebP only stores key frames. -/

namespace Kotsubu.Spec.Vp8

/- ---- The plain bytes ---- -/

/-- The bytes in front of the first partition -/
def tagSize : Nat := 10

/-- What the plain bytes say (9.1, 19.1) -/
structure Tag where
  firstPartSize : Nat
  width : Nat
  height : Nat

/-- The frame tag, the start code and the sizes (9.1, 19.1). Bit 0 is 0 for a key
    frame: the code in 19.1 has it the wrong way around, and 9.1 is right. The
    versions 0 to 3 only differ in frames after a key frame. A video can have hidden
    frames, but nobody shows such a picture. The highest two bits of both sizes ask
    for a larger picture on the screen. They change nothing here: the canvas of a
    WebP file has the width and height of the frame (RFC 9649, 2.5). -/
def readTag (f : File) : Read Tag := do
  let tag ← little f 0 3
  rule "the frame is a key frame" (tag % 2 = 0)
  rule "the version is from 0 to 3" (tag / 2 % 8 ≤ 3)
  rule "the frame is there to be shown" (tag / 16 % 2 = 1)
  rule "a key frame has its start code" (hasAt f 3 [0x9d, 0x01, 0x2a])
  let width := (← little f 6 2) % 2 ^ 14
  let height := (← little f 8 2) % 2 ^ 14
  rule "a frame has pixels" (width > 0 && height > 0)
  return { firstPartSize := tag / 32, width, height }

/- ---- The frame header ---- -/

/-- How segments change the steps and the filter (9.3). Without segments, all
    macroblocks are in segment 0, and nothing is added. This is also what a key
    frame starts with (`decode_segmentation_header` in 20.4), so nothing is added
    either if a frame has segments, but no numbers for them. libwebp uses 0 for
    all indices and levels then. -/
structure Segmentation where
  /-- `segment_prob`: the probabilities of the tree for the segment of each
      macroblock. Without them, all are in segment 0. -/
  probs : Option (Array Nat) := none
  /-- `segment_feature_mode`: the numbers take the place of the frame's (1), or are
      added to them (0). The list in 9.3 has it the wrong way around, 19.2 and
      20.4 are right. -/
  absolute : Bool := false
  /-- `quantizer_update` for each segment -/
  quantizer : Array Int := #[0, 0, 0, 0]
  /-- `loop_filter_update` for each segment -/
  filterLevel : Array Int := #[0, 0, 0, 0]

/-- `update_segmentation()` (9.3, 19.2) -/
def updateSegmentation : Reader Segmentation := do
  let updateMap ← flag
  let updateData ← flag
  let data ← given updateData segmentFeatureData {}
  let probs ← given updateMap (some <$> repeated 3 (optional (literal 8) 255)) none
  return { data with probs }
where
  segmentFeatureData : Reader Segmentation := do
    let absolute ← flag
    let quantizer ← repeated 4 (optional (signed 7) 0)
    let filterLevel ← repeated 4 (optional (signed 6) 0)
    return { absolute, quantizer, filterLevel }

/-- What to add to the filter's level for some macroblocks (9.4). A key frame only
    needs the first one of 4 numbers for frames that macroblocks come from, because
    they all come from their own frame. And it only needs the first one of 4
    numbers for modes, because the others are for macroblocks from other frames. -/
structure FilterDeltas where
  refFrame : Int := 0
  /-- For macroblocks with the mode B_PRED -/
  mode : Int := 0

/-- `mb_lf_adjustments()` (9.4, 19.2). The first flag turns the feature on, and the
    second one is there if numbers follow. In a key frame, all others are 0
    (`decode_loopfilter_header` in 20.4). -/
def mbLfAdjustments : Reader FilterDeltas :=
  let update : Reader FilterDeltas := do
    let refFrames ← repeated 4 (optional (signed 6) 0)
    let modes ← repeated 4 (optional (signed 6) 0)
    return { refFrame := refFrames[0]!, mode := modes[0]! }
  optional (optional update {}) {}

/-- The places of the steps in the tables of 14.1 (9.6). All but the first one are
    differences from it. -/
structure QuantIndices where
  yAc : Nat
  yDc : Int
  y2Dc : Int
  y2Ac : Int
  uvDc : Int
  uvAc : Int

/-- `quant_indices()` (9.6, 19.2) -/
def quantIndices : Reader QuantIndices := do
  let delta := optional (signed 4) 0
  return { yAc := ← literal 7, yDc := ← delta, y2Dc := ← delta, y2Ac := ← delta, uvDc := ← delta, uvAc := ← delta }

/-- `token_prob_update()` (9.9, 13.4, 19.2). 19.2 calls the flags L(1), but the text
    and the code in 13.4 are right: they have probabilities, too. -/
def tokenProbUpdate : Reader (Array (Array (Array (Array Nat)))) :=
  (coeffUpdateProbs.zip defaultCoeffProbs).mapM fun (us, ds) =>
    (us.zip ds).mapM fun (us, ds) =>
      (us.zip ds).mapM fun (us, ds) =>
        (us.zip ds).mapM fun (update, default) => do if ← readBool update then literal 8 else return default

/-- The frame header (9.2 to 9.11, 19.2) -/
structure Header where
  segmentation : Segmentation
  /-- `filter_type`: the simple filter (1) or the normal one (0) -/
  simpleFilter : Bool
  /-- `loop_filter_level` -/
  filterLevel : Nat
  sharpness : Nat
  deltas : FilterDeltas
  /-- The number of partitions with levels: 1, 2, 4 or 8 -/
  partitions : Nat
  quant : QuantIndices
  coeffProbs : Array (Array (Array (Array Nat)))
  /-- `prob_skip_false`. Without it (`mb_no_skip_coeff` is 0), no macroblock says
      that it has no levels. -/
  probSkipFalse : Option Nat

/-- `color_space` and `clamping_type` say that the colors are something else than
    YUV, which the RFC leaves to the future, and that no sample needs clamping
    (9.2). The RFC's decoder doesn't support them, but ffmpeg, libvpx and libwebp
    ignore both and always clamp, so a file may have any values there.
    `refresh_entropy_probs` is only for the next frames. -/
def frameHeader : Reader Header := do
  let _colorSpace ← flag
  let _clampingType ← flag
  let segmentation ← optional updateSegmentation {}
  let simpleFilter ← flag
  let filterLevel ← literal 6
  let sharpness ← literal 3
  let deltas ← mbLfAdjustments
  let partitions := 2 ^ (← literal 2)
  let quant ← quantIndices
  let _refreshEntropyProbs ← flag
  let coeffProbs ← tokenProbUpdate
  let probSkipFalse ← optional (some <$> literal 8) none
  return { segmentation, simpleFilter, filterLevel, sharpness, deltas, partitions, quant, coeffProbs, probSkipFalse }

/- ---- The other partitions ---- -/

/-- The partitions with levels, from byte i on (9.5). The sizes of all but the last
    one come first, with 3 bytes for each. The last one is the rest. -/
def tokenPartitions (f : File) (i count : Nat) : Read (List File) := do
  let sizes ← (List.range (count - 1)).mapM fun k => little f (i + 3 * k) 3
  go (i + 3 * (count - 1)) sizes
where
  go (i : Nat) : List Nat → Read (List File)
    | [] => return [← part f i (f.size - i)]
    | size :: rest => do return (← part f i size) :: (← go (i + size) rest)

end Kotsubu.Spec.Vp8
