import Spec.Vp8Header

/-! # How macroblocks are predicted (RFC 6386, 10 and 11)

A macroblock has 16 × 16 samples of brightness (Y), and 8 × 8 of each color
(U and V). Behind the frame header, the first partition says for each of them how
to predict it from its neighbours. Vp8Predict.lean has the meaning of the modes.

Squares of 4 × 4 samples are called subblocks. Those of a macroblock have the
numbers 0 to 15, row by row. -/

namespace Kotsubu.Spec.Vp8

/-- `intra_mbmode` (8.2) without B_PRED: DC_PRED, V_PRED, H_PRED and TM_PRED -/
inductive MbMode where
  | dc | v | h | tm
  deriving Repr, DecidableEq, Inhabited

/-- `intra_bmode` (11.2): B_DC_PRED, B_TM_PRED and so on. The order is that of
    `kfBmodeProbs`. -/
inductive BMode where
  | dc | tm | ve | he | ld | rd | vr | vl | hd | hu
  deriving Repr, DecidableEq, Inhabited

/-- `macroblock_header()` (19.3) -/
structure MbHeader where
  segment : Nat
  /-- `mb_skip_coeff`: the macroblock has no levels, and nothing about them is in
      the other partitions. -/
  skip : Bool
  /-- `intra_y_mode`. None is B_PRED: each subblock has a mode of its own. -/
  yMode : Option MbMode
  /-- `intra_b_mode` for all 16 subblocks. Without B_PRED, these are only for the
      probabilities of the next macroblocks. -/
  bModes : Array BMode
  /-- `intra_uv_mode` -/
  uvMode : MbMode
  deriving Inhabited

/-- `mb_segment_tree` (10) -/
def mbSegmentTree : Tree Nat := .node 0 (.node 1 (.leaf 0) (.leaf 1)) (.node 2 (.leaf 2) (.leaf 3))

/-- `kf_ymode_tree` (11.2) -/
def kfYmodeTree : Tree (Option MbMode) :=
  .node 0 (.leaf none) (.node 1
    (.node 2 (.leaf (some .dc)) (.leaf (some .v)))
    (.node 3 (.leaf (some .h)) (.leaf (some .tm))))

/-- `kf_ymode_prob` (11.2) -/
def kfYmodeProb : Array Nat := #[145, 156, 163, 128]

/-- `bmode_tree` (11.2) -/
def bmodeTree : Tree BMode :=
  .node 0 (.leaf .dc) <| .node 1 (.leaf .tm) <| .node 2 (.leaf .ve) <| .node 3
    (.node 4 (.leaf .he) (.node 5 (.leaf .rd) (.leaf .vr)))
    (.node 6 (.leaf .ld) (.node 7 (.leaf .vl) (.node 8 (.leaf .hd) (.leaf .hu))))

/-- `uv_mode_tree` (11.4) -/
def uvModeTree : Tree MbMode := .node 0 (.leaf .dc) (.node 1 (.leaf .v) (.node 2 (.leaf .h) (.leaf .tm)))

/-- `kf_uv_mode_prob` (11.4) -/
def kfUvModeProb : Array Nat := #[142, 114, 183]

#guard mbSegmentTree.codes == [("00", 0), ("01", 1), ("10", 2), ("11", 3)]
#guard kfYmodeTree.codes == [("0", none), ("100", some .dc), ("101", some .v), ("110", some .h), ("111", some .tm)]
#guard uvModeTree.codes == [("0", .dc), ("10", .v), ("110", .h), ("111", .tm)]
-- In the RFC's comments, the last four have a 1 too much. Its array is right.
#guard bmodeTree.codes == [("0", .dc), ("10", .tm), ("110", .ve), ("11100", .he), ("111010", .rd), ("111011", .vr),
  ("11110", .ld), ("111110", .vl), ("1111110", .hd), ("1111111", .hu)]

/-- The mode of all subblocks in a macroblock without B_PRED, as a context for others
    (11.3) -/
def MbMode.context : MbMode → BMode
  | .dc => .dc
  | .v => .ve
  | .h => .he
  | .tm => .tm

/-- The modes of the 16 subblocks of a macroblock with B_PRED (11.2, 11.3). The
    probabilities depend on the modes above and to the left. At the edges of a
    macroblock, these are in its neighbours. At those of the frame, they are
    B_DC_PRED. -/
def readBModes (above left : Option MbHeader) : Reader (Array BMode) :=
  (List.range 16).foldlM (init := #[]) fun modes i => do
    let outside (mb : Option MbHeader) (k : Nat) : BMode := (mb.map (·.bModes[k]!)).getD .dc
    let a := if i < 4 then outside above (i + 12) else modes[i - 4]!
    let l := if i % 4 = 0 then outside left (i + 3) else modes[i - 1]!
    return modes.push (← bmodeTree.read kfBmodeProbs[a.ctorIdx]![l.ctorIdx]!)

/-- `macroblock_header()` for a key frame (19.3), after the macroblocks above and to
    the left -/
def macroblockHeader (h : Header) (above left : Option MbHeader) : Reader MbHeader := do
  let segment ← match h.segmentation.probs with
    | some probs => mbSegmentTree.read probs
    | none => pure 0
  let skip ← match h.probSkipFalse with
    | some prob => readBool prob
    | none => pure false
  let yMode ← kfYmodeTree.read kfYmodeProb
  let bModes ← match yMode with
    | some mode => pure (.replicate 16 mode.context)
    | none => readBModes above left
  let uvMode ← uvModeTree.read kfUvModeProb
  return { segment, skip, yMode, bModes, uvMode }

/-- What is above and to the left of number i in a list of macroblocks: rows of w,
    whose first ones are known -/
def neighbours (w : Nat) (known : Array α) (i : Nat) : Option α × Option α :=
  (if i < w then none else known[i - w]?, if i % w = 0 then none else known[i - 1]?)

/-- The headers of w × h macroblocks, row by row -/
def macroblockHeaders (header : Header) (w h : Nat) : Reader (Array MbHeader) :=
  (List.range (w * h)).foldlM (init := #[]) fun known i => do
    let (above, left) := neighbours w known i
    return known.push (← macroblockHeader header above left)

end Kotsubu.Spec.Vp8
