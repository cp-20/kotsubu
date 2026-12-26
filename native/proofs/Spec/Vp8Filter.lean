import Spec.Vp8Predict

/-! # The loop filter (RFC 6386, 15)

After all predictions, a filter smoothes the edges between macroblocks, and those
between the subblocks in them. A large difference between two sides of an edge is
a part of the picture. The filter only touches the smaller ones, which come from
the large steps of levels.

The functions have the names of the RFC, and P3 to P0 and Q0 to Q3 are the samples
before and after an edge. -/

namespace Kotsubu.Spec.Vp8

/- ---- The strength of the filter ---- -/

/-- The level of the filter for a macroblock (9.3, 9.4, `calculate_filter_parameters`
    in 20.6). It's clamped to 0 .. 63 after the change for the segment, and once more
    at the end. libwebp and ffmpeg only do the latter. The level 0 of a frame turns
    off the filter everywhere (15). -/
def Header.filterLevelOf (h : Header) (segment : Nat) (bPred : Bool) : Nat :=
  let clamp63 (level : Int) : Int := max 0 (min 63 level)
  let change := h.segmentation.filterLevel[segment]!
  let level := clamp63 (if h.segmentation.absolute then change else h.filterLevel + change)
  let level := clamp63 (level + h.deltas.refFrame + if bPred then h.deltas.mode else 0)
  if h.filterLevel = 0 then 0 else level.toNat

/-- The thresholds for a level and the sharpness (15.4). `hev_threshold` is the one
    for key frames. -/
structure Thresholds where
  interiorLimit : Nat
  mbedgeLimit : Nat
  subBedgeLimit : Nat
  hevThreshold : Nat
  deriving DecidableEq

def thresholds (level sharpness : Nat) : Thresholds :=
  let limit := if sharpness = 0 then level else min (level / if sharpness > 4 then 4 else 2) (9 - sharpness)
  let interiorLimit := max 1 limit
  { interiorLimit
    mbedgeLimit := (level + 2) * 2 + interiorLimit
    subBedgeLimit := level * 2 + interiorLimit
    hevThreshold := if level ≥ 40 then 2 else if level ≥ 15 then 1 else 0 }

/- ---- A segment ---- -/

/-- The samples across an edge at one place, 4 on each side (15.1, 15.3) -/
structure Segment where
  p3 : Nat
  p2 : Nat
  p1 : Nat
  p0 : Nat
  q0 : Nat
  q1 : Nat
  q2 : Nat
  q3 : Nat

/-- `c` (15.2): clamp to 8 bits with a sign -/
def c (v : Int) : Int := max (-128) (min 127 v)

/-- `u2s` (15.2) -/
def u2s (v : Nat) : Int := v - 128

/-- `s2u` (15.2) -/
def s2u (v : Int) : Nat := (c v + 128).toNat

/-- The distance of two samples, `abs(p - q)` in the RFC -/
def apart (p q : Nat) : Nat := (p - q : Int).natAbs

/-- `common_adjust` (15.2). The number is the `a` that it returns. -/
def commonAdjust (useOuterTaps : Bool) (s : Segment) : Segment × Int :=
  let p1 := u2s s.p1
  let p0 := u2s s.p0
  let q0 := u2s s.q0
  let q1 := u2s s.q1
  let a := c ((if useOuterTaps then c (p1 - q1) else 0) + 3 * (q0 - p0))
  let b := c (a + 3) >>> 3
  let a := c (a + 4) >>> 3
  ({ s with q0 := s2u (q0 - a), p0 := s2u (p0 + b) }, a)

/-- `simple_segment` (15.2) -/
def simpleSegment (edgeLimit : Nat) (s : Segment) : Segment :=
  if apart s.p0 s.q0 * 2 + apart s.p1 s.q1 / 2 ≤ edgeLimit then (commonAdjust true s).1 else s

/-- `filter_yes` (15.3) -/
def filterYes (interior edge : Nat) (s : Segment) : Bool :=
  apart s.p0 s.q0 * 2 + apart s.p1 s.q1 / 2 ≤ edge
    && apart s.p3 s.p2 ≤ interior && apart s.p2 s.p1 ≤ interior && apart s.p1 s.p0 ≤ interior
    && apart s.q3 s.q2 ≤ interior && apart s.q2 s.q1 ≤ interior && apart s.q1 s.q0 ≤ interior

/-- `hev` (15.3): high edge variance -/
def hev (threshold : Nat) (s : Segment) : Bool := apart s.p1 s.p0 > threshold || apart s.q1 s.q0 > threshold

/-- `subblock_filter` (15.3) -/
def subblockFilter (t : Thresholds) (s : Segment) : Segment :=
  if filterYes t.interiorLimit t.subBedgeLimit s then
    let hv := hev t.hevThreshold s
    let (adjusted, a) := commonAdjust hv s
    let a := (a + 1) >>> 1
    if hv then adjusted else { adjusted with q1 := s2u (u2s s.q1 - a), p1 := s2u (u2s s.p1 + a) }
  else s

/-- `MBfilter` (15.3) -/
def mbFilter (t : Thresholds) (s : Segment) : Segment :=
  if filterYes t.interiorLimit t.mbedgeLimit s then
    if hev t.hevThreshold s then (commonAdjust true s).1
    else
      let w := c (c (u2s s.p1 - u2s s.q1) + 3 * (u2s s.q0 - u2s s.p0))
      let a27 := c ((27 * w + 63) >>> 7)
      let a18 := c ((18 * w + 63) >>> 7)
      let a9 := c ((9 * w + 63) >>> 7)
      { s with
        q0 := s2u (u2s s.q0 - a27), p0 := s2u (u2s s.p0 + a27)
        q1 := s2u (u2s s.q1 - a18), p1 := s2u (u2s s.p1 + a18)
        q2 := s2u (u2s s.q2 - a9), p2 := s2u (u2s s.p2 + a9) }
  else s

/- ---- How much it changes ---- -/

private theorem apart_add {v : Nat} (h : v ≤ 255) (a : Int) : apart (s2u (u2s v + a)) v ≤ a.natAbs := by
  unfold apart s2u u2s c
  omega

private theorem apart_sub {v : Nat} (h : v ≤ 255) (a : Int) : apart (s2u (u2s v - a)) v ≤ a.natAbs := by
  unfold apart s2u u2s c
  omega

private theorem c_le (v : Int) : (c v).natAbs ≤ v.natAbs := by
  unfold c
  omega

/-- What passes `filter_yes` with this limit is a small step. -/
private theorem step_le {interior edge : Nat} {s : Segment} (yes : filterYes interior edge s) (outer : Int)
    (h : outer.natAbs ≤ apart s.p1 s.q1) : (outer + 3 * (u2s s.q0 - u2s s.p0)).natAbs ≤ 2 * edge + 1 := by
  simp only [filterYes, Bool.and_eq_true, decide_eq_true_eq] at yes
  unfold apart at *
  unfold u2s
  omega

private theorem outer_le (s : Segment) : (c (u2s s.p1 - u2s s.q1)).natAbs ≤ apart s.p1 s.q1 := by
  refine Nat.le_trans (c_le _) ?_
  unfold apart u2s
  omega

/-- A third of a part of the step, as `common_adjust` rounds it -/
private theorem shifted_le {a : Int} {edge : Nat} (h : a.natAbs ≤ 2 * edge + 1) (more : Int) (small : 3 ≤ more ∧ more ≤ 4) :
    4 * (c (a + more) >>> 3).natAbs ≤ edge + 2 := by
  rw [Int.shiftRight_eq_div_pow]
  unfold c
  simp only [Nat.reducePow, Int.cast_ofNat_Int]
  omega

private theorem adjust_le {interior edge : Nat} {s : Segment} (yes : filterYes interior edge s) (outer : Bool) :
    let a := c ((if outer then c (u2s s.p1 - u2s s.q1) else 0) + 3 * (u2s s.q0 - u2s s.p0))
    a.natAbs ≤ 2 * edge + 1 := by
  refine Nat.le_trans (c_le _) (step_le yes _ ?_)
  cases outer
  · simp
  · simpa using outer_le s

/-- Whatever is on the other side of an edge in a macroblock, its samples change by a quarter of the
    limit at most, up to rounding. -/
theorem subblockFilter_bounded (t : Thresholds) (s : Segment) (h : s.p1 ≤ 255 ∧ s.p0 ≤ 255 ∧ s.q0 ≤ 255 ∧ s.q1 ≤ 255) :
    let new := subblockFilter t s
    new.p3 = s.p3 ∧ new.p2 = s.p2 ∧ 4 * apart new.p1 s.p1 ≤ t.subBedgeLimit + 2 ∧ 4 * apart new.p0 s.p0 ≤ t.subBedgeLimit + 2 ∧
      4 * apart new.q0 s.q0 ≤ t.subBedgeLimit + 2 ∧ 4 * apart new.q1 s.q1 ≤ t.subBedgeLimit + 2 ∧ new.q2 = s.q2 ∧ new.q3 = s.q3 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have same (v : Nat) : apart v v = 0 := by simp [apart]
  unfold subblockFilter
  split
  case isFalse => simp [same]
  case isTrue yes =>
    have small := adjust_le yes (hev t.hevThreshold s)
    have b := shifted_le small 3 (by omega)
    have a := shifted_le small 4 (by omega)
    dsimp only [commonAdjust] at *
    generalize c (c _ + 3) >>> 3 = b' at *
    generalize c (c _ + 4) >>> 3 = a' at *
    have half : ((a' + 1) >>> 1).natAbs ≤ a'.natAbs := by
      rw [Int.shiftRight_eq_div_pow]
      simp only [Nat.reducePow, Int.cast_ofNat_Int]
      omega
    have p0 := apart_add h2 b'
    have q0 := apart_sub h3 a'
    have p1 := apart_add h1 ((a' + 1) >>> 1)
    have q1 := apart_sub h4 ((a' + 1) >>> 1)
    split <;> refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, rfl, rfl⟩ <;> dsimp only <;> (try rw [same]) <;> omega

/-- The same for an edge between macroblocks, where they change by 27 / 64 of the limit at most -/
theorem mbFilter_bounded (t : Thresholds) (s : Segment)
    (h : s.p2 ≤ 255 ∧ s.p1 ≤ 255 ∧ s.p0 ≤ 255 ∧ s.q0 ≤ 255 ∧ s.q1 ≤ 255 ∧ s.q2 ≤ 255) :
    let new := mbFilter t s
    new.p3 = s.p3 ∧ new.q3 = s.q3 ∧ ∀ change ∈ [apart new.p2 s.p2, apart new.p1 s.p1, apart new.p0 s.p0,
      apart new.q0 s.q0, apart new.q1 s.q1, apart new.q2 s.q2], 64 * change ≤ 27 * t.mbedgeLimit + 64 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have same (v : Nat) : apart v v = 0 := by simp [apart]
  unfold mbFilter
  split
  case isFalse => simp [same]
  case isTrue yes =>
    have small := adjust_le yes true
    split
    · have b := shifted_le small 3 (by omega)
      have a := shifted_le small 4 (by omega)
      dsimp only [commonAdjust] at *
      generalize c (c _ + 3) >>> 3 = b' at *
      generalize c (c _ + 4) >>> 3 = a' at *
      have p0 := apart_add h3 b'
      have q0 := apart_sub h4 a'
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and, same]
      omega
    · simp only [reduceIte] at small
      dsimp only
      generalize c (c (u2s s.p1 - u2s s.q1) + 3 * (u2s s.q0 - u2s s.p0)) = w at *
      have part (k : Int) (hk : 0 ≤ k ∧ k ≤ 27) (exact : k = 27 ∨ k = 18 ∨ k = 9) :
          64 * (c ((k * w + 63) >>> 7)).natAbs ≤ 27 * t.mbedgeLimit + 64 := by
        have := c_le ((k * w + 63) >>> 7)
        rw [Int.shiftRight_eq_div_pow] at *
        simp only [Nat.reducePow, Int.cast_ofNat_Int] at *
        rcases exact with rfl | rfl | rfl <;> omega
      have a27 := part 27 (by omega) (by omega)
      have a18 := part 18 (by omega) (by omega)
      have a9 := part 9 (by omega) (by omega)
      have := apart_add h1 (c ((9 * w + 63) >>> 7))
      have := apart_add h2 (c ((18 * w + 63) >>> 7))
      have := apart_add h3 (c ((27 * w + 63) >>> 7))
      have := apart_sub h4 (c ((27 * w + 63) >>> 7))
      have := apart_sub h5 (c ((18 * w + 63) >>> 7))
      have := apart_sub h6 (c ((9 * w + 63) >>> 7))
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and]
      omega

/- ---- The whole plane ---- -/

/-- The same plane with another sample in column x of row y -/
def Samples.set (plane : Samples) (x y value : Nat) : Samples where
  w := plane.w
  h := plane.h
  values := plane.values.setIfInBounds (y * plane.w + x) value
  size := by simp [plane.size]

/-- Filter the n segments of an edge. The first sample behind it is at (x, y). A
    vertical edge has segments from left to right. -/
def filterEdge (filter : Segment → Segment) (vertical : Bool) (x y n : Nat) (plane : Samples) : Samples :=
  (List.range n).foldl (init := plane) fun plane i =>
    let column (k : Nat) := if vertical then x + k - 4 else x + i
    let row (k : Nat) := if vertical then y + i else y + k - 4
    let old (k : Nat) := plane.at (column k) (row k)
    let new := filter ⟨old 0, old 1, old 2, old 3, old 4, old 5, old 6, old 7⟩
    [new.p3, new.p2, new.p1, new.p0, new.q0, new.q1, new.q2, new.q3].zipIdx.foldl (init := plane)
      fun plane (value, k) => plane.set (column k) (row k) value

/-- What the filter has to know about a macroblock -/
structure Filtered where
  level : Nat
  /-- Does it have B_PRED or any levels? Otherwise the edges in it stay as they are
      (15.1). -/
  inner : Bool

/-- The four steps for one macroblock (15.1). It has n × n samples in this plane, from
    (x, y) on. -/
def filterMacroblock (simple : Bool) (sharpness n x y : Nat) (mb : Filtered) (plane : Samples) : Samples :=
  let t := thresholds mb.level sharpness
  let outer := if simple then simpleSegment t.mbedgeLimit else mbFilter t
  let inner := if simple then simpleSegment t.subBedgeLimit else subblockFilter t
  let places := if mb.inner then (List.range (n / 4 - 1)).map fun k => 4 * (k + 1) else []
  let left := fun plane => if x > 0 then filterEdge outer true x y n plane else plane
  let vertical := fun plane => places.foldl (fun plane k => filterEdge inner true (x + k) y n plane) plane
  let top := fun plane => if y > 0 then filterEdge outer false x y n plane else plane
  let horizontal := fun plane => places.foldl (fun plane k => filterEdge inner false x (y + k) n plane) plane
  if mb.level = 0 then plane else horizontal (top (vertical (left plane)))

/-- The filter for a plane, whose macroblocks have n × n samples: w in each row (15.1) -/
def filterPlane (simple : Bool) (sharpness n w : Nat) (mbs : Array Filtered) (plane : Samples) : Samples :=
  mbs.zipIdx.foldl (init := plane) fun plane (mb, i) =>
    filterMacroblock simple sharpness n (n * (i % w)) (n * (i / w)) mb plane

end Kotsubu.Spec.Vp8
