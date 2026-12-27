import Spec.Vp8DrawnRows

/-! # What z3 proves about smoothing, and what follows from it

As in Vp8DrawnBlocks.lean, each condition is a proof in ../../test/formulas.mjs with this name. Together they say
that a macroblock is put into the picture and smoothed as the definition does it. -/

namespace Kotsubu.Spec.Vp8.Drawn

open Sides Smoothed

/-- Smooth these edges one after the other, with anything that one place of an edge can do. -/
def smoothAll (seam : (outer : Bool) → Segment → Segment) (n x y : Nat) (edges : List Edge) (plane : Samples) : Samples :=
  edges.foldl (init := plane) fun plane e => filterEdge (seam e.outer) e.vertical (if e.vertical then x + e.at_ else x) (if e.vertical then y else y + e.at_) n plane

/-- The limits as our reader has them, for edges between macroblocks and those inside of one -/
structure Limits where
  outer : Nat
  inner : Nat
  interior : Nat
  rough : Nat

def Limits.edge (l : Limits) (outer : Bool) : Nat := if outer then l.outer else l.inner

/-- `lossy_limits`: it compares with ≥ where the definition has >. The simple filter has no limit for neighbours, and each of its edges
    is rough. -/
def limitsFor (level sharpness : Nat) (simple : Bool) : Limits :=
  let t := thresholds level sharpness
  ⟨t.mbedgeLimit, t.subBedgeLimit, if simple then 255 else t.interiorLimit, if simple then 0 else t.hevThreshold + 1⟩

def _root_.Kotsubu.Spec.Vp8.Segment.bytes (s : Segment) : Prop := s.p3 ≤ 255 ∧ s.p2 ≤ 255 ∧ s.p1 ≤ 255 ∧ s.p0 ≤ 255 ∧ s.q0 ≤ 255 ∧ s.q1 ≤ 255 ∧ s.q2 ≤ 255 ∧ s.q3 ≤ 255

/-- `lossy_seam`: one place of an edge, for all samples and all limits up to 193 -/
structure Seam (seam : Limits → (outer : Bool) → Segment → Segment) : Prop where
  usual : ∀ (l : Limits) (outer : Bool) (s : Segment), s.bytes → l.edge outer ≤ 193 → l.interior ≤ 255 → 1 ≤ l.rough → l.rough ≤ 3 →
    let t : Thresholds := ⟨l.interior, l.edge outer, l.edge outer, l.rough - 1⟩
    seam l outer s = if outer then mbFilter t s else subblockFilter t s
  simple : ∀ (l : Limits) (outer : Bool) (s : Segment), s.bytes → l.edge outer ≤ 193 → l.interior = 255 → l.rough = 0 →
    seam l outer s = simpleSegment (l.edge outer) s

/-- What put_smoothed() gets for a macroblock -/
structure Settings where
  left : Bool
  above : Bool
  inside : Bool
  colors : Bool
  limits : Limits

/- ---- The filter of the definition ---- -/

/-- The definition smooths these edges. -/
theorem macroblock_edges (simple : Bool) (sharpness n x y : Nat) (mb : Filtered) (plane : Samples) :
    filterMacroblock simple sharpness n x y mb plane =
      let t := thresholds mb.level sharpness
      smoothAll (fun outer => if simple then simpleSegment (if outer then t.mbedgeLimit else t.subBedgeLimit) else if outer then mbFilter t else subblockFilter t) n x y
        (if mb.level = 0 then [] else edges n (decide (0 < x)) (decide (0 < y)) mb.inner) plane := by
  unfold filterMacroblock
  dsimp only
  by_cases off : mb.level = 0
  · rw [if_pos off, if_pos off]; rfl
  · rw [if_neg off, if_neg off]
    unfold smoothAll edges
    cases simple <;> cases mb.inner <;> by_cases a : 0 < x <;> by_cases b : 0 < y <;>
      simp [a, b, List.foldl_append, List.foldl_map]

/- ---- Bytes ---- -/

theorem s2u_le (v : Int) : s2u v ≤ 255 := by unfold s2u c; omega

theorem adjust_bytes (outer : Bool) (s : Segment) (h : s.bytes) : (commonAdjust outer s).1.bytes := by
  obtain ⟨a, b, c, d, e, f, g, i⟩ := h
  exact ⟨a, b, c, s2u_le _, s2u_le _, f, g, i⟩

theorem mb_bytes (t : Thresholds) (s : Segment) (h : s.bytes) : (mbFilter t s).bytes := by
  unfold mbFilter
  split
  · split
    · exact adjust_bytes _ s h
    · exact ⟨h.1, s2u_le _, s2u_le _, s2u_le _, s2u_le _, s2u_le _, s2u_le _, h.2.2.2.2.2.2.2⟩
  · exact h

theorem inner_bytes (t : Thresholds) (s : Segment) (h : s.bytes) : (subblockFilter t s).bytes := by
  unfold subblockFilter
  split
  · have := adjust_bytes (hev t.hevThreshold s) s h
    dsimp only
    split
    · exact this
    · obtain ⟨a, b, _, d, e, _, g, i⟩ := this
      exact ⟨a, b, s2u_le _, d, e, s2u_le _, g, i⟩
  · exact h

theorem simple_bytes (limit : Nat) (s : Segment) (h : s.bytes) : (simpleSegment limit s).bytes := by
  unfold simpleSegment
  split
  · exact adjust_bytes _ s h
  · exact h

/-- All samples are bytes. -/
def Bytes (p : Samples) : Prop := ∀ x y, p.at x y ≤ 255

theorem at_outside (p : Samples) {x y : Nat} (h : ¬(x < p.w ∧ y < p.h)) : p.at x y = 0 := by simp [Grid.at, Grid.get?, h]

theorem set_bytes {p : Samples} (h : Bytes p) (x y : Nat) {v : Nat} (small : v ≤ 255) : Bytes (p.set x y v) := by
  intro c r
  unfold Samples.set Grid.at Grid.get?
  dsimp only
  split
  · rw [Array.getElem?_setIfInBounds]
    split
    · split
      · exact small
      · decide
    · next inside _ =>
      have := h c r
      simpa [Grid.at, Grid.get?, inside] using this
  · decide

/-- Put the samples of a segment to their places. -/
def putSegment (column row : Nat → Nat) (new : Segment) (plane : Samples) : Samples :=
  [new.p3, new.p2, new.p1, new.p0, new.q0, new.q1, new.q2, new.q3].zipIdx.foldl (init := plane) fun plane (value, k) => plane.set (column k) (row k) value

theorem put_bytes (column row : Nat → Nat) {new : Segment} (small : new.bytes) {plane : Samples} (h : Bytes plane) : Bytes (putSegment column row new plane) := by
  obtain ⟨a, b, c, d, e, f, g, j⟩ := small
  unfold putSegment
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons, List.foldl_nil]
  exact set_bytes (set_bytes (set_bytes (set_bytes (set_bytes (set_bytes (set_bytes (set_bytes h _ _ a) _ _ b) _ _ c) _ _ d) _ _ e) _ _ f) _ _ g) _ _ j

/-- The samples of a segment -/
def getSegment (column row : Nat → Nat) (plane : Samples) : Segment :=
  let old (k : Nat) := plane.at (column k) (row k)
  ⟨old 0, old 1, old 2, old 3, old 4, old 5, old 6, old 7⟩

theorem get_bytes (column row : Nat → Nat) {plane : Samples} (h : Bytes plane) : (getSegment column row plane).bytes :=
  ⟨h _ _, h _ _, h _ _, h _ _, h _ _, h _ _, h _ _, h _ _⟩

theorem edge_steps (filter : Segment → Segment) (vertical : Bool) (x y n : Nat) (plane : Samples) :
    filterEdge filter vertical x y n plane = (List.range n).foldl (init := plane) fun plane i =>
      let column (k : Nat) := if vertical then x + k - 4 else x + i
      let row (k : Nat) := if vertical then y + i else y + k - 4
      putSegment column row (filter (getSegment column row plane)) plane := rfl

attribute [local irreducible] putSegment getSegment

theorem steps_same {A B : Samples → Nat → Samples} (one : ∀ plane i, Bytes plane → A plane i = B plane i ∧ Bytes (B plane i)) (l : List Nat) :
    ∀ plane, Bytes plane → l.foldl A plane = l.foldl B plane ∧ Bytes (l.foldl B plane) := by
  induction l with
  | nil => intro plane h; exact ⟨Eq.refl plane, h⟩
  | cons i l ih =>
    intro plane h
    rw [List.foldl_cons, List.foldl_cons, (one plane i h).1]
    exact ih _ (one plane i h).2

/-- On bytes, only what both functions do with bytes counts. -/
theorem edge_same {f g : Segment → Segment} (same : ∀ s : Segment, s.bytes → f s = g s) (small : ∀ s : Segment, s.bytes → (g s).bytes) (vertical : Bool) (x y n : Nat)
    {plane : Samples} (h : Bytes plane) : filterEdge f vertical x y n plane = filterEdge g vertical x y n plane ∧ Bytes (filterEdge g vertical x y n plane) := by
  rw [edge_steps, edge_steps]
  refine steps_same (fun plane i h => ?_) _ plane h
  dsimp only
  have b := get_bytes (fun k => if vertical then x + k - 4 else x + i) (fun k => if vertical then y + i else y + k - 4) h
  rw [same _ b]
  exact ⟨rfl, put_bytes _ _ (small _ b) h⟩

attribute [local irreducible] filterEdge

theorem all_same {f g : Bool → Segment → Segment} (same : ∀ outer (s : Segment), s.bytes → f outer s = g outer s) (small : ∀ outer (s : Segment), s.bytes → (g outer s).bytes)
    (n x y : Nat) (l : List Edge) {plane : Samples} (h : Bytes plane) :
    smoothAll f n x y l plane = smoothAll g n x y l plane ∧ Bytes (smoothAll g n x y l plane) := by
  unfold smoothAll
  induction l generalizing plane with
  | nil => exact ⟨rfl, h⟩
  | cons e l ih =>
    simp only [List.foldl_cons]
    have one := edge_same (same e.outer) (small e.outer) e.vertical (if e.vertical then x + e.at_ else x) (if e.vertical then y else y + e.at_) n h
    rw [one.1]
    exact ih one.2

theorem limits_small {level : Nat} (h : level ≤ 63) (sharpness : Nat) :
    let t := thresholds level sharpness
    t.mbedgeLimit ≤ 193 ∧ t.subBedgeLimit ≤ 193 ∧ t.interiorLimit ≤ 255 ∧ t.hevThreshold ≤ 2 := by
  unfold thresholds
  dsimp only
  have : (if sharpness = 0 then level else min (level / if sharpness > 4 then 4 else 2) (9 - sharpness)) ≤ 63 := by
    split
    · exact h
    · have : level / (if sharpness > 4 then 4 else 2) ≤ level := Nat.div_le_self _ _
      omega
  refine ⟨by omega, by omega, by omega, ?_⟩
  split
  · decide
  · split <;> decide

/-- The two proofs together: with the limits of a macroblock, our edges are those of the definition. -/
theorem seam_right {seam : Limits → Bool → Segment → Segment} (z : Seam seam) {level : Nat} (h : level ≤ 63) (sharpness : Nat) (simple outer : Bool) (s : Segment) (b : s.bytes) :
    let t := thresholds level sharpness
    seam (limitsFor level sharpness simple) outer s =
      (if simple then simpleSegment (if outer then t.mbedgeLimit else t.subBedgeLimit) else if outer then mbFilter t else subblockFilter t) s := by
  obtain ⟨l1, l2, l3, l4⟩ := limits_small h sharpness
  dsimp only
  cases simple
  · have := z.usual (limitsFor level sharpness false) outer s b (by cases outer <;> simp [Limits.edge, limitsFor, l1, l2]) (by simpa [limitsFor] using l3) (by simp [limitsFor])
      (by simp only [limitsFor, Bool.false_eq_true, ite_false]; omega)
    rw [this]
    cases outer
    · -- The filter for inner edges doesn't look at the other limit, and the other way around.
      simp [limitsFor, Limits.edge, subblockFilter]
    · simp [limitsFor, Limits.edge, mbFilter]
  · have := z.simple (limitsFor level sharpness true) outer s b (by cases outer <;> simp [Limits.edge, limitsFor, l1, l2]) (by simp [limitsFor]) (by simp [limitsFor])
    rw [this]
    cases outer <;> simp [limitsFor, Limits.edge]

theorem seam_bytes (simple outer : Bool) (t : Thresholds) (s : Segment) (b : s.bytes) :
    ((if simple then simpleSegment (if outer then t.mbedgeLimit else t.subBedgeLimit) else if outer then mbFilter t else subblockFilter t) s).bytes := by
  cases simple
  · cases outer
    · simpa using inner_bytes t s b
    · simpa using mb_bytes t s b
  · simpa using simple_bytes _ s b

/-- A plane where a macroblock was put, and smoothed with these settings (`lossy_placed`), is that of the definition. -/
theorem smoothing_right {seam : Limits → Bool → Segment → Segment} (z : Seam seam) (simple : Bool) (sharpness n x y : Nat) (mb : Filtered) (level : mb.level ≤ 63) {s : Settings}
    (left : s.left = (mb.level != 0 && decide (0 < x))) (above : s.above = (mb.level != 0 && decide (0 < y))) (inside : s.inside = (mb.level != 0 && mb.inner))
    (limits : s.limits = limitsFor mb.level sharpness simple) {plane : Samples} (h : Bytes plane) :
    smoothAll (seam s.limits) n x y (edges n s.left s.above s.inside) plane = filterMacroblock simple sharpness n x y mb plane := by
  rw [macroblock_edges, limits]
  dsimp only
  rw [(all_same (fun outer s b => seam_right z level sharpness simple outer s b) (fun outer s b => seam_bytes simple outer _ s b) n x y _ h).1]
  congr 1
  rw [left, above, inside]
  by_cases off : mb.level = 0
  · simp [off, edges]
  · have on : (mb.level != 0) = true := by simpa using off
    rw [if_neg off, on, Bool.true_and, Bool.true_and, Bool.true_and]

end Kotsubu.Spec.Vp8.Drawn
