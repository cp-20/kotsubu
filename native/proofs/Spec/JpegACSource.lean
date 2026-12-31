import Spec.JpegACLayout

/-! # The arrays on the two sides of an AC refinement scan

Inside the scan, q is the signed target coefficient. Outside,
it is the value already present, including the DC level. Those
outside values pass through unchanged. -/

namespace Kotsubu.Spec.Jpeg.ACSource
open ACChange ACState ACGap

def atScale (scan : Scan) (q : Nat → Int) (low i : Nat) :=
  if scan.first ≤ i ∧ i ≤ scan.last then approx low (q i) else q i

def cells (scan : Scan) (q : Nat → Int) (i : Nat) : Cell :=
  if scan.first ≤ i ∧ i ≤ scan.last then entry scan.low (q i)
  else if q i = 0 then .blank else .old (q i) false

def array (scan : Scan) (q : Nat → Int) (low : Nat) := Dense.array (atScale scan q low)

def initial (scan : Scan) (q : Nat → Int) (bit : Nat) : Cursor :=
  ⟨bit, 0, scan.first, array scan q (scan.low + 1)⟩

theorem source (scan : Scan) (q : Nat → Int) (i : Nat) :
    good (cells scan q i) ∧ before (cells scan q i) = atScale scan q (scan.low + 1) i ∧
      after scan.low (cells scan q i) = atScale scan q scan.low i := by
  unfold cells atScale
  split
  · exact measured _ _
  · split
    next zero => simp [good, before, after, zero]
    next nz => simp [good, before, after, Refine.update, nz]

theorem legal (scan : Scan) (q : Nat → Int) : sound (cells scan q) :=
  fun i => (source scan q i).1

theorem outside (scan : Scan) (q : Nat → Int) (i : Nat)
    (other : i < scan.first ∨ scan.last < i) (low : Nat) : atScale scan q low i = q i := by
  unfold atScale
  rw [ite_eq_right (by omega)]

theorem start (scan : Scan) (q : Nat → Int) (bit : Nat) :
    Through scan.low (cells scan q) (initial scan q bit) := by
  refine ⟨by simp [initial, array, Dense.array], ?_⟩
  intro i hi
  obtain ⟨_, coarse, fine⟩ := source scan q i
  simp only [initial, array, Dense.array, Array.getElem?_ofFn, hi, ↓reduceDIte, coarse, fine]
  by_cases early : i < scan.first
  · rw [ite_eq_left early, outside scan q i (.inl early), outside scan q i (.inl early)]
  · rw [ite_eq_right early]

theorem finished {scan : Scan} {q c} (held : Through scan.low (cells scan q) c)
    (endHere : c.k = scan.last + 1) : c.levels = array scan q scan.low := by
  apply Array.ext
  · simp [held.1, array, Dense.array]
  · intro i hi other
    have inside : i < 64 := by rw [held.1] at hi; exact hi
    have h := held.2 i inside
    obtain ⟨_, coarse, fine⟩ := source scan q i
    rw [Array.getElem?_eq_getElem hi, endHere, coarse, fine] at h
    have same : c.levels[i]'hi = atScale scan q scan.low i := by
      by_cases here : i < scan.last + 1
      · rw [ite_eq_left here] at h
        exact Option.some.inj h
      · have late : scan.last < i := by omega
        rw [ite_eq_right here, outside scan q i (.inr late)] at h
        rw [outside scan q i (.inr late)]
        exact Option.some.inj h
    simpa [array, Dense.array] using same

theorem full (scan : Scan) (q : Nat → Int) : array scan q 0 = Dense.array q := by
  have agree : atScale scan q 0 = q := by
    funext i
    simp [atScale, exactLevel]
  rw [array, agree]

/-- info: 'Kotsubu.Spec.Jpeg.ACSource.source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms source

/-- info: 'Kotsubu.Spec.Jpeg.ACSource.legal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms legal

/-- info: 'Kotsubu.Spec.Jpeg.ACSource.outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms outside

/-- info: 'Kotsubu.Spec.Jpeg.ACSource.start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms start

/-- info: 'Kotsubu.Spec.Jpeg.ACSource.finished' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms finished

/-- info: 'Kotsubu.Spec.Jpeg.ACSource.full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms full

end Kotsubu.Spec.Jpeg.ACSource
