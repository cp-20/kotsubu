import Spec.JpegACChange

/-! # The progressive square before and after one position

The part already visited holds the values at the finer scale.
Nothing changes in the unread suffix. The bit position and
pending end count may move independently of this array. -/

namespace Kotsubu.Spec.Jpeg.ACState
open ACChange

def Through (low : Nat) (xs : Nat → Cell) (c : Cursor) :=
  c.levels.size = 64 ∧ ∀ i, i < 64 →
    c.levels[i]? = some (if i < c.k then after low (xs i) else before (xs i))

theorem same {low xs c d} (ok : Through low xs c)
    (pos : Cursor.k d = c.k) (held : d.levels = c.levels) : Through low xs d := by
  simpa only [Through, held, pos] using ok

theorem current {low xs c} (ok : Through low xs c) (inside : c.k < 64) :
    c.levels[c.k]! = before (xs c.k) := by
  have h := ok.2 c.k inside
  simp [getElem!_def, h]

theorem put {low xs c v} (ok : Through low xs c) (atPos : v = after low (xs c.k)) :
    Through low xs (c.put v) := by
  unfold Cursor.put
  refine ⟨by rw [Array.size_setIfInBounds, ok.1], ?_⟩
  intro i hi
  rw [Array.getElem?_setIfInBounds]
  by_cases here : i = c.k
  · subst i
    simp [ok.1, hi, atPos]
  · simp [Ne.symm here, ok.2 i hi, show i < c.k + 1 ↔ i < c.k by omega]

theorem blank {low xs c} (ok : Through low xs c) (zero : xs c.k = .blank) :
    Through low xs { c with k := c.k + 1 } := by
  refine ⟨ok.1, ?_⟩
  intro i hi
  rw [ok.2 i hi]
  by_cases here : i = c.k
  · subst i; simp [zero, before, after]
  · simp only [show i < c.k + 1 ↔ i < c.k by omega]

theorem old {scan : Scan} {xs c v b} (ok : Through scan.low xs c) (inside : c.k < 64)
    (known : xs c.k = .old v b) :
    Through scan.low xs (Refine.step scan c (some b)) := by
  have prev := current ok inside
  rw [known, before] at prev
  have moved : Through scan.low xs { c with bit := c.bit + 1 } := same ok rfl rfl
  refine put moved ?_
  change Refine.update scan.low c.levels[c.k]! b = after scan.low (xs c.k)
  rw [prev, known, after]

theorem past {low xs c} (ok : Through low xs c) (i : Nat) (done : i < c.k) (inside : i < 64) :
    c.levels[i]? = some (after low (xs i)) := by rw [ok.2 i inside, ite_eq_left done]

theorem ahead {low xs c} (ok : Through low xs c) (i : Nat) (left : c.k ≤ i) (inside : i < 64) :
    c.levels[i]? = some (before (xs i)) := by rw [ok.2 i inside, ite_eq_right (by omega)]

/-- info: 'Kotsubu.Spec.Jpeg.ACState.same' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms same

/-- info: 'Kotsubu.Spec.Jpeg.ACState.current' depends on axioms: [propext] -/
#guard_msgs in #print axioms current

/-- info: 'Kotsubu.Spec.Jpeg.ACState.put' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms put

/-- info: 'Kotsubu.Spec.Jpeg.ACState.blank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms blank

/-- info: 'Kotsubu.Spec.Jpeg.ACState.old' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms old

/-- info: 'Kotsubu.Spec.Jpeg.ACState.past' does not depend on any axioms -/
#guard_msgs in #print axioms past

/-- info: 'Kotsubu.Spec.Jpeg.ACState.ahead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ahead

end Kotsubu.Spec.Jpeg.ACState
