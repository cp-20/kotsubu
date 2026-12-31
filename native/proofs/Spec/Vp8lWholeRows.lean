import Spec.Vp8lWholeWord

/-! # Whole colors in strips returned by the reader

Keep the bytes and positions of each actual return, including pixels
from an earlier copy. Compare the watched word in the order of the
walk only when forming the call history. A later move may overwrite
the bytes of the selected strip. -/

namespace Kotsubu.Spec.Vp8l.WholeRows
open Cache Kotsubu.Spec.Vp8l.Steps StepsFollowed WholeWord

def logical (b : View) : View :=
  {b with green := false, note := fun i => restore (b.note i)}

variable {any : Any} {c : Coding} {behind picture : Nat → Nat} {f : File}
  {n : Nat} {s t : State} {a b d : View}

theorem stays (kept : Stays a b) (four : a.green = false) :
    Stays (logical a) (logical b) := by
  refine ⟨kept.same, fun h => h, ?_⟩
  intro i old
  have before := kept.note i old
  simp [four] at before
  simp [logical, before]

theorem call (four : a.green = false) (kept : Stays a b)
    (took : run any c behind picture f n s = .ok t)
    (first : ∀ k, k < n → ∀ u, run any c behind picture f k s = .ok u → ¬ Complete u)
    (boundary : t.steps.wrong = 0 → t.steps.part = 0)
    (moves : t.steps.wrong = 0 → s.steps.done ≤ t.steps.done)
    (atEnds : t.steps.wrong = 0 → s.steps.done = a.done ∧ t.steps.done = b.done)
    (supplies : t.steps.wrong = 0 → ∀ i, a.done ≤ i → i < b.done →
      restore (b.note i) = picture i) :
    Call any c behind picture f n s t (logical a) (logical b) :=
  ⟨took, first, boundary, moves, atEnds, stays kept four, supplies⟩

theorem returned {start count pos : Nat} (placed : Cache.Placed b start count pos)
    (four : b.green = false) (k : Nat) (inside : k < count)
    (lane : Nat) (within : lane < 4) :
    b.data (pos + 4 * k + lane) = channel ((logical b).word (start + k)) (source lane) := by
  have slot := placed.byte k inside lane (by simpa [View.each, four])
  rw [show b.each = 4 by simp [View.each, four]] at slot
  rw [slot]
  exact WholeWord.byte _ lane within

theorem read (small : Small c) (right : Right behind f) {i j : Nat} {g : Grid Color}
    (pixels : readPixels c f i = .ok (g, j)) (bound : j < 2 ^ 32)
    {cache : Slots} (initial : Starts c.cacheBits cache)
    (empty : ∀ k, k < cacheSize c.cacheBits → s.stepsCache (280 + k) = simple cache k)
    {last y rows pos : Nat}
    (r : AtReturn any c behind f (stepsBegin any s i c.w (c.w * c.h) c.cacheBits)
      (logical a) (logical b) (logical d) last)
    (placed : Cache.Placed b (y * c.w) (rows * c.w) pos) (four : b.green = false)
    (room : y + rows ≤ c.h) :
    last = j ∧ ∀ k, k < rows * c.w → ∀ lane, lane < 4 →
      b.data (pos + 4 * k + lane) = channel (argb g.values[y * c.w + k]!) (source lane) := by
  obtain ⟨endBit, colors⟩ := resumed_picture small right pixels bound initial empty (r.resumed rfl)
  refine ⟨endBit, ?_⟩
  intro k inside lane within
  have ready := placed.ready
  have room' := Nat.mul_le_mul_right c.w room
  rw [Nat.add_mul, Nat.mul_comm c.h] at room'
  have word := colors (y * c.w + k) (by omega)
  have deliveredHere : y * c.w + k < (logical b).done := by
    change y * c.w + k < b.done
    omega
  rw [delivered, ite_eq_left deliveredHere] at word
  rw [returned placed four k inside lane within, word]
/-- info: 'Kotsubu.Spec.Vp8l.WholeRows.stays' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms stays

/-- info: 'Kotsubu.Spec.Vp8l.WholeRows.call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms call

/-- info: 'Kotsubu.Spec.Vp8l.WholeRows.returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms returned

/-- info: 'Kotsubu.Spec.Vp8l.WholeRows.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms read

end Kotsubu.Spec.Vp8l.WholeRows
