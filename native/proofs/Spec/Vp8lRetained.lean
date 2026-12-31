import Spec.Vp8lLap
import Spec.Vp8lWholeRows

/-! # An earlier return and the last call

Select the view before later calls have reused its memory. The
suffix of the same walk delivers the final view too. Applying the
reader theorem to each observation equates the words, including
those which no longer have a physical slot at the end. -/

namespace Kotsubu.Spec.Vp8l.Retained
open Cache Kotsubu.Spec.Vp8l.Steps StepsFollowed

variable {any : Any} {c : Coding} {behind : Nat → Nat} {f : File}
  {s : State} {a b d : View} {last : Nat}

/-- Use the last call for every pixel. No information about the
    initial bytes is needed when the program starts at pixel zero. -/
theorem finalView (history : AtReturn any c behind f s a b d last)
    (zero : s.steps.done = 0) : Resumed any c behind f s d.word last := by
  intro picture
  obtain ⟨m, n, t, u, early, late, finish⟩ := history picture
  have both := early.piece.1.join late.piece.1
  refine ⟨m + n, u, ⟨both.took, both.first, both.boundary, both.advances, ?_, both.supplies⟩, finish⟩
  intro _ i old
  omega

theorem words (small : Small c) (right : Right behind f) {i j : Nat} {g : Grid Color}
    (pixels : readPixels c f i = .ok (g, j)) (bound : j < 2 ^ 32)
    {cache : Slots} (initial : Starts c.cacheBits cache)
    (empty : ∀ k, k < cacheSize c.cacheBits → s.stepsCache (280 + k) = simple cache k)
    (history : AtReturn any c behind f (stepsBegin any s i c.w (c.w * c.h) c.cacheBits) a b d last) :
    last = j ∧ ∀ k, k < c.w * c.h → k < b.done →
      b.word k = d.word k ∧ d.word k = argb g.values[k]! := by
  obtain ⟨endBit, here⟩ := resumed_picture small right pixels bound initial empty (history.resumed rfl)
  have later := (resumed_picture small right pixels bound initial empty (finalView history rfl)).2
  refine ⟨endBit, ?_⟩
  intro k inside old
  have earlier := here k inside
  rw [delivered, ite_eq_left old] at earlier
  exact ⟨earlier.trans (later k inside).symm, later k inside⟩

/-- For an ordinary cache or a green plane, take a pixel still in
    the row buffer, even if the last call used another format. -/
theorem live (stored : Stored b) {k : Nat} (lo : b.gone ≤ k) (hi : k < b.done)
    (retained : b.word k = d.word k) :
    if b.green then b.constant ||| (b.data (k - b.gone) <<< 8) = d.word k
    else ∀ lane < 4, b.data (4 * (k - b.gone) + lane) = channel (d.word k) lane := by
  rw [← retained]
  split
  · rename_i green
    have place := stored.current lo hi (lane := 0) (by simp [View.each, green])
    simp [View.each, green, channel] at place
    simp [View.word, green, place]
  · rename_i four
    intro lane within
    have place := stored.current lo hi (lane := lane) (by simpa [View.each, four])
    simpa [View.word, View.each, four] using place

/-- Whole colors in the fast loop have green before red and blue.
    After the lap the same pixel may have another address. -/
theorem whole (stored : Stored b) (four : b.green = false) {k lane : Nat}
    (lo : b.gone ≤ k) (hi : k < b.done) (within : lane < 4)
    (retained : (WholeRows.logical b).word k = (WholeRows.logical d).word k) :
    b.data (4 * (k - b.gone) + lane) =
      channel ((WholeRows.logical d).word k) (WholeWord.source lane) := by
  have place := stored.current lo hi (lane := lane) (by simpa [View.each, four])
  rw [show b.each = 4 by simp [View.each, four]] at place
  rw [← retained, place]
  exact WholeWord.byte _ lane within
/-- info: 'Kotsubu.Spec.Vp8l.Retained.finalView' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms finalView

/-- info: 'Kotsubu.Spec.Vp8l.Retained.words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms words

/-- info: 'Kotsubu.Spec.Vp8l.Retained.live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms live

/-- info: 'Kotsubu.Spec.Vp8l.Retained.whole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms whole

end Kotsubu.Spec.Vp8l.Retained
