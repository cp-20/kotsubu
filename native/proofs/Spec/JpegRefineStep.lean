import Spec.JpegRefineWords
import Spec.JpegWalkBits

/-! # A new signed coefficient or a run of sixteen vacant places

A correction bit belongs to an old level and never to the new
one. A complete run skips fifteen zeros and writes zero to the
sixteenth. Unlike a new coefficient, this cannot end the band. -/

namespace Kotsubu.Spec.Jpeg.RefineStep
open Writer Coefficient Refine RefineWords WalkBits

def value (positive : Bool) (low : Nat) : Int := if positive then 2 ^ low else -(2 ^ low)

def after (scan : Scan) (c : Cursor) (xs : Path) (v : Int) (input : List Bool) :=
  (atBit (walk scan c xs) (c.bit + input.length)).put v

def skip := token 240 240 ⟨0, 0⟩

theorem skipValue : TokenBuffer.value 2 skip = 240 <<< 23 := by decide

theorem fresh (positive : Bool) (low : Nat) :
    Jpeg.extend positive.toNat 1 * 2 ^ low = value positive low := by
  cases positive <;> simp [Jpeg.extend, value]

theorem skipFits : Events.fits 2 [skip] := by
  intro t ht
  obtain rfl := List.mem_singleton.mp ht
  exact ⟨by decide, ⟨0, Fields.Shape.zeros (side := 0) (by decide) (.inr (.inl ⟨rfl, rfl⟩))⟩,
    by omega⟩

theorem level {s : HeaderNames.Scan} {scan : Scan} {c : Cursor} {xs : Path} {w file tail}
    (positive : Bool) (ok : Valid scan c xs)
    (empty : (walk scan c xs).levels[(walk scan c xs).k]! = 0)
    (inside : (walk scan c xs).k ≤ scan.last) (small : scan.last < 64)
    (width : 1 + scan.low ≤ scan.bits + 2) (clean : Word.Clean w)
    (placed : w.bits .jpeg ++ tail = bits xs)
    (known : Decoded.Prepared s (sign (zeros xs) positive w))
    (feed : Feeds .jpeg file c.bit (s.stream [sign (zeros xs) positive w] ++ tail)) :
    scan.laterAc (book s 2) file c = .ok (after scan c xs (value positive scan.low)
      (s.stream [sign (zeros xs) positive w] ++ tail)) := by
  obtain ⟨j, got, raw, rest, used⟩ := signRead clean known feed
  rw [placed] at rest
  have corrected := WalkBits.next ok empty inside small rest
  have equal : j + 1 + (bits xs).length =
      c.bit + (s.stream [sign (zeros xs) positive w] ++ tail).length := by
    rw [← placed, List.length_append, List.length_append]
    have len : (w.bits .jpeg).length = w.size := by simp [Word.bits]
    omega
  rw [equal] at corrected
  have first : (16 * zeros xs + 1) / 16 = zeros xs := by omega
  have last : (16 * zeros xs + 1) % 16 = 1 := by omega
  unfold atBit at corrected
  simp only [Scan.laterAc, got, read_bind, first, last, Nat.one_ne_zero, false_and, ite_false,
    rule, Nat.le_refl, decide_true, width, Bool.or_true, ite_true, raw, fresh, corrected, inside,
    Bool.true_or, read_pure]
  rfl

theorem skipped {s : HeaderNames.Scan} {scan : Scan} {c : Cursor} {xs : Path} {file}
    (ok : Valid scan c xs) (empty : (walk scan c xs).levels[(walk scan c xs).k]! = 0)
    (inside : (walk scan c xs).k < scan.last) (small : scan.last < 64)
    (full : zeros xs = 15) (known : Decoded.Prepared s skip)
    (feed : Feeds .jpeg file c.bit (s.stream [skip] ++ bits xs)) :
    scan.laterAc (book s 2) file c = .ok (after scan c xs 0 (s.stream [skip] ++ bits xs)) := by
  unfold skip at known feed
  obtain ⟨j, got, rest, used⟩ := field known feed
  change Feeds .jpeg file j (bits xs) at rest
  change j = c.bit + (s.stream [skip]).length at used
  have corrected := WalkBits.next ok empty (Nat.le_of_lt inside) small rest
  have same : j + (bits xs).length = c.bit + (s.stream [skip] ++ bits xs).length := by
    rw [used, List.length_append, Nat.add_assoc]
  rw [same, full] at corrected
  unfold atBit at corrected
  have more := Nat.le_of_lt inside
  simp [Scan.laterAc, got, read_bind, rule, highBits, Jpeg.extend, corrected,
    inside, more, read_pure, after, atBit]

/-- info: 'Kotsubu.Spec.Jpeg.RefineStep.skipValue' does not depend on any axioms -/
#guard_msgs in #print axioms skipValue

/-- info: 'Kotsubu.Spec.Jpeg.RefineStep.fresh' depends on axioms: [propext] -/
#guard_msgs in #print axioms fresh

/-- info: 'Kotsubu.Spec.Jpeg.RefineStep.skipFits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms skipFits

/-- info: 'Kotsubu.Spec.Jpeg.RefineStep.level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms level

/-- info: 'Kotsubu.Spec.Jpeg.RefineStep.skipped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms skipped

end Kotsubu.Spec.Jpeg.RefineStep
