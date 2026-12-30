import Spec.JpegLaneCovered

/-! # Choosing the end of a JPEG piece

A lane can stop at a restart or at the end of the bytes available in
this window. At a recorded block in the ordered walk, rejecting the
local read or finding the next bit beyond that stop is equivalent to
needing more data. Equality at the last bit is allowed. -/

namespace Kotsubu.Spec.Jpeg.WalkFollowed.Parallel

open TablesSame
open Broken (Scanned)
open Places (Alike)

namespace Listed

variable {o : Order} {f : File} {input component : Nat → Nat} {first count : Nat}
  {seg : Segment} {final : Array Squares} {any : Any} {buf : ScanFollowed.Any}
  {j i : Nat} {t : ScanFollowed.State} {w : State} {d : ListData} {b : Block}

/-- All levels, including the DC difference obtained by the fast
    lookup or its escape, and the bit of the next number in the list. -/
theorem Item.delivers (it : Item o d i b)
    (same : Alike d.window.data (stream o.segments) (8 * d.window.skipped) (8 * d.window.used)) :
    (ordinary o d i b.kind).bit = d.bit (i + 1) ∧
    (ordinary o d i b.kind).levels 0 = b.change ∧
    (ordinary o d i b.kind).levels = (d.read i b.trial.part).levels := by
  obtain ⟨_, _, _, atEnd, report⟩ := it.marks
  rcases report with ⟨complete, _, recorded⟩ | bad | past
  · have last := position atEnd recorded
    have inside : (d.read i b.trial.part).bit ≤ 8 * d.window.used := last ▸ it.inside
    have eq : ordinary o d i b.kind = (d.read i b.trial.part).shift (8 * d.window.skipped) := by
      unfold ordinary ListData.bit
      rw [← it.dc, ← it.ac]
      exact Places.behind _ _ same 0 _ 63 complete inside
    simp only [eq, Places.State.shift, ListData.bit, last, true_and, and_true, eq_self]
    · change (d.read i b.trial.part).levels 0 = b.change
      rw [ListData.first, it.result]
      split
      · rfl
      · exact (it.stored.lookup (by assumption)).symm
  · exact False.elim (it.valid bad)
  · omega

/-- A stop can be anywhere in the window. No hypothesis about the
    lane's decision or the next word of the list is required. -/
theorem Observation.inside_iff {stop : Nat} (given : Observation o d i b)
    (same : Alike d.window.data (stream o.segments) (8 * d.window.skipped) (8 * d.window.used))
    (ok : (ordinary o d i b.kind).status = .complete) (within : stop ≤ 8 * d.window.used) :
    ((d.read i b.trial.part).status ≠ .wrong ∧ bitOf d.wide (d.word (i + 1)) ≤ stop) ↔
      (ordinary o d i b.kind).bit ≤ stop + 8 * d.window.skipped := by
  constructor
  · rintro ⟨valid, small⟩
    have it : Item o d i b := ⟨given, valid, Nat.le_trans small within⟩
    rw [(it.delivers same).1, ListData.bit]
    exact Nat.add_le_add_right small _
  · intro short
    have enough : Enough o d i b.kind := .inr (by omega)
    have it := given.item same ok enough
    rw [(it.delivers same).1, ListData.bit] at short
    exact ⟨it.valid, Nat.le_of_add_le_add_right short⟩

/-- When the marker is already buffered it is the stop even if the
    window contains several later segments. Only an exhausted window
    can prevent a complete read at the correct position. -/
theorem Observation.beyond {stop : Nat} (given : Observation o d i b)
    (order : OrderedScan f first count seg o final) (numbers : Numbers o component)
    (scan : Scanned o f input buf (firstData f first count))
    (path : Path o component any f input buf (firstData f first count) j t w)
    (load : d.window.Loaded f input (firstData f first count))
    (fit : d.window.skipped + d.window.used < 2 ^ 31)
    (start : w.saidWalk.bit = d.bit i) (part : w.saidWalk.part = b.trial.part)
    (column : w.saidWalk.x < o.across) (row : w.saidWalk.y < o.down)
    (left : o.interval = 0 ∨ w.saidWalk.done < o.interval)
    (limit : stop + 8 * d.window.skipped = min (o.base (j + 1)) (8 * (d.window.skipped + d.window.used))) :
    ((d.read i b.trial.part).status = .wrong ∨ stop < bitOf d.wide (d.word (i + 1))) ↔
      8 * (d.window.skipped + d.window.used) < (ordinary o d i b.kind).bit := by
  have ok := given.ordinary_ok order numbers scan path start part column row left
  have cap := given.stops order numbers scan path fit start part column row left ok
  have within : stop ≤ 8 * d.window.used := by omega
  have fits := given.inside_iff (Window.alike scan load) ok within
  rw [limit, Nat.le_min, and_iff_right cap] at fits
  conv => rhs; rw [← Nat.not_le, ← fits]
  by_cases bad : (d.read i b.trial.part).status = .wrong <;> simp [bad, Nat.not_le]

/-- info: 'Kotsubu.Spec.Jpeg.WalkFollowed.Parallel.Listed.Item.delivers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Item.delivers
/-- info: 'Kotsubu.Spec.Jpeg.WalkFollowed.Parallel.Listed.Observation.inside_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Observation.inside_iff
/-- info: 'Kotsubu.Spec.Jpeg.WalkFollowed.Parallel.Listed.Observation.beyond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Observation.beyond

end Listed
end Kotsubu.Spec.Jpeg.WalkFollowed.Parallel
