import Spec.PngCalls

/-! # Lifetime and order of the rows in the ring

`expected` may give a different value to every row. A repeated row needs
equality of values. It still occupies a separate place in the output.
The two-row kernels take the row above before writing the second result.
The second store may reuse that place when there is nothing waiting.
Four rows at the same time count as two pairs, one after the other. -/

namespace Kotsubu.Spec.Png.Places

structure Ring (α : Type) where
  slot : Nat → α
  newest : Nat
  waiting : Nat
  again : Nat
  y : Nat
  sent : Nat

namespace Ring

variable {α : Type} {expected : Nat → α}

def start (storage : Nat → α) (last : Nat := 7) : Ring α := ⟨storage, last, 0, 0, 0, 0⟩

def first (r : Ring α) := r.newest + 1 - r.waiting

/-- A slot that still has a customer cannot be used by another row. -/
structure Holds (expected : Nat → α) (r : Ring α) : Prop where
  bound : r.newest < 8
  room : r.waiting ≤ r.newest + 1
  count : r.y = r.sent + r.waiting + r.again
  live : ∀ i, i < r.waiting → r.slot (r.first + i) = expected (r.sent + i)
  copies : ∀ i, i < r.again → r.slot r.newest = expected (r.sent + r.waiting + i)
  above : 0 < r.y → r.slot r.newest = expected (r.y - 1)

theorem initial (storage : Nat → α) {last : Nat} (inside : last < 8) :
    Holds expected (start storage last) := by
  constructor <;> simp [start, inside]

def next (r : Ring α) (direct : Bool) : Nat :=
  if r.waiting ≠ 0 then r.newest + 1
  else if direct then if r.newest = 0 then 1 else 0
  else 1 - r.newest % 2

def roomFor (r : Ring α) (direct : Bool) (n : Nat) : Prop :=
  r.again = 0 ∧ (n = 1 ∨ n = 2 ∧ direct) ∧ (r.waiting ≠ 0 → r.newest + n < 8)

/-- The first destination is separate from the row above. With sample
    storage, the alternating sample lines also change sides. -/
theorem apart {r : Ring α} {direct : Bool} {n : Nat} (fits : r.roomFor direct n) :
    r.next direct + n ≤ 8 ∧ r.next direct ≠ r.newest ∧
      (direct = false → r.next direct % 2 ≠ r.newest % 2) := by
  unfold roomFor at fits
  unfold next
  split
  · omega
  split
  · split <;> simp_all <;> omega
  · omega

/-- Reuse of the row above is confined to the second output of a direct
    pair. undo_two_rows loads the next pixel above before each store. -/
theorem overlap {r : Ring α} {direct : Bool} {n i : Nat} (fits : r.roomFor direct n)
    (inside : i < n) (over : r.next direct + i = r.newest) :
    direct ∧ n = 2 ∧ i = 1 ∧ r.waiting = 0 ∧ r.newest = 1 := by
  have := (apart fits).2.1
  have pair := fits.2.1
  have one : i = 1 := by omega
  obtain ⟨two, d⟩ := pair.resolve_left (by omega)
  refine ⟨d, two, one, ?_⟩
  unfold next at over
  rw [ite_eq_left d] at over
  split at over
  · omega
  split at over <;> omega

def push (r : Ring α) (direct : Bool) (n : Nat) (expected : Nat → α) : Ring α :=
  let p := r.next direct
  { r with
    newest := p + n - 1
    waiting := r.waiting + n
    y := r.y + n
    slot := fun k => if p ≤ k ∧ k < p + n then expected (r.y + (k - p)) else r.slot k }

theorem pushed {r : Ring α} (holds : Holds expected r) {direct : Bool} {n : Nat}
    (fits : r.roomFor direct n) : Holds expected (r.push direct n expected) := by
  have bound := (apart fits).1
  have no := fits.1
  have len := fits.2.1
  have count := holds.count
  have room := holds.room
  have adj : r.waiting ≠ 0 → r.next direct = r.newest + 1 := by
    intro h; simp [next, h]
  have enough : r.waiting ≤ r.next direct := by
    by_cases h : r.waiting = 0
    · omega
    · rw [adj h]; exact room
  constructor <;> simp only [push, first]
  · omega
  · omega
  · omega
  · intro i hi
    by_cases pending : i < r.waiting
    · rw [adj (by omega), ite_eq_right (by omega)]
      rw [← holds.live i pending]
      congr 1
      unfold first; omega
    · rw [ite_eq_left (by omega)]
      congr 1; omega
  · intro i hi; omega
  · intro _
    rw [ite_eq_left (by omega)]
    congr 1; omega

def copy (r : Ring α) : Ring α := { r with again := r.again + 1, y := r.y + 1 }

theorem copied {r : Ring α} (holds : Holds expected r) (after : 0 < r.y)
    (same : expected r.y = expected (r.y - 1)) : Holds expected r.copy := by
  have last := (holds.above after).trans same.symm
  have count := holds.count
  refine ⟨holds.bound, holds.room, ?_, holds.live, ?_, ?_⟩
  · simp only [copy]; omega
  · simp only [copy]
    intro i hi
    by_cases old : i < r.again
    · exact holds.copies i old
    · rw [show r.sent + r.waiting + i = r.y by omega]; exact last
  · simpa [copy] using last

/-- The two batches in take_rows: first consecutive slots and then
    copies of the newest. `sent` is the index of the first such row. -/
def supply (r : Ring α) (i : Nat) : α :=
  if i < r.waiting then r.slot (r.first + i) else r.slot r.newest

theorem supplied {r : Ring α} (holds : Holds expected r) (i : Nat) (inside : i < r.waiting + r.again) :
    r.supply i = expected (r.sent + i) := by
  unfold supply
  split
  · exact holds.live i ‹_›
  · have h := holds.copies (i - r.waiting) (by omega)
    rwa [show r.sent + r.waiting + (i - r.waiting) = r.sent + i by omega] at h

def drain (r : Ring α) : Ring α := { r with waiting := 0, again := 0, sent := r.y }

theorem drained {r : Ring α} (holds : Holds expected r) :
    Holds expected r.drain ∧ r.drain.sent = r.sent + r.waiting + r.again := by
  exact ⟨⟨holds.bound, Nat.zero_le _, rfl, by simp [drain], by simp [drain], holds.above⟩, holds.count⟩

/-- Append exactly the rows not sent yet. This includes a batch of copies
    with no new slots, when a stream resumed after a drain. -/
theorem in_order {r : Ring α} (holds : Holds expected r) :
    (List.range r.sent).map expected ++ (List.range (r.waiting + r.again)).map r.supply =
      (List.range r.y).map expected := by
  rw [holds.count, Nat.add_assoc, List.range_add (n := r.sent), List.map_append, List.map_map]
  apply congrArg ((List.range r.sent).map expected ++ ·)
  exact List.map_congr_left (fun i hi => supplied holds i (List.mem_range.mp hi))

/-- The list on the right records what actually left the ring at each
    drain. Its elements can be samples, colors, or entire rows. There
    is no restriction on where the reader pauses between batches. -/
inductive Run (expected : Nat → α) (direct : Bool) : Ring α → List α → Prop where
  | begin (storage : Nat → α) {last : Nat} (inside : last < 8) :
    Run expected direct (start storage last) []
  | decode {r sent n} (run : Run expected direct r sent) (fits : r.roomFor direct n) :
    Run expected direct (r.push direct n expected) sent
  | repeatRow {r sent} (run : Run expected direct r sent) (after : 0 < r.y)
      (same : expected r.y = expected (r.y - 1)) :
    Run expected direct r.copy sent
  | take {r sent} (run : Run expected direct r sent) :
    Run expected direct r.drain (sent ++ (List.range (r.waiting + r.again)).map r.supply)

theorem ordered {r : Ring α} {sent : List α} {direct : Bool} (run : Run expected direct r sent) :
    Holds expected r ∧ sent = (List.range r.sent).map expected := by
  induction run with
  | begin storage inside => exact ⟨initial storage inside, rfl⟩
  | decode _ fits ih => exact ⟨pushed ih.1 fits, ih.2⟩
  | repeatRow _ after same ih => exact ⟨copied ih.1 after same, ih.2⟩
  | take _ ih => exact ⟨(drained ih.1).1, by rw [ih.2]; exact in_order ih.1⟩

/-- The final drain of a pass supplies the complete list, in order and
    without duplicates, however the calls and their batches were split. -/
theorem finished {r : Ring α} {sent rows : List α} {direct : Bool}
    (run : Run expected direct r sent)
    (right : ∀ (i : Nat) (hi : i < rows.length), expected i = rows[i])
    (endRow : r.y = rows.length) (slots : r.waiting = 0) (copies : r.again = 0) :
    sent = rows := by
  obtain ⟨holds, eq⟩ := ordered run
  have n : r.sent = rows.length := by have := holds.count; omega
  rw [eq, n]
  apply List.ext_getElem
  · simp
  · intro i _ hi
    simp [right i hi]

/-- A plain canvas uses the same indexing as the ring but never drains
    and never reuses a row. Its next slot is always the row number. -/
def onCanvas (r : Ring α) :=
  r.waiting = r.y ∧ r.again = 0 ∧ r.newest = (if r.y = 0 then 7 else r.y - 1)

theorem canvas_start (storage : Nat → α) : (start storage).onCanvas := by
  simp [onCanvas, start]

theorem canvas_step {r : Ring α} (holds : r.onCanvas) (direct : Bool) {n : Nat}
    (someRows : 0 < n) (rows : Nat → α) :
    r.next direct = r.y ∧ (r.push direct n rows).onCanvas := by
  have place : r.next direct = r.y := by
    by_cases zero : r.y = 0
    · simp [next, holds.1, holds.2.2, zero]
    · simp [next, holds.1, holds.2.2, zero]; omega
  simp [place, onCanvas, push, holds.1, holds.2.1, Nat.ne_of_gt someRows]

/-- info: 'Kotsubu.Spec.Png.Places.Ring.pushed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pushed
/-- info: 'Kotsubu.Spec.Png.Places.Ring.in_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms in_order
/-- info: 'Kotsubu.Spec.Png.Places.Ring.finished' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms finished

end Ring
end Kotsubu.Spec.Png.Places
