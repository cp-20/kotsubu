import Spec.WebpPlainSize

/-! # A repeat can precede the first flush of its source

The recent slots in webp.c are filled when frames are picked. The table
of byte ranges is filled later, by end_frame. Only the frame number and
dimensions must survive from the first table to the second. Different
offsets and durations do not prevent reuse.

Recent records the alternatives for each slot in movie_new, save_recent
and forget_recent. Pending uses just the repeat index kept by finish_frame
and read by flush. An absent index covers both a new picture and a hold.
The choice of image after a pixel comparison is outside this size proof. -/

namespace Kotsubu.Spec.Webp.Written.Reuse

structure Slot where
  w : Nat
  h : Nat
  index : Nat

def saved (f : Frame) (k : Nat) : Slot := ⟨f.place.w, f.place.h, k⟩

/-- Each request has a frame number. A request which does not save
anything can leave the whole table unchanged. A discarded entry can
retain any index, since invalidation only clears its width. -/
inductive Recent (frame : Nat → Frame) : Nat → (Nat → Slot) → Prop
  | new {table : Nat → Slot} (clear : ∀ a, (table a).w = 0) : Recent frame 0 table
  | next {k} {table after : Nat → Slot} (old : Recent frame k table)
      (step : ∀ a, (after a).w = 0 ∨ after a = table a ∨ after a = saved (frame k) k) :
      Recent frame (k + 1) after

variable {frame : Nat → Frame} {table : Nat → Slot} {k j : Nat}

theorem Recent.live (past : Recent frame k table) (a : Nat) (live : 0 < (table a).w) :
    (table a).index < k ∧ table a = saved (frame (table a).index) (table a).index := by
  induction past with
  | new clear => have := clear a; omega
  | @next k table after old step ih =>
    rcases step a with empty | same | fresh
    · omega
    · rw [same] at live ⊢
      exact ⟨Nat.lt_trans (ih live).1 (Nat.lt_succ_self _), (ih live).2⟩
    · rw [fresh]
      exact ⟨Nat.lt_succ_self _, rfl⟩

/-- The positive width is part of PART_OF. The slot may have been
inserted since the last flush. -/
def Hit (frame : Nat → Frame) (k j : Nat) : Prop :=
  0 < (frame k).place.w ∧ ∃ table, Recent frame k table ∧ ∃ a, table a = saved (frame k) j

def Earlier (frame : Nat → Frame) (k j : Nat) : Prop :=
  j < k ∧ (frame j).place.w = (frame k).place.w ∧ (frame j).place.h = (frame k).place.h

theorem Hit.earlier (found : Hit frame k j) : Earlier frame k j := by
  obtain ⟨wide, table, past, a, matchAt⟩ := found
  have live := past.live a (by rw [matchAt]; exact wide)
  rw [matchAt] at live
  have eq : saved (frame k) j = saved (frame j) j := live.2
  exact ⟨live.1, congrArg Slot.w eq.symm, congrArg Slot.h eq.symm⟩

/-- The C queue can have more entries than the VP8 encoder. In
particular, a repeat consumes a queue entry but no VP8 picture. -/
inductive Pending (frame : Nat → Frame) (first : Nat) : Nat → (Nat → Option Nat) → Prop
  | new {queue : Nat → Option Nat} : Pending frame first 0 queue
  | push {n} {queue after : Nat → Option Nat} (old : Pending frame first n queue)
      (kept : ∀ i < n, after i = queue i)
      (added : ∀ j, after n = some j → Hit frame (first + n) j) :
      Pending frame first (n + 1) after

variable {first n i : Nat} {queue : Nat → Option Nat}

theorem Pending.earlier (q : Pending frame first n queue) (inside : i < n) (hit : queue i = some j) :
    Earlier frame (first + i) j := by
  induction q with
  | new => omega
  | @push n queue after old kept added ih =>
    by_cases last : i = n
    · subst i
      exact (added j hit).earlier
    · rw [kept i (by omega)] at hit
      exact ih (by omega) hit

/-- FRAME_SAVED for the selected frame, at the time it is copied. -/
structure Payload where
  pos : Nat
  size : Nat

def Recorded (start : Nat → Nat) (j : Nat) (p : Payload) : Prop :=
  p.pos = start j + 24 ∧ p.size = start (j + 1) - (start j + 24)

/-- Reference the old payload but retain the new request's frame
header. The length test includes the space reserved for the profile.
Only the prefix before the attempted write has to exist. -/
theorem Pending.charge (q : Pending frame first n queue) (inside : i < n) (hit : queue i = some j)
    {f : File} {width height : Nat} {start : Nat → Nat}
    (chain : Chained f width height (first + i) start frame) (front : start 0 = 44)
    {p : Payload} (record : Recorded start j p) (profile : Option File) (limit : Nat) :
    Earlier frame (first + i) j ∧ p.pos + p.size ≤ start (first + i) ∧ p.size = (frame j).size ∧
      (limit < start (first + i) + 24 + p.size + profileSpace profile ↔
        limit < 44 + profileSpace profile +
          space (((List.range (first + i)).map frame) ++ [{ frame (first + i) with size := (frame j).size }])) := by
  have picked := q.earlier inside hit
  have prior := (chain.saved front picked.1 (Nat.le_refl _)).2.1
  have length : p.size = (frame j).size := by
    rw [record.2, chain.follows j picked.1, Nat.add_sub_cancel_left]
  refine ⟨picked, by rw [record.1, length]; exact prior, length, ?_⟩
  rw [length]
  exact chain.exceeds front _ (Nat.le_refl _) { frame (first + i) with size := (frame j).size } profile limit

end Kotsubu.Spec.Webp.Written.Reuse
