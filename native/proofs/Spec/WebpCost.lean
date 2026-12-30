import Spec.WebpCostFollowed
import Spec.WebpReuse

/-! # Which WebP payload is charged

code_exact can append an alternative chunk for one picture while others
are still waiting. A failed attempt takes up no space. The entry of an
earlier picture still names its own bytes even after the buffer grows.
The C expressions for chunk_of and the size test use unsigned 64-bit
addition on arguments which each fit in 32 bits. -/

namespace Kotsubu.Spec.Webp.Written.Cost

open Kotsubu.Spec.Webp.CostFollowed
open Kotsubu.Spec.Webp.Written.Reuse

/-- Between calls to clear_queue, most recent chunk first. The position
of each successful attempt is the old end of the scratch buffer. -/
inductive Buffer : Nat → List Payload → Prop
  | empty : Buffer 0 []
  | stopped {n next cs} (old : Buffer n cs) (kept : next = n) : Buffer next cs
  | appended {n next cs} {c : Payload} (old : Buffer n cs)
      (beginAt : c.pos = n) (bytes : 8 ≤ c.size) (endAt : next = c.pos + c.size) :
      Buffer next (c :: cs)

variable {n : Nat} {cs : List Payload} {c : Payload}

theorem Buffer.total (b : Buffer n cs) : n = (cs.map Payload.size).sum := by
  induction b with
  | empty => rfl
  | stopped _ kept ih => exact kept.trans ih
  | appended _ beginAt _ endAt ih =>
    simp only [List.map_cons, List.sum_cons]
    omega

theorem Buffer.inside (b : Buffer n cs) (mem : c ∈ cs) : 8 ≤ c.size ∧ c.pos + c.size ≤ n := by
  induction b with
  | empty => simp at mem
  | stopped _ kept ih => rw [kept]; exact ih mem
  | appended _ beginAt bytes endAt ih =>
    rcases List.mem_cons.mp mem with eq | rest
    · rw [eq]
      omega
    · have := ih rest
      omega

theorem Buffer.offered (b : Buffer n cs) (mem : c ∈ cs) (fits : n < 2 ^ 32)
    (any : Any) (s : State) :
    webpCostExact any s c.pos c.size n = c.size ∧ 0 < c.size := by
  obtain ⟨head, room⟩ := b.inside mem
  simp [webpCostExact, Nat.mod_eq_of_lt (show c.pos + c.size < 2 ^ 64 by omega), room]
  omega

/-- An out-of-range pair cannot be made to fit by wrapping the end at
four gigabytes. The writer does not select it as the exact alternative. -/
theorem stale (pos size n : Nat) (p : pos < 2 ^ 32) (w : size < 2 ^ 32)
    (past : n < pos + size) (any : Any) (s : State) :
    webpCostExact any s pos size n = 0 := by
  simp [webpCostExact, Nat.mod_eq_of_lt (show pos + size < 2 ^ 64 by omega), Nat.not_le.mpr past]

theorem cost (pos size profile : Nat) (p : pos < 2 ^ 32) (w : size < 2 ^ 32) (a : profile < 2 ^ 32)
    (any : Any) (s : State) :
    webpCostFrame any s pos size profile = pos + 24 + size + profile := by
  unfold webpCostFrame
  rw [Nat.mod_eq_of_lt (show pos + 24 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show pos + 24 + size < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show pos + 24 + size + profile < 2 ^ 64 by omega)]

variable {f : File} {width height : Nat} {start : Nat → Nat} {frame : Nat → Frame}
    {profile : Option File} {k : Nat}

/-- The mandatory exact choice charges the one selected chunk even if
there are more chunks in the scratch buffer. No future frame is needed. -/
theorem Buffer.charge (b : Buffer n cs) (mem : c ∈ cs) (fits : n < 2 ^ 32)
    (chain : Chained f width height k start frame) (front : start 0 = 44)
    (p : start k < 2 ^ 32) (a : profileSpace profile < 2 ^ 32)
    (any : Any) (s : State) (limit : Nat) :
    limit < webpCostFrame any s (start k) (webpCostExact any s c.pos c.size n) (profileSpace profile) ↔
    limit < 44 + profileSpace profile +
      space (((List.range k).map frame) ++ [{ frame k with size := c.size }]) := by
  have := b.inside mem
  rw [(b.offered mem fits any s).1, cost _ _ _ p (by omega) a]
  exact chain.exceeds front _ (Nat.le_refl _) { frame k with size := c.size } profile limit

/-- A repeat instead uses the separate table of earlier file payloads.
The source can be another entry of this same batch. -/
theorem repeat_charge {first count i j : Nat} {queue : Nat → Option Nat}
    (q : Pending frame first count queue) (inside : i < count) (hit : queue i = some j)
    (chain : Chained f width height (first + i) start frame) (front : start 0 = 44)
    (record : Recorded start j c) (p : start (first + i) < 2 ^ 32) (a : profileSpace profile < 2 ^ 32)
    (any : Any) (s : State) (limit : Nat) :
    limit < webpCostFrame any s (start (first + i)) c.size (profileSpace profile) ↔
    limit < 44 + profileSpace profile +
      space (((List.range (first + i)).map frame) ++ [{ frame (first + i) with size := (frame j).size }]) := by
  obtain ⟨_, prior, _, charge⟩ := q.charge inside hit chain front record profile limit
  rw [cost _ _ _ p (by omega) a]
  exact charge

end Kotsubu.Spec.Webp.Written.Cost
