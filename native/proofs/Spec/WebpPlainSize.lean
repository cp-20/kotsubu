import Spec.WebpSize
import Spec.WriterPlainWhole

/-! # Fitting a repeated frame or a VP8L payload into the animation

The frame header reserves exactly 24 bytes. The VP8L chunk header takes
eight more. The plan and the emitter see the same pixels and use the same
stride. The last, optional byte of the chunk is padding. -/

namespace Kotsubu.Spec.Webp.Written

open Kotsubu.Spec.Writer.Followed

variable {f : File} {width height n : Nat} {start : Nat → Nat} {frame : Nat → Frame}

/-- A copied payload is already in the output, even when the preceding
frame was itself a copy. A profile is inserted after the frames are written. -/
theorem Chained.saved (chain : Chained f width height n start frame) (first : start 0 = 44)
    {i k : Nat} (earlier : i < k) (written : k ≤ n) :
    0 < start i + 24 ∧ start i + 24 + (frame i).size ≤ start k ∧
      start k = 44 + space ((List.range k).map frame) := by
  have ordered : ∀ j ≤ n, ∀ l ≤ j, start l ≤ start j := by
    intro j
    induction j with
    | zero =>
      intro _ l le
      rw [show l = 0 by omega]
      exact Nat.le_refl _
    | succ j ih =>
      intro hj l le
      by_cases same : l = j + 1
      · rw [same]
        exact Nat.le_refl _
      have h := ih (by omega) l (by omega)
      rw [chain.follows j (by omega)]
      omega
  refine ⟨by omega, ?_, (chain.position k written).trans (by rw [first])⟩
  rw [← chain.follows i (by omega)]
  exact ordered k written (i + 1) earlier

/-- Reading the stored length once and writing one new header is the
whole cost of a repeat. -/
theorem Chained.repeat_size (chain : Chained f width height n start frame) (first : start 0 = 44)
    {i k : Nat} (earlier : i < k) (written : k ≤ n) (profile : Option File) (limit : Nat) :
    limit < start k + 24 + (start (i + 1) - (start i + 24)) + profileSpace profile ↔
      limit < 44 + profileSpace profile + space (((List.range k).map frame) ++ [frame i]) := by
  rw [chain.follows i (by omega), Nat.add_sub_cancel_left]
  exact chain.exceeds first k written (frame i) profile limit

/-- The arguments of vp8l_plan_plain and vp8l_write_plain in add_plain. -/
structure PlainPlan (s : Vp8lWritePlain.State) (q : Vp8lPlanPlain.State) (stride w h : Nat) : Prop where
  wide : s.w = w
  high : s.h = h
  far : s.stride = stride
  dims : 1 ≤ w ∧ w ≤ stride ∧ stride ≤ 8192 ∧ 1 ≤ h ∧ h ≤ 8192
  words : ∀ j, s.pixels j < 2 ^ 32
  same : q.w = s.w ∧ q.h = s.h ∧ q.stride = s.stride ∧ q.pixels = s.pixels
  plan : s.p = (Vp8lPlanPlain.run 10000 q).p

def plainLength (s : Vp8lWritePlain.State) := 8 + s.p.size + s.p.size % 2

def padded (others : Given) (s : Vp8lWritePlain.State) : OutputWriteGave :=
  let last := Vp8lWritePlain.run others 10000 s
  others.outputWrite last.calls last.memory last.out (fun _ => 0) (s.p.size % 2)

variable {others : Given} {bytes : Memory → Output → Nat → Nat} {fails : Prop}
    {s : Vp8lWritePlain.State} {q : Vp8lPlanPlain.State} {stride w h : Nat}

/-- When the output can grow, the actual payload has the planned size.
All its bytes are still there after writing the padding. -/
theorem PlainPlan.written (a : PlainPlan s q stride w h) (out : Delivers others bytes fails)
    (room : s.out.size < 2 ^ 32) (available : ¬fails) :
    let last := Vp8lWritePlain.run others 10000 s
    let done := padded others s
    last.result = 1 ∧ last.out.size = s.out.size + s.p.size ∧ done.result ≠ 0 ∧
      done.o.size = s.out.size + s.p.size + s.p.size % 2 ∧
      (∀ i < s.out.size, bytes done.memory done.o i = bytes s.memory s.out i) ∧
      (s.p.size % 2 = 1 → bytes done.memory done.o last.out.size = 0) ∧
      Holding (pictureOf s.pixels stride w h)
        (fileOf (fun i => bytes last.memory last.out (s.out.size + i)) s.p.size) ∧
      ∀ i < s.p.size, bytes done.memory done.o (s.out.size + i) = bytes last.memory last.out (s.out.size + i) := by
  intro last done
  rcases Vp8lWritePlain.lossless out a.wide a.high a.far a.dims a.words a.same a.plan room
      (Nat.le_refl 10000) (Nat.le_refl 10000) with ⟨_, no⟩ | ⟨ok, size, kept, holds⟩
  · exact False.elim (available no)
  change last.out.size = s.out.size + s.p.size at size
  rcases out.write last.calls last.memory last.out (fun _ => 0) (s.p.size % 2) with
    ⟨wrote, length, stays, byte⟩ | ⟨_, no⟩
  · refine ⟨ok, size, wrote, length.trans (by rw [size]), ?_, ?_, holds, ?_⟩
    · intro i hi
      exact (stays i (by omega)).trans (kept i hi)
    · intro odd
      have h0 := byte 0 (by omega)
      rw [Nat.add_zero] at h0
      exact h0
    · intro i hi
      exact stays _ (by omega)
  · exact False.elim (available no)

/-- Connect start_frame's test for this payload to the last output byte.
The starting output already contains the frame and chunk headers. -/
theorem Chained.plain (chain : Chained f width height n start frame) (first : start 0 = 44)
    (k : Nat) (written : k ≤ n) (profile : Option File) (a : PlainPlan s q stride w h)
    (out : Delivers others bytes fails) (available : ¬fails) (placed : s.out.size = start k + 24 + 8)
    (room : s.out.size < 2 ^ 32) (limit : Nat) :
    let last := Vp8lWritePlain.run others 10000 s
    let done := padded others s
    last.result = 1 ∧ done.result ≠ 0 ∧
      done.o.size = 44 + space ((List.range k).map frame) + 24 + plainLength s ∧
      (limit < start k + 24 + plainLength s + profileSpace profile ↔
        limit < done.o.size + profileSpace profile) := by
  intro last done
  obtain ⟨ok, _, wrote, size, _⟩ := a.written out room available
  change done.o.size = s.out.size + s.p.size + s.p.size % 2 at size
  have startAt := chain.position k written
  rw [first] at startAt
  refine ⟨ok, wrote, ?_, ?_⟩ <;> unfold plainLength <;> omega

end Kotsubu.Spec.Webp.Written
