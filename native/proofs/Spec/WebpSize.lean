import Spec.WebpChained
import Spec.GifPlacesProof

/-! # Space and time in an animated WebP

The file first reserves 44 bytes. The color profile, if there is one, is
inserted later. Each frame occupies 24 bytes plus its payload. These are the
three quantities in start_frame(), including when a batch is flushed.
The payload includes padding and may be a copy of an earlier one. -/

namespace Kotsubu.Spec.Webp.Written

def profileSpace : Option File → Nat
  | none => 0
  | some g => 8 + g.size + g.size % 2

def space (ws : List Frame) : Nat :=
  24 * ws.length + (ws.map Frame.size).sum

theorem space_append (left right : List Frame) : space (left ++ right) = space left + space right := by
  simp only [space, List.length_append, List.map_append, List.sum_append]
  omega

theorem space_one (w : Frame) : space [w] = 24 + w.size := by
  simp [space]

/-- No gap before the last byte, including for an empty suffix. -/
theorem Frames.space_eq {f : File} {width height : Nat} : ∀ {ws : List Frame} {p : Nat},
    Frames f width height p ws → f.size = p + space ws
  | [], p, all => by
    have : p = f.size := all
    simp [space, this]
  | w :: more, p, all => by
    have := Frames.space_eq all.2
    have part : space (w :: more) = space [w] + space more := space_append [w] more
    rw [part, space_one]
    omega

theorem Holds.space_eq {f : File} {width height flags background loops q : Nat} {profile : Option File} {ws : List Frame}
    (ok : Holds f width height flags background loops profile q ws) :
    f.size = 44 + profileSpace profile + space ws := by
  have h := ok.profile
  rw [ok.frames.space_eq]
  cases profile with
  | none => have : q = 30 := h; simp [profileSpace, this]
  | some g => have := h.2.2.2; simp only [profileSpace]; omega

/-- The file position at the next call, even partway through a queue. -/
theorem Chained.position {f : File} {width height n : Nat} {start : Nat → Nat} {w : Nat → Frame}
    (ok : Chained f width height n start w) :
    ∀ k ≤ n, start k = start 0 + space ((List.range k).map w)
  | 0, _ => by simp [space]
  | k + 1, hk => by
    rw [ok.follows k (by omega), Chained.position ok k (by omega), List.range_succ, List.map_append,
      List.map_singleton, space_append, space_one]
    omega

/-- At any attempted frame the size test charges exactly the preceding
frames, one more header and payload, and the space set aside for the profile. -/
theorem Chained.exceeds {f : File} {width height n : Nat} {start : Nat → Nat} {w : Nat → Frame}
    (ok : Chained f width height n start w) (first : start 0 = 44) (k : Nat) (hk : k ≤ n)
    (next : Frame) (profile : Option File) (limit : Nat) :
    limit < start k + 24 + next.size + profileSpace profile ↔
      limit < 44 + profileSpace profile + space (((List.range k).map w) ++ [next]) := by
  rw [ok.position k hk, first, space_append, space_one]
  omega

/-- Starting from the call times, reading the written file recovers each
time in order. No call is silently combined with an identical picture. -/
theorem Finished.time_at {f : File} {width height loops n : Nat} {start : Nat → Nat} {w : Nat → Frame}
    (ok : Finished f width height loops n start w) {result : Movie} (read : readWebp f = .ok result)
    (k : Nat) (hk : k < n) :
    result.steps.length = n ∧ (result.steps[k]?).map Step.time = Option.some ((w k).time : Rat) ∧
    f.size = 44 + space ((List.range n).map w) := by
  have equal := ok.reads
  rw [read] at equal
  cases equal
  refine ⟨by simp [movieOf], ?_, ok.holds.space_eq⟩
  simp [movieOf, hk, Frame.step]

/-- One visit of the GIF block walk. The time asked for at the writer is
the delay of this image in milliseconds. -/
theorem Finished.gif_time {f g : File} {width height loops n : Nat} {start : Nat → Nat} {w : Nat → Frame}
    (ok : Finished f width height loops n start w) {result original : Movie} (read : readWebp f = .ok result)
    (gif : readGif g = .ok original) (count : n = original.steps.length)
    (turn : Nat) (image : (GifPlaces.walk g turn).status = .image) {data : File}
    (joined : GifPlaces.Joined g (GifPlaces.walk g turn).image.data data)
    (asked : (w (GifPlaces.walk g turn).images).time = 10 * (GifPlaces.walk g turn).image.control.delay) :
    result.steps.length = original.steps.length ∧
      (result.steps[(GifPlaces.walk g turn).images]?).map Step.time =
        (original.steps[(GifPlaces.walk g turn).images]?).map Step.time := by
  obtain ⟨step, found, _, time⟩ :=
    (((GifPlaces.fromFile g original gif).2.2.2 turn).2.2.2 image).2 data joined |>.2.2.2.2
  obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp found
  obtain ⟨length, atK, _⟩ := ok.time_at read (GifPlaces.walk g turn).images (by omega)
  refine ⟨length.trans count, ?_⟩
  simp only [atK, found, Option.map_some, asked, time, Rat.natCast_mul, Rat.natCast_ofNat]

end Kotsubu.Spec.Webp.Written
