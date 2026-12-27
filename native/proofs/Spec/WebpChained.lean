import Spec.WebpWritten
import Spec.WebpWrittenFollowed

/-! # From one frame of a file to all of them

The proofs of native/webp.c follow one frame of a file, freely chosen, and one byte, also freely chosen. So they say for
each frame where it begins and which bytes its header has, that the first one follows the head of the file, each other
one the end of the one before, and that nothing is behind the last one: `Chained`. `chained` makes the list of all
frames from that, as `written` needs it. The frames are the ones of the calls, in their order. -/

namespace Kotsubu.Spec.Webp.Written

open Places (at0)
open WrittenFollowed (webpWritesFrame)

/-- Bytes that are known one by one -/
theorem Has.of {f : File} : ∀ {l : List Nat} {p : Nat}, p + l.length ≤ f.size → (∀ k (less : k < l.length), at0 f (p + k) = l[k]) → Has f p l
  | [], _, inside, _ => by simpa [Has] using inside
  | b :: more, p, inside, same => by
    simp only [List.length_cons] at inside
    refine ⟨by omega, same 0 (by simp), Has.of (by omega) fun k less => ?_⟩
    have := same (k + 1) (by simpa using less)
    rw [show p + 1 + k = p + (k + 1) by omega, this]
    rfl

/-- The bytes that the C code promises are those that the definition reads. -/
theorem frame_byte {w : Frame} {width height : Nat} (good : w.Good width height) (wide : width ≤ 2 ^ 24) (high : height ≤ 2 ^ 24) {over : Nat}
    (front : w.front = (over != 0)) (any : WrittenFollowed.Any) (s : WrittenFollowed.State) (i : Nat) (less : i < w.head.length) :
    webpWritesFrame any s i w.place.x w.place.y w.place.w w.place.h w.time over w.size = w.head[i] := by
  obtain ⟨_, ⟨someW, someH⟩, ⟨insideX, insideY⟩, short, small, _⟩ := good
  have all : i < 24 := by simpa [Frame.head, low_length] using less
  have mask (n : Nat) : n &&& 255 = n % 256 := Nat.and_two_pow_sub_one_eq_mod n 8
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
      i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [webpWritesFrame, Frame.head, low, mask, Nat.shiftRight_eq_div_pow, front] <;> (try (cases over <;> simp)) <;> (try omega)

/-- What the proofs of the C code say about any frame k of n: it begins at start k. -/
structure Chained (f : File) (width height : Nat) (n : Nat) (start : Nat → Nat) (w : Nat → Frame) : Prop where
  good : ∀ k < n, (w k).Good width height
  /-- The one behind it begins where it ends, and the file ends behind the last one. -/
  follows : ∀ k < n, start (k + 1) = start k + 24 + (w k).size
  last : start n = f.size
  head : ∀ k < n, ∀ i < 24, ∃ any s over, (w k).front = (over != 0) ∧
    at0 f (start k + i) = webpWritesFrame any s i (w k).place.x (w k).place.y (w k).place.w (w k).place.h (w k).time over (w k).size
  payload : ∀ k < n, Shows (f.extract (start k + 24) (start k + 24 + (w k).size)) (w k).place.w (w k).place.h (w k).image

theorem Chained.within {f : File} {width height n : Nat} {start : Nat → Nat} {w : Nat → Frame} (all : Chained f width height n start w) :
    ∀ m k, k + m = n → start k + 24 * m ≤ f.size
  | 0, k, eq => by have := all.last; simp only [Nat.add_zero] at eq; subst eq; omega
  | m + 1, k, eq => by
    have := Chained.within all m (k + 1) (by omega)
    have := all.follows k (by omega)
    omega

theorem Chained.behind {f : File} {width height n : Nat} {start : Nat → Nat} {w : Nat → Frame} (all : Chained f width height n start w)
    (wide : width ≤ 2 ^ 24) (high : height ≤ 2 ^ 24) : ∀ m k, k + m = n → Frames f width height (start k) ((List.range' k m).map w)
  | 0, k, eq => by have := all.last; simp only [Nat.add_zero] at eq; subst eq; simpa [Frames] using this
  | m + 1, k, eq => by
    have less : k < n := by omega
    have next := Chained.behind all wide high m (k + 1) (by omega)
    have room := Chained.within all m (k + 1) (by omega)
    have follows := all.follows k less
    have good := all.good k less
    have long : (w k).head.length = 24 := by simp [Frame.head, low_length]
    rw [List.range'_succ, List.map_cons]
    refine ⟨⟨good, Has.of (by omega) fun i inside => ?_, by omega, all.payload k less⟩, by rw [← follows]; exact next⟩
    obtain ⟨any, s, over, front, byte⟩ := all.head k less i (by omega)
    rw [byte, frame_byte good wide high front]

/-- All frames of the file are those of the n calls, in this order, from the place of the first one on. -/
theorem chained {f : File} {width height n : Nat} {start : Nat → Nat} {w : Nat → Frame} (all : Chained f width height n start w)
    (wide : width ≤ 2 ^ 24) (high : height ≤ 2 ^ 24) : Frames f width height (start 0) ((List.range n).map w) := by
  rw [List.range_eq_range']
  exact all.behind wide high n 0 (by omega)

/- ---- The whole file ---- -/

open WrittenFollowed (webpWritesCanvas webpWritesPlays)

/-- What finish_webp() promises about a file without a color profile: its first 44 bytes, and the frames behind them. The byte with the
flags has its own promise, because the one for alpha depends on the frames. -/
structure Finished (f : File) (width height loops n : Nat) (start : Nat → Nat) (w : Nat → Frame) : Prop where
  sides : 1 ≤ width ∧ 1 ≤ height ∧ width ≤ 2 ^ 24 ∧ height ≤ 2 ^ 24 ∧ width * height < 2 ^ 32
  size : f.size < 2 ^ 31
  often : loops < 2 ^ 16
  canvas : ∀ i < 30, i ≠ 20 → ∃ any s, at0 f i = webpWritesCanvas any s i f.size 0 width height
  flags : at0 f 20 = 2 ∨ at0 f 20 = 18
  plays : ∀ i < 14, ∃ any s, at0 f (30 + i) = webpWritesPlays any s i 0 loops
  first : start 0 = 44
  some : 0 < n
  frames : Chained f width height n start w

theorem mask (n : Nat) : n &&& 255 = n % 256 := Nat.and_two_pow_sub_one_eq_mod n 8

/-- The first 12 bytes, from what is known about each of them -/
theorem riff_from {f : File} {width height : Nat} (canvas : ∀ i < 30, i ≠ 20 → ∃ any s, at0 f i = webpWritesCanvas any s i f.size 0 width height)
    (room : 30 ≤ f.size) (small : f.size < 2 ^ 31) : Has f 0 (riffHead f.size) := by
  refine Has.of (by simp [riffHead, low_length]; omega) fun k less => ?_
  have less' : k < 12 := by simpa [riffHead, low_length] using less
  obtain ⟨any, s, byte⟩ := canvas k (by omega) (by omega)
  rw [Nat.zero_add, byte]
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [webpWritesCanvas, riffHead, low, mask, Nat.shiftRight_eq_div_pow] <;> (try omega)

/-- The chunk with the size of the canvas and the flags -/
theorem canvas_from {f : File} {width height : Nat} (canvas : ∀ i < 30, i ≠ 20 → ∃ any s, at0 f i = webpWritesCanvas any s i f.size 0 width height)
    (sides : 1 ≤ width ∧ 1 ≤ height ∧ width ≤ 2 ^ 24 ∧ height ≤ 2 ^ 24) (room : 30 ≤ f.size) (flags : at0 f 20 < 256) :
    Has f 12 (canvasHead (at0 f 20) width height) := by
  obtain ⟨someW, someH, wide, high⟩ := sides
  refine Has.of (by simp [canvasHead, low_length]; omega) fun k less => ?_
  have less' : k < 18 := by simpa [canvasHead, low_length] using less
  by_cases flag : k = 8
  · subst flag
    simp [canvasHead, low]
    omega
  obtain ⟨any, s, byte⟩ := canvas (12 + k) (by omega) (by omega)
  rw [byte]
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨
      k = 16 ∨ k = 17 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [webpWritesCanvas, canvasHead, low, mask, Nat.shiftRight_eq_div_pow] <;> (try omega)

/-- The chunk that says how often it plays -/
theorem plays_from {f : File} {loops q : Nat} (plays : ∀ i < 14, ∃ any s, at0 f (q + i) = webpWritesPlays any s i 0 loops) (room : q + 14 ≤ f.size) :
    Has f q (playsHead 0 loops) := by
  refine Has.of (by simp [playsHead, low_length]; omega) fun k less => ?_
  have less' : k < 14 := by simpa [playsHead, low_length] using less
  obtain ⟨any, s, byte⟩ := plays k less'
  rw [byte]
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [webpWritesPlays, playsHead, low, mask, Nat.shiftRight_eq_div_pow] <;> (try omega)

theorem some_frame {n : Nat} (some : 0 < n) (w : Nat → Frame) : (List.range n).map w ≠ [] := by
  intro none
  have := congrArg List.length none
  simp only [List.length_map, List.length_range, List.length_nil] at this
  omega

theorem Finished.holds {f : File} {width height loops n : Nat} {start : Nat → Nat} {w : Nat → Frame} (all : Finished f width height loops n start w) :
    Holds f width height (at0 f 20) 0 loops none 30 ((List.range n).map w) := by
  have room := all.frames.within n 0 (by omega)
  have first := all.first
  have some := all.some
  obtain ⟨someW, someH, wide, high, area⟩ := all.sides
  have size := all.size
  have flags : at0 f 20 < 256 := by rcases all.flags with h | h <;> omega
  refine ⟨all.sides, by omega, ⟨flags, by rcases all.flags with h | h <;> rw [h] <;> decide, by decide, all.often⟩, riff_from all.canvas (by omega) size,
    canvas_from all.canvas ⟨someW, someH, wide, high⟩ (by omega) flags, rfl, plays_from all.plays (by omega), some_frame some w, ?_⟩
  have := chained all.frames wide high
  rwa [first] at this

/-- So the definition reads such a file as the frames of the n calls, in their order. -/
theorem Finished.reads {f : File} {width height loops n : Nat} {start : Nat → Nat} {w : Nat → Frame} (all : Finished f width height loops n start w) :
    readWebp f = .ok (movieOf width height loops none ((List.range n).map w)) := written all.holds

/-- What else is promised about each frame: its payload keeps the rules of its own format, and the flag for alpha is there if it has
transparent pixels, or if it is the first one and smaller than the canvas. -/
structure Tidy (f : File) (width height n : Nat) (start : Nat → Nat) (w : Nat → Frame) : Prop where
  payload : ∀ k < n, Strictly (f.extract (start k + 24) (start k + 24 + (w k).size)) (w k).place.w (w k).place.h
  alpha : ∀ k < n, (w k).transparent = true → at0 f 20 = 18
  covers : (w 0).place.w < width ∨ (w 0).place.h < height → at0 f 20 = 18

theorem payloads {f : File} {width height n : Nat} {start : Nat → Nat} {w : Nat → Frame} (all : Chained f width height n start w)
    (tidy : Tidy f width height n start w) : ∀ m k, k + m = n → Payloads f (start k) ((List.range' k m).map w)
  | 0, _, _ => by simp [Payloads]
  | m + 1, k, eq => by
    have less : k < n := by omega
    have next := payloads all tidy m (k + 1) (by omega)
    rw [List.range'_succ, List.map_cons]
    exact ⟨tidy.payload k less, by rw [← all.follows k less]; exact next⟩

theorem Finished.clean {f : File} {width height loops n : Nat} {start : Nat → Nat} {w : Nat → Frame} (all : Finished f width height loops n start w)
    (tidy : Tidy f width height n start w) : Clean f width height (at0 f 20) 0 none 30 ((List.range n).map w) := by
  refine ⟨by rcases all.flags with h | h <;> rw [h] <;> decide, ?_, rfl, by simp, by simp, ?_⟩
  · rcases all.flags with none | some
    · refine .inr ⟨?_, ?_⟩
      · intro v mem
        obtain ⟨k, less, rfl⟩ := List.mem_map.mp mem
        cases alpha : (w k).transparent with
        | false => rfl
        | true => have := tidy.alpha k (List.mem_range.mp less) alpha; omega
      · intro v mem
        have first : v = w 0 := by
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := all.some; omega⟩
          rw [List.range_succ_eq_map] at mem
          simpa using mem.symm
        subst first
        have good := (all.frames.good 0 all.some).inside
        have wide : ¬(w 0).place.w < width := fun h => by have := tidy.covers (.inl h); omega
        have high : ¬(w 0).place.h < height := fun h => by have := tidy.covers (.inr h); omega
        generalize (w 0).place = r at good wide high
        cases r
        simp only [Rect.mk.injEq]
        simp only at good wide high
        omega
    · exact .inl (by rw [some])
  · have := payloads all.frames tidy n 0 (by omega)
    rwa [all.first, ← List.range_eq_range'] at this

/-- So nobody can say anything against the file. -/
theorem Finished.strict {f : File} {width height loops n : Nat} {start : Nat → Nat} {w : Nat → Frame} (all : Finished f width height loops n start w)
    (tidy : Tidy f width height n start w) : strict f = .ok () := written_strict all.holds (all.clean tidy)

end Kotsubu.Spec.Webp.Written
