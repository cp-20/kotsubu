import Spec.WebpChained

/-! # A finished animation gets a color profile

add_rgb_profile() in native/webp.c puts a color profile into a file that is complete. Its proof follows any one byte of the new file: it has the
same first chunk with another size and one more flag, then the profile, and behind it everything that was behind the first chunk before: `Profiled`.
So the new file has the same frames, and this profile. -/

namespace Kotsubu.Spec.Webp.Written

open Places (at0)
open WrittenFollowed (webpWritesCanvas webpWritesProfile)

/-- How many bytes the chunk with the profile has -/
def chunkOf (p : File) : Nat := 8 + p.size + p.size % 2

/-- What add_rgb_profile() promises: g is the file f with the profile p. -/
structure Profiled (f g p : File) (width height : Nat) : Prop where
  size : g.size = f.size + chunkOf p
  small : g.size < 2 ^ 31
  canvas : ∀ i < 30, i ≠ 20 → ∃ any s, at0 g i = webpWritesCanvas any s i g.size 0 width height
  flags : at0 g 20 = at0 f 20 ||| 32
  head : ∀ i < 8, ∃ any s, at0 g (30 + i) = webpWritesProfile any s i p.size
  bytes : ∀ i < p.size, at0 g (38 + i) = at0 p i
  pad : p.size % 2 = 1 → at0 g (38 + p.size) = 0
  behind : ∀ i, 30 ≤ i → i < f.size → at0 g (chunkOf p + i) = at0 f i

/-- Two parts with the same bytes are the same. -/
theorem same_part {f g : File} {a b n : Nat} (insideG : a + n ≤ g.size) (insideF : b + n ≤ f.size) (same : ∀ i < n, at0 g (a + i) = at0 f (b + i)) :
    g.extract a (a + n) = f.extract b (b + n) := by
  apply ByteArray.ext
  apply Array.ext
  · show (g.extract a (a + n)).size = (f.extract b (b + n)).size
    rw [ByteArray.size_extract, ByteArray.size_extract]
    omega
  intro i less less'
  have inside : i < n := by
    have : i < (g.extract a (a + n)).size := less
    rw [ByteArray.size_extract] at this
    omega
  show (g.extract a (a + n))[i] = (f.extract b (b + n))[i]
  rw [ByteArray.getElem_extract, ByteArray.getElem_extract]
  have := same i inside
  simp only [at0, show a + i < g.size by omega, show b + i < f.size by omega, dite_true] at this
  exact UInt8.toNat_inj.mp this

section
variable {f g p : File} {width height loops n : Nat} {start : Nat → Nat} {w : Nat → Frame}

/-- Each payload is the same, only further back. -/
theorem Profiled.payload (put : Profiled f g p width height) (all : Finished f width height loops n start w) {k : Nat} (less : k < n) :
    g.extract (chunkOf p + start k + 24) (chunkOf p + start k + 24 + (w k).size) = f.extract (start k + 24) (start k + 24 + (w k).size) ∧ 44 ≤ start k := by
  have follows := all.frames.follows k less
  have room := all.frames.within (n - (k + 1)) (k + 1) (by omega)
  have front : ∀ m ≤ n, 44 ≤ start m := by
    intro m
    induction m with
    | zero => intro _; have := all.first; omega
    | succ m before => intro small; have := all.frames.follows m (by omega); have := before (by omega); omega
  have := front k (by omega)
  have size := put.size
  refine ⟨same_part (by omega) (by omega) fun i inside => ?_, this⟩
  have := put.behind (start k + 24 + i) (by omega) (by omega)
  rwa [show chunkOf p + (start k + 24 + i) = chunkOf p + start k + 24 + i by omega] at this

theorem Profiled.chained (put : Profiled f g p width height) (all : Finished f width height loops n start w) :
    Chained g width height n (fun k => chunkOf p + start k) w where
  good := all.frames.good
  follows k less := by have := all.frames.follows k less; show chunkOf p + start (k + 1) = _; omega
  last := by have := all.frames.last; have := put.size; show chunkOf p + start n = _; omega
  head k less i inside := by
    obtain ⟨any, s, over, front, byte⟩ := all.frames.head k less i inside
    have follows := all.frames.follows k less
    have room := all.frames.within (n - (k + 1)) (k + 1) (by omega)
    have := (put.payload all less).2
    refine ⟨any, s, over, front, ?_⟩
    rw [← byte, ← put.behind (start k + i) (by omega) (by omega)]
    congr 1
    show chunkOf p + start k + i = _
    omega
  payload k less := by
    have := all.frames.payload k less
    rwa [← (put.payload all less).1] at this

theorem Profiled.holds (put : Profiled f g p width height) (all : Finished f width height loops n start w) :
    Holds g width height (at0 g 20) 0 loops (some p) (30 + chunkOf p) ((List.range n).map w) := by
  have room := all.frames.within n 0 (by omega)
  have first := all.first
  have some := all.some
  have size := put.size
  have small := put.small
  have long : chunkOf p = 8 + p.size + p.size % 2 := rfl
  obtain ⟨someW, someH, wide, high, area⟩ := all.sides
  have flags : at0 g 20 = 34 ∨ at0 g 20 = 50 := by
    rw [put.flags]
    rcases all.flags with h | h <;> rw [h] <;> decide
  have less : at0 g 20 < 256 := by omega
  refine ⟨all.sides, by omega, ⟨less, by rcases flags with h | h <;> rw [h] <;> decide, by decide, all.often⟩, riff_from put.canvas (by omega) small,
    canvas_from put.canvas ⟨someW, someH, wide, high⟩ (by omega) less, ⟨?_, by omega, ?_, by omega⟩, plays_from (fun i inside => ?_) (by omega),
    some_frame some w, ?_⟩
  · refine Has.of (by simp [profileHead, low_length]; omega) fun k inside => ?_
    have inside' : k < 8 := by simpa [profileHead, low_length] using inside
    obtain ⟨any, s, byte⟩ := put.head k inside'
    rw [byte]
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [webpWritesProfile, profileHead, low, mask, Nat.shiftRight_eq_div_pow] <;> (try omega)
  · have := same_part (f := p) (g := g) (a := 38) (b := 0) (n := p.size) (by omega) (by omega) fun i inside => by
      rw [Nat.zero_add]; exact put.bytes i inside
    rw [this, Nat.zero_add]
    simp
  · obtain ⟨any, s, byte⟩ := all.plays i inside
    refine ⟨any, s, ?_⟩
    rw [← byte, ← put.behind (30 + i) (by omega) (by omega)]
    congr 1
    omega
  · have := Written.chained (put.chained all) wide high
    rwa [show chunkOf p + start 0 = 30 + chunkOf p + 14 by omega] at this

/-- So the definition reads the new file as the same frames, together with this profile. -/
theorem Profiled.reads (put : Profiled f g p width height) (all : Finished f width height loops n start w) :
    readWebp g = .ok (movieOf width height loops (some p) ((List.range n).map w)) := written (put.holds all)

theorem Profiled.tidy (put : Profiled f g p width height) (all : Finished f width height loops n start w) (tidy : Tidy f width height n start w) :
    Payloads g (30 + chunkOf p + 14) ((List.range n).map w) := by
  have same : ∀ m k, k + m = n → Payloads g (chunkOf p + start k) ((List.range' k m).map w) := by
    intro m
    induction m with
    | zero => intro _ _; simp [Payloads]
    | succ m more =>
      intro k eq
      have less : k < n := by omega
      have next := more (k + 1) (by omega)
      have strictly := tidy.payload k less
      rw [← (put.payload all less).1] at strictly
      rw [List.range'_succ, List.map_cons]
      refine ⟨strictly, ?_⟩
      rwa [show chunkOf p + start k + 24 + (w k).size = chunkOf p + start (k + 1) by have := all.frames.follows k less; omega]
  have := same n 0 (by omega)
  have first := all.first
  rwa [← List.range_eq_range', show chunkOf p + start 0 = 30 + chunkOf p + 14 by omega] at this

/-- And nobody can say anything against the new file, if the profile is one that a file can have. -/
theorem Profiled.strict (put : Profiled f g p width height) (all : Finished f width height loops n start w) (tidy : Tidy f width height n start w)
    (fits : fitsProfile p = true) : strict g = .ok () := by
  have old := all.clean tidy
  have size := put.size
  have some := all.some
  have room := all.frames.within n 0 (by omega)
  have first := all.first
  have long : chunkOf p = 8 + p.size + p.size % 2 := rfl
  have flags : at0 f 20 = 2 ∧ at0 g 20 = 34 ∨ at0 f 20 = 18 ∧ at0 g 20 = 50 := by
    rw [put.flags]
    rcases all.flags with h | h <;> rw [h] <;> decide
  refine written_strict (put.holds all) ⟨by rcases flags with h | h <;> rw [h.2] <;> simp, ?_, rfl, ?_, ?_, put.tidy all tidy⟩
  · rcases flags with h | h
    · have := old.alpha
      rw [h.1] at this
      exact .inr (this.resolve_left (by decide))
    · exact .inl (by rw [h.2])
  · intro q mem
    cases mem
    exact fits
  · intro q mem
    cases mem
    rcases Nat.mod_two_eq_zero_or_one p.size with even | odd
    · exact .inl even
    · refine .inr (Has.has ?_)
      exact ⟨by omega, put.pad odd, by simp only [Has]; omega⟩
end

end Kotsubu.Spec.Webp.Written
