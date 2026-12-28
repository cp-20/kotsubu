import Spec.WriterTableRead

/-! # A reader follows the tokens of a frame

The fast writer for the frames of an animation only copies from the row above or from the left. Its distance code has the two symbols 0 and 1
with one bit each: the first one is the pixel above, and the second one the pixel on the left. A token is an index, or a length with the
bits behind it and the bit of the distance. `Near` says what the tokens stand for, and `Near.image` what a reader gets from their bits. -/

namespace Kotsubu.Spec.Writer.Followed

open Vp8l (Code Coding Decoded Group readNext readRest readValue distanceOf)

/-- The code of the distances: 0 for the pixel above, 1 for the one on the left -/
def nearCode : Code := .next (.symbol 0) (.symbol 1)

/-- Token t is `new t` with its index, or a copy of so many pixels from the row above or from the left. The first i tokens are the first p pixels. -/
inductive Near (length : Nat → Nat) (left : Nat → Bool) (value : Nat → Nat) (w : Nat) : Nat → Nat → Prop
  | start : Near length left value w 0 0
  | one {t p : Nat} (before : Near length left value w t p) (new : length t = 0) : Near length left value w (t + 1) (p + 1)
  | copy {t p : Nat} (before : Near length left value w t p) (long : 1 ≤ length t ∧ length t ≤ 4096) (inside : (if left t then 1 else w) ≤ p)
      (same : ∀ k < length t, value (p + k) = value (p + k - if left t then 1 else w)) : Near length left value w (t + 1) (p + length t)

/-- The bits of token t in the file, which begin at bit `place t` and end at bit `place (t + 1)`. For a new pixel, `index t` is the symbol of its index. -/
structure TokenAt (f : File) (code : Code) (length : Nat → Nat) (left : Nat → Bool) (index : Nat → Nat) (place : Nat → Nat) (t : Nat) : Prop where
  new : length t = 0 → index t < 256 ∧ code.read f (place t) = .ok (index t, place (t + 1))
  copy : 1 ≤ length t → ∃ i, code.read f (place t) = .ok (256 + prefixOf (length t - 1), i) ∧ lowBits f i (followBits (length t - 1)) = .ok (restBits (length t - 1)) ∧
    lowBits f (i + followBits (length t - 1)) 1 = .ok (left t).toNat ∧ place (t + 1) = i + followBits (length t - 1) + 1

theorem near_distance (w : Nat) (some : 1 ≤ w) : distanceOf w 1 = w ∧ distanceOf w 2 = 1 := by
  constructor
  · show (max 1 (0 + 1 * (w : Int))).toNat = w
    omega
  · show (max 1 (1 + 0 * (w : Int))).toNat = 1
    omega

theorem near_read {f : File} {i b : Nat} (bit : lowBits f i 1 = .ok b) (small : b ≤ 1) : nearCode.read f i = .ok (b, i + 1) := by
  have which : b = 0 ∨ b = 1 := by omega
  rcases which with rfl | rfl
  · simp only [nearCode, Code.read, Vp8l.readBits, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, bit, if_true]
  · simp only [nearCode, Code.read, Vp8l.readBits, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, bit, show ((1 : Nat) = 0) = False by simp, if_false]

section
variable {f : File} {g : Group} {length index place value : Nat → Nat} {left : Nat → Bool} {w h n : Nat}

/-- **After some tokens, a reader has their pixels.** -/
theorem Near.followed {t p : Nat} (near : Near length left value w t p) (tokens : ∀ t < n, TokenAt f g.green length left index place t) (names : ∀ t p, t < n → Near length left value w t p → length t = 0 → index t = value p)
    (empty : g.red = .symbol 0 ∧ g.blue = .symbol 0 ∧ g.alpha = .symbol 0) (far : g.distance = nearCode) (wide : 1 ≤ w) (few : t ≤ n) (fits : p ≤ w * h) {d : Decoded} (none : d.pixels.size = 0) :
    ∃ steps ≤ p, ∃ d' : Decoded, d'.pixels.size = p ∧ (∀ j < p, d'.pixels[j]! = indexColor (value j)) ∧
      ∀ rest, readRest { w, h, cacheBits := 0, group := fun _ _ => g } (steps + rest) d f (place 0) = readRest { w, h, cacheBits := 0, group := fun _ _ => g } rest d' f (place t) := by
  induction near with
  | start => exact ⟨0, Nat.le_refl _, d, none, fun j hj => absurd hj (Nat.not_lt_zero j), fun rest => by rw [Nat.zero_add]⟩
  | @one t p before new ih =>
    obtain ⟨steps, less, d', size, all, reads⟩ := ih (by omega) (by omega)
    obtain ⟨small, first⟩ := (tokens t (by omega)).new new
    have is := names t p (by omega) before new
    have next : readNext { w, h, cacheBits := 0, group := fun _ _ => g } d' f (place t) = .ok (d'.push { w, h, cacheBits := 0, group := fun _ _ => g } (indexColor (value p)), place (t + 1)) := by
      rw [← is]
      simp only [readNext, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, first, small, if_true, empty.1, empty.2.1, empty.2.2, Code.read]; rfl
    refine ⟨steps + 1, by omega, d'.push { w, h, cacheBits := 0, group := fun _ _ => g } (indexColor (value p)), by show (d'.pixels.push _).size = _; rw [Array.size_push, size], fun j hj => ?_, fun rest => ?_⟩
    · show (d'.pixels.push _)[j]! = _
      rw [push_at size]
      by_cases last : j = p
      · rw [if_pos last, last]
      · rw [if_neg last]; exact all j (by omega)
    · have go : d'.pixels.size < w * h := by omega
      rw [show steps + 1 + rest = steps + (rest + 1) by omega, reads]
      simp only [readRest, go, if_true, bind, ReaderT.bind, StateT.bind, Except.bind, next]
  | @copy t p before long inside same ih =>
    obtain ⟨steps, less, d', size, all, reads⟩ := ih (by omega) (by omega)
    obtain ⟨i, r1, r2, r3, end'⟩ := (tokens t (by omega)).copy long.1
    obtain ⟨y, hy⟩ : ∃ y, length t = y + 1 := ⟨length t - 1, by omega⟩
    rw [hy] at long same fits
    rw [hy, Nat.add_sub_cancel] at r1 r2 r3 end'
    have p1 := prefix_length (y := y) (by omega)
    have r2 : readValue (prefixOf y) f i = .ok (y + 1, i + followBits y) := value_back (by omega) r2
    have small : (left t).toNat ≤ 1 := by cases left t <;> decide
    have r3 : g.distance.read f (i + followBits y) = .ok ((left t).toNat, i + followBits y + 1) := by rw [far]; exact near_read r3 small
    have r4 : ∀ j, readValue (left t).toNat f j = .ok ((left t).toNat + 1, j) := fun j => by
      have : (left t).toNat < 4 := by omega
      simp only [readValue, this, if_true]; rfl
    have distance : distanceOf w ((left t).toNat + 1) = if left t then 1 else w := by
      cases left t
      · exact (near_distance w wide).1
      · exact (near_distance w wide).2
    have one : 1 ≤ if left t then 1 else w := by split <;> omega
    have next : readNext { w, h, cacheBits := 0, group := fun _ _ => g } d' f (place t) =
        .ok (d'.copy { w, h, cacheBits := 0, group := fun _ _ => g } (if left t then 1 else w) (y + 1), place (t + 1)) := by
      simp only [readNext, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, r1, show ¬ 256 + prefixOf y < 256 by omega, show 256 + prefixOf y < 256 + 24 by omega, if_true, if_false,
        show 256 + prefixOf y - 256 = prefixOf y by omega, r2, r3, r4, distance, rule, size, inside, fits, lifted, decide_true, end']
    obtain ⟨size', all'⟩ := copied (e := { w, h, cacheBits := 0, group := fun _ _ => g }) (want := fun j => indexColor (value j)) one (y + 1) d' (by omega) (by rw [size]; exact all) (fun k hk => by
      show indexColor (value _) = indexColor (value _); rw [size, same k hk])
    rw [size] at size' all'
    rw [hy]
    refine ⟨steps + 1, by omega, _, size', all', fun rest => ?_⟩
    have go : d'.pixels.size < w * h := by omega
    rw [show steps + 1 + rest = steps + (rest + 1) by omega, reads]
    simp only [readRest, go, if_true, bind, ReaderT.bind, StateT.bind, Except.bind, next]

/-- **If the tokens go to the last pixel, a reader gets the whole image of indices**, and stops behind the last token. -/
theorem Near.image (near : Near length left value w n (w * h)) (tokens : ∀ t < n, TokenAt f g.green length left index place t) (names : ∀ t p, t < n → Near length left value w t p → length t = 0 → index t = value p)
    (empty : g.red = .symbol 0 ∧ g.blue = .symbol 0 ∧ g.alpha = .symbol 0) (far : g.distance = nearCode) (wide : 1 ≤ w) :
    Vp8l.readPixels { w, h, cacheBits := 0, group := fun _ _ => g } f (place 0) = .ok (.make w h fun x y => indexColor (value (y * w + x)), place n) := by
  obtain ⟨steps, less, d', size, all, reads⟩ := near.followed (h := h) tokens names empty far wide (Nat.le_refl _) (Nat.le_refl _) (d := ⟨#[], .replicate (Vp8l.cacheSize 0) ⟨0, 0, 0, 0⟩⟩) rfl
  have last : ∀ rest, readRest { w, h, cacheBits := 0, group := fun _ _ => g } rest d' f (place n) = .ok (d', place n) := fun rest => by
    cases rest with
    | zero => rfl
    | succ rest =>
      have stop : ¬ d'.pixels.size < w * h := by omega
      simp only [readRest, stop, if_false]; rfl
  have whole := (reads (w * h - steps)).trans (last _)
  rw [show steps + (w * h - steps) = w * h by omega] at whole
  simp only [Vp8l.readPixels, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure]
  rw [show readRest _ (w * h) _ f (place 0) = _ from whole]
  (try simp only)
  congr 2
  simp only [Grid.make, Grid.mk.injEq, true_and]
  apply Array.ext
  · simp only [Array.size_ofFn]
  · intro j h1 h2
    simp only [Array.size_ofFn] at h2
    simp only [Array.getElem_ofFn]
    rw [show j / w * w + j % w = j by rw [Nat.mul_comm]; exact Nat.div_add_mod j w]
    exact all j h2
end

end Kotsubu.Spec.Writer.Followed
