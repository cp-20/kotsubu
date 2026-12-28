import Spec.WriterPixelBits
import Spec.WriterCodeWritten
import Spec.WriterUndone

/-! # A reader gets the rests of all pixels

If the bits of all pixels are in a file, and the reader has codes that lead to each value, then the definition of the format reads one
rest after the other. WriterUndone.lean makes pixels of them. -/

namespace Kotsubu.Spec.Writer.Followed

open Vp8l (Code Coding Decoded Group readNext readRest readPixels)

/-- The code of the reader for each channel -/
def codeFor (g : Group) (c : Nat) : Code := if c = 0 then g.green else if c = 1 then g.red else if c = 2 then g.blue else g.alpha

/-- The codewords for this rest lead a reader to it. -/
def LeadsTo (codes : Nat → Nat → Nat) (g : Group) (r : Nat) : Prop := ∀ c < 4, ∀ s : Nat, (c = 0 ∧ s = 8 ∨ c = 1 ∧ s = 16 ∨ c = 2 ∧ s = 0 ∨ c = 3 ∧ s = 24) →
  ∀ (f : File) (i : Nat), (∀ j < codes c (r >>> s &&& 255) >>> 16, lowBit f (i + j) = .ok ((codes c (r >>> s &&& 255) &&& 65535).testBit j).toNat) →
    (codeFor g c).read f i = .ok (r >>> s &&& 255, i + codes c (r >>> s &&& 255) >>> 16)

theorem InFile.bits {f : File} {i n stop p c x : Nat} {v : Nat → Bool} (all : InFile f i n stop v) (h : Holds v p c x) (low : n ≤ p) (high : p + c ≤ stop) :
    ∀ j < c, lowBit f (i + (p - n) + j) = .ok (x.testBit j).toNat := fun j hj => by
  have := all (p + j) (by omega) (by omega)
  rw [show i + (p - n) + j = i + (p + j - n) by omega, this, h j hj]

theorem byte_shift (r s : Nat) : r >>> s &&& 255 = r / 2 ^ s % 256 := by
  rw [show (255 : Nat) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]

/-- One pixel -/
theorem pixel_read {f : File} {i n stop p r : Nat} {v : Nat → Bool} {codes : Nat → Nat → Nat} {c : Coding} {d : Decoded} {g : Group} (file : InFile f i n stop v) (at' : PixelAt codes v p r)
    (leads : LeadsTo codes g r) (group : ∀ x y, c.group x y = g) (low : n ≤ p) (high : p + bitsOf (fun c v => codes c v >>> 16) r ≤ stop) :
    readNext c d f (i + (p - n)) = .ok (d.push c (colorOf r), i + (p + bitsOf (fun c v => codes c v >>> 16) r - n)) := by
  obtain ⟨h0, h1, h2, h3⟩ := at'
  simp only [bitsOf] at high ⊢
  have r0 := leads 0 (by omega) 8 (by omega) f _ (file.bits h0 low (by omega))
  have r1 := leads 1 (by omega) 16 (by omega) f _ (file.bits h1 (by omega) (by omega))
  have r2 := leads 2 (by omega) 0 (by omega) f _ (file.bits h2 (by omega) (by omega))
  have r3 := leads 3 (by omega) 24 (by omega) f _ (file.bits h3 (by omega) (by omega))
  simp only [codeFor, show ((1 : Nat) = 0) = False by simp, show ((2 : Nat) = 0) = False by simp, show ((3 : Nat) = 0) = False by simp, show ((2 : Nat) = 1) = False by simp, show ((3 : Nat) = 1) = False by simp,
    show ((3 : Nat) = 2) = False by simp, if_true, if_false] at r0 r1 r2 r3
  have small : r >>> 8 &&& 255 < 256 := by rw [byte_shift]; omega
  have color : (⟨(r >>> 16 &&& 255).toUInt8, (r >>> 8 &&& 255).toUInt8, (r >>> 0 &&& 255).toUInt8, (r >>> 24 &&& 255).toUInt8⟩ : Color) = colorOf r := by
    simp only [byte_shift, colorOf, Nat.pow_zero, Nat.div_one]
  rw [← color]
  generalize codes 0 (r >>> 8 &&& 255) >>> 16 = l0 at *
  generalize codes 1 (r >>> 16 &&& 255) >>> 16 = l1 at *
  generalize codes 2 (r >>> 0 &&& 255) >>> 16 = l2 at *
  generalize codes 3 (r >>> 24 &&& 255) >>> 16 = l3 at *
  rw [show i + (p - n) + l0 = i + (p + l0 - n) by omega] at r0
  rw [show i + (p + l0 - n) + l1 = i + (p + l0 + l1 - n) by omega] at r1
  rw [show i + (p + l0 + l1 - n) + l2 = i + (p + l0 + l1 + l2 - n) by omega] at r2
  rw [show i + (p + l0 + l1 + l2 - n) + l3 = i + (p + (l0 + l1 + l2 + l3) - n) by omega] at r3
  simp only [readNext, group, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, r0, r1, r2, r3, small, if_true]

/-- Where the bits of pixel i begin, if those of the first one begin at n -/
def startOf (long : Nat → Nat → Nat) (pixels : Nat → Nat) (stride w n i : Nat) : Nat := n + allBits long pixels stride w (i / w) + rowBits long pixels stride (i / w * stride) (i % w)

theorem start_next {long : Nat → Nat → Nat} {pixels : Nat → Nat} {stride w n i : Nat} (some : 1 ≤ w) :
    startOf long pixels stride w n (i + 1) = startOf long pixels stride w n i + bitsOf long (restAt pixels stride w i) := by
  obtain ⟨x, y, hx, is⟩ : ∃ x y, x < w ∧ i = y * w + x := ⟨i % w, i / w, Nat.mod_lt _ some, by rw [Nat.mul_comm]; exact (Nat.div_add_mod i w).symm⟩
  obtain ⟨down, across⟩ := place_of (y := y) hx
  rw [← is] at down across
  unfold startOf restAt
  rw [down, across]
  have more : rowBits long pixels stride (y * stride) (x + 1) = rowBits long pixels stride (y * stride) x + bitsOf long (restOf pixels stride (y * stride) x) := rfl
  by_cases last : x + 1 = w
  · have e : i + 1 = (y + 1) * w + 0 := by rw [is, Nat.succ_mul]; omega
    obtain ⟨down', across'⟩ := place_of (y := y + 1) (x := 0) (w := w) (by omega)
    rw [← e] at down' across'
    rw [down', across']
    have row : allBits long pixels stride w (y + 1) = allBits long pixels stride w y + rowBits long pixels stride (y * stride) w := rfl
    have none : rowBits long pixels stride ((y + 1) * stride) 0 = 0 := rfl
    rw [row, none, ← last, more]; omega
  · obtain ⟨down', across'⟩ := place_of (y := y) (x := x + 1) (w := w) (by omega)
    rw [show y * w + (x + 1) = i + 1 by omega] at down' across'
    rw [down', across', more]; omega

theorem start_grows {long : Nat → Nat → Nat} {pixels : Nat → Nat} {stride w n i j : Nat} (some : 1 ≤ w) (h : i ≤ j) : startOf long pixels stride w n i ≤ startOf long pixels stride w n j := by
  induction j with
  | zero => obtain rfl : i = 0 := by omega
            exact Nat.le_refl _
  | succ j ih =>
    by_cases e : i = j + 1
    · rw [e]; exact Nat.le_refl _
    · rw [start_next some]; have := ih (by omega); omega

/-- **All pixels.** The reader stops behind the last one. -/
theorem pixels_read {f : File} {i n stop stride w h : Nat} {v : Nat → Bool} {codes : Nat → Nat → Nat} {pixels : Nat → Nat} {g : Group} (some : 1 ≤ w) (file : InFile f i n stop v)
    (there : ∀ k < w * h, PixelAt codes v (startOf (fun c v => codes c v >>> 16) pixels stride w n k) (restAt pixels stride w k)) (leads : ∀ k < w * h, LeadsTo codes g (restAt pixels stride w k))
    (end' : startOf (fun c v => codes c v >>> 16) pixels stride w n (w * h) ≤ stop) :
    readPixels { w, h, cacheBits := 0, group := fun _ _ => g } f i = .ok (.make w h fun x y => colorOf (restAt pixels stride w (y * w + x)), i + (startOf (fun c v => codes c v >>> 16) pixels stride w n (w * h) - n)) := by
  let c : Coding := { w, h, cacheBits := 0, group := fun _ _ => g }
  have all : ∀ steps k (d : Decoded), k + steps = w * h → d.pixels.size = k → (∀ j < k, d.pixels[j]! = colorOf (restAt pixels stride w j)) →
      ∃ d' : Decoded, readRest c steps d f (i + (startOf (fun c v => codes c v >>> 16) pixels stride w n k - n)) = .ok (d', i + (startOf (fun c v => codes c v >>> 16) pixels stride w n (w * h) - n)) ∧
        ∀ j < w * h, d'.pixels[j]! = colorOf (restAt pixels stride w j) := by
    intro steps
    induction steps with
    | zero =>
      intro k d e _ same
      obtain rfl : k = w * h := by omega
      exact ⟨d, rfl, same⟩
    | succ steps ih =>
      intro k d e size same
      have lt : k < w * h := by omega
      have low : n ≤ startOf (fun c v => codes c v >>> 16) pixels stride w n k := by unfold startOf; omega
      have next := start_next (long := fun c v => codes c v >>> 16) (pixels := pixels) (stride := stride) (n := n) (i := k) some
      have grow := start_grows (long := fun c v => codes c v >>> 16) (pixels := pixels) (stride := stride) (n := n) some (show k + 1 ≤ w * h by omega)
      have one := pixel_read (c := c) (d := d) file (there k lt) (leads k lt) (fun _ _ => rfl) low (by omega)
      rw [← next] at one
      obtain ⟨d', reads, same'⟩ := ih (k + 1) (d.push c (colorOf (restAt pixels stride w k))) (by omega) (by show (d.pixels.push _).size = k + 1; rw [Array.size_push, size]) (fun j hj => by
        show (d.pixels.push _)[j]! = _
        rw [push_at size]
        by_cases e : j = k
        · rw [if_pos e, e]
        · rw [if_neg e]; exact same j (by omega))
      refine ⟨d', ?_, same'⟩
      have go : d.pixels.size < c.w * c.h := by rw [size]; exact lt
      simp only [readRest, go, if_true, bind, ReaderT.bind, StateT.bind, Except.bind, one]
      exact reads
  have zero : startOf (fun c v => codes c v >>> 16) pixels stride w n 0 = n := by
    unfold startOf; rw [Nat.zero_div, Nat.zero_mod]; rfl
  obtain ⟨d, reads, same⟩ := all (w * h) 0 ⟨#[], .replicate (Vp8l.cacheSize 0) ⟨0, 0, 0, 0⟩⟩ (by omega) rfl (fun j hj => absurd hj (Nat.not_lt_zero j))
  rw [zero, Nat.sub_self, Nat.add_zero] at reads
  simp only [readPixels, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure]
  rw [show readRest c (w * h) _ f i = _ from reads]
  (try simp only)
  congr 2
  simp only [Grid.make, Grid.mk.injEq, true_and]
  apply Array.ext
  · simp only [Array.size_ofFn]
  · intro j h1 h2
    simp only [Array.size_ofFn] at h2
    simp only [Array.getElem_ofFn]
    rw [show j / w * w + j % w = j by rw [Nat.mul_comm]; exact Nat.div_add_mod j w]
    exact same j h2

end Kotsubu.Spec.Writer.Followed
