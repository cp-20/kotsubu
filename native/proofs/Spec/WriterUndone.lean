import Spec.WriterWeighed
import Spec.Vp8l

/-! # The reader undoes what the simple way does with the colors

For each pixel the simple way takes its green from red and blue, and then the mean of the pixels to its left and above it, which were
changed in the same way. Here are the words of the C code as four bytes each, then the colors of the format, and then all pixels
of a picture. -/

namespace Kotsubu.Spec.Writer.Followed

/-- A word of four bytes, the lowest one first -/
def word (a b c d : Nat) : Nat := a + 256 * (b + 256 * (c + 256 * d))

theorem word_is {x : Nat} (h : x < 2 ^ 32) : ∃ a b c d, a < 256 ∧ b < 256 ∧ c < 256 ∧ d < 256 ∧ x = word a b c d :=
  ⟨x % 256, x / 256 % 256, x / 65536 % 256, x / 16777216, by omega, by omega, by omega, by omega, by unfold word; omega⟩

theorem low_and {a b r s : Nat} (ha : a < 256) (hb : b < 256) : (a + 256 * r) &&& (b + 256 * s) = (a &&& b) + 256 * (r &&& s) := by
  have low := Nat.and_mod_two_pow (a := a + 256 * r) (b := b + 256 * s) (n := 8)
  have high := Nat.shiftRight_and_distrib (a := a + 256 * r) (b := b + 256 * s) (i := 8)
  simp only [Nat.shiftRight_eq_div_pow] at high
  rw [show (a + 256 * r) % 2 ^ 8 = a by omega, show (b + 256 * s) % 2 ^ 8 = b by omega] at low
  rw [show (a + 256 * r) / 2 ^ 8 = r by omega, show (b + 256 * s) / 2 ^ 8 = s by omega] at high
  omega

theorem low_or {a b r s : Nat} (ha : a < 256) (hb : b < 256) : (a + 256 * r) ||| (b + 256 * s) = (a ||| b) + 256 * (r ||| s) := by
  have low := Nat.or_mod_two_pow (a := a + 256 * r) (b := b + 256 * s) (n := 8)
  have high := Nat.shiftRight_or_distrib (a := a + 256 * r) (b := b + 256 * s) (i := 8)
  simp only [Nat.shiftRight_eq_div_pow] at high
  rw [show (a + 256 * r) % 2 ^ 8 = a by omega, show (b + 256 * s) % 2 ^ 8 = b by omega] at low
  rw [show (a + 256 * r) / 2 ^ 8 = r by omega, show (b + 256 * s) / 2 ^ 8 = s by omega] at high
  omega

theorem low_xor {a b r s : Nat} (ha : a < 256) (hb : b < 256) : (a + 256 * r) ^^^ (b + 256 * s) = (a ^^^ b) + 256 * (r ^^^ s) := by
  have low := Nat.xor_mod_two_pow (a := a + 256 * r) (b := b + 256 * s) (n := 8)
  have high := Nat.shiftRight_xor_distrib (a := a + 256 * r) (b := b + 256 * s) (i := 8)
  simp only [Nat.shiftRight_eq_div_pow] at high
  rw [show (a + 256 * r) % 2 ^ 8 = a by omega, show (b + 256 * s) % 2 ^ 8 = b by omega] at low
  rw [show (a + 256 * r) / 2 ^ 8 = r by omega, show (b + 256 * s) / 2 ^ 8 = s by omega] at high
  omega

section
variable {a b c d a' b' c' d' : Nat} (ha : a < 256) (hb : b < 256) (hc : c < 256) (ha' : a' < 256) (hb' : b' < 256) (hc' : c' < 256)
include ha hb hc ha' hb' hc'
theorem word_and : word a b c d &&& word a' b' c' d' = word (a &&& a') (b &&& b') (c &&& c') (d &&& d') := by unfold word; rw [low_and ha ha', low_and hb hb', low_and hc hc']
theorem word_or : word a b c d ||| word a' b' c' d' = word (a ||| a') (b ||| b') (c ||| c') (d ||| d') := by unfold word; rw [low_or ha ha', low_or hb hb', low_or hc hc']
theorem word_xor : word a b c d ^^^ word a' b' c' d' = word (a ^^^ a') (b ^^^ b') (c ^^^ c') (d ^^^ d') := by unfold word; rw [low_xor ha ha', low_xor hb hb', low_xor hc hc']
end

theorem or_all : ∀ a < 256, a ||| 255 = 255 := by decide +kernel
theorem and_all : ∀ a < 256, a &&& 255 = a := by decide +kernel
theorem mean_byte : ∀ a < 256, ∀ b < 256, (a ^^^ b) / 2 + (a &&& b) = (a + b) / 2 := by decide +kernel
theorem half_byte : ∀ a < 256, a &&& 127 = a % 128 := by decide +kernel
theorem xor_byte {a b : Nat} (ha : a < 256) (hb : b < 256) : a ^^^ b < 256 := Nat.xor_lt_two_pow (n := 8) ha hb

theorem mask_high : 4278255360 = word 0 255 0 255 := by decide
theorem mask_low : 16711935 = word 255 0 255 0 := by decide

/-- subtract() works on each byte. -/
theorem subtract_word {a b c d a' b' c' d' : Nat} (ha : a < 256) (hb : b < 256) (hc : c < 256) (hd : d < 256) (ha' : a' < 256) (hb' : b' < 256) (hc' : c' < 256) (hd' : d' < 256) :
    subtract (word a b c d) (word a' b' c' d') = word ((a + 256 - a') % 256) ((b + 256 - b') % 256) ((c + 256 - c') % 256) ((d + 256 - d') % 256) := by
  have zero : (0 : Nat) < 256 := by decide
  have most : (255 : Nat) < 256 := by decide
  simp only [subtract, mask_high, mask_low]
  rw [word_or ha hb hc most zero most, word_or ha hb hc zero most zero, word_and ha' hb' hc' zero most zero, word_and ha' hb' hc' most zero most]
  simp only [Nat.or_zero, Nat.and_zero, or_all a ha, or_all b hb, or_all c hc, or_all d hd, and_all a' ha', and_all b' hb', and_all c' hc', and_all d' hd']
  have one : (word 255 b 255 d + (2 ^ 32 - word 0 b' 0 d')) % 2 ^ 32 = word 255 ((b + 256 - b') % 256) ((255 + (b + 256 - b') / 256 - 1) % 256) ((d + 256 - d' + (255 + (b + 256 - b') / 256 - 1) / 256) % 256) := by unfold word; omega
  have two : (word a 255 c 255 + (2 ^ 32 - word a' 0 c' 0)) % 2 ^ 32 = word ((a + 256 - a') % 256) ((255 + (a + 256 - a') / 256 - 1) % 256) ((c + 256 - c' + (255 + (a + 256 - a') / 256 - 1) / 256) % 256) ((255 + (c + 256 - c' + (255 + (a + 256 - a') / 256 - 1) / 256) / 256 - 1) % 256) := by
    unfold word; omega
  rw [one, two, word_and (by omega) (by omega) (by omega) zero most zero, word_and (by omega) (by omega) (by omega) most zero most]
  simp only [Nat.and_zero]
  rw [and_all _ (by omega), and_all _ (by omega), and_all _ (by omega), and_all _ (by omega), word_or zero (by omega) zero (by omega) zero (by omega)]
  simp only [Nat.zero_or, Nat.or_zero]
  unfold word; omega

/-- The mean of each byte -/
theorem mean_word {a b c d a' b' c' d' : Nat} (ha : a < 256) (hb : b < 256) (hc : c < 256) (hd : d < 256) (ha' : a' < 256) (hb' : b' < 256) (hc' : c' < 256) (hd' : d' < 256) :
    ((((word a b c d ^^^ word a' b' c' d') >>> 1) &&& 2139062143) + (word a b c d &&& word a' b' c' d')) % 2 ^ 32 = word ((a + a') / 2) ((b + b') / 2) ((c + c') / 2) ((d + d') / 2) := by
  have xa := xor_byte ha ha'
  have xb := xor_byte hb hb'
  have xc := xor_byte hc hc'
  have xd := xor_byte hd hd'
  have ma := mean_byte a ha a' ha'
  have mb := mean_byte b hb b' hb'
  have mc := mean_byte c hc c' hc'
  have md := mean_byte d hd d' hd'
  rw [word_xor ha hb hc ha' hb' hc', word_and ha hb hc ha' hb' hc']
  generalize a ^^^ a' = x at *
  generalize b ^^^ b' = y at *
  generalize c ^^^ c' = z at *
  generalize d ^^^ d' = u at *
  have half : word x y z u >>> 1 = word (x / 2 + 128 * (y % 2)) (y / 2 + 128 * (z % 2)) (z / 2 + 128 * (u % 2)) (u / 2) := by rw [Nat.shiftRight_eq_div_pow]; unfold word; omega
  rw [half, show (2139062143 : Nat) = word 127 127 127 127 by decide, word_and (by omega) (by omega) (by omega) (by decide) (by decide) (by decide), half_byte _ (by omega), half_byte _ (by omega),
    half_byte _ (by omega), half_byte _ (by omega)]
  unfold word; omega

/-- The color of a word: blue is in the lowest byte. -/
def colorOf (x : Nat) : Color := ⟨(x / 65536 % 256).toUInt8, (x / 256 % 256).toUInt8, (x % 256).toUInt8, (x / 16777216 % 256).toUInt8⟩

theorem colorOf_word {a b c d : Nat} (ha : a < 256) (hb : b < 256) (hc : c < 256) (hd : d < 256) : colorOf (word a b c d) = ⟨c.toUInt8, b.toUInt8, a.toUInt8, d.toUInt8⟩ := by
  unfold colorOf word
  rw [show (a + 256 * (b + 256 * (c + 256 * d))) / 65536 % 256 = c by omega, show (a + 256 * (b + 256 * (c + 256 * d))) / 256 % 256 = b by omega,
    show (a + 256 * (b + 256 * (c + 256 * d))) % 256 = a by omega, show (a + 256 * (b + 256 * (c + 256 * d))) / 16777216 % 256 = d by omega]

theorem byte_back {a b : Nat} (ha : a < 256) (hb : b < 256) : ((a + 256 - b) % 256).toUInt8 + b.toUInt8 = a.toUInt8 := by
  apply UInt8.toNat_inj.mp
  simp only [UInt8.toNat_add, Nat.toUInt8_eq, UInt8.toNat_ofNat']
  omega

theorem byte_mean {a b : Nat} (ha : a < 256) (hb : b < 256) : ((a.toUInt8.toNat + b.toUInt8.toNat) / 2).toUInt8 = ((a + b) / 2).toUInt8 := by
  simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat']
  rw [show a % 2 ^ 8 = a by omega, show b % 2 ^ 8 = b by omega]

theorem word_lt {a b c d : Nat} (ha : a < 256) (hb : b < 256) (hc : c < 256) (hd : d < 256) : word a b c d < 2 ^ 32 := by unfold word; omega

/-- What subtract() takes away comes back if it is added to each component. -/
theorem subtract_back {p q : Nat} (hp : p < 2 ^ 32) (hq : q < 2 ^ 32) : Vp8l.add (colorOf (subtract p q)) (colorOf q) = colorOf p ∧ subtract p q < 2 ^ 32 := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, rfl⟩ := word_is hp
  obtain ⟨a', b', c', d', ha', hb', hc', hd', rfl⟩ := word_is hq
  rw [subtract_word ha hb hc hd ha' hb' hc' hd']
  refine ⟨?_, word_lt (by omega) (by omega) (by omega) (by omega)⟩
  rw [colorOf_word (by omega) (by omega) (by omega) (by omega), colorOf_word ha' hb' hc' hd', colorOf_word ha hb hc hd]
  simp only [Vp8l.add, Vp8l.each, byte_back ha ha', byte_back hb hb', byte_back hc hc', byte_back hd hd']

/-- The same for less_green() -/
theorem green_back {p : Nat} (hp : p < 2 ^ 32) : Vp8l.addGreen (colorOf (lessGreen p)) = colorOf p ∧ lessGreen p < 2 ^ 32 := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, rfl⟩ := word_is hp
  have green : (((word a b c d >>> 8) &&& 255) * 65537) % 2 ^ 32 = word b 0 b 0 := by
    rw [show (255 : Nat) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow,
      show word a b c d / 2 ^ 8 % 2 ^ 8 = b by unfold word; omega]
    unfold word; omega
  have zero : (0 : Nat) < 256 := by decide
  rw [lessGreen, green, subtract_word ha hb hc hd hb zero hb zero]
  refine ⟨?_, word_lt (by omega) (by omega) (by omega) (by omega)⟩
  rw [colorOf_word (by omega) (by omega) (by omega) (by omega), colorOf_word ha hb hc hd]
  simp only [Vp8l.addGreen, show (b + 256 - 0) % 256 = b by omega, show (d + 256 - 0) % 256 = d by omega, byte_back ha hb, byte_back hc hb]

/-- The mean is that of the format. -/
theorem mean_color {p q : Nat} (hp : p < 2 ^ 32) (hq : q < 2 ^ 32) :
    colorOf ((((p ^^^ q) >>> 1 &&& 2139062143) + (p &&& q)) % 2 ^ 32) = Vp8l.average2 (colorOf p) (colorOf q) ∧ (((p ^^^ q) >>> 1 &&& 2139062143) + (p &&& q)) % 2 ^ 32 < 2 ^ 32 := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, rfl⟩ := word_is hp
  obtain ⟨a', b', c', d', ha', hb', hc', hd', rfl⟩ := word_is hq
  refine ⟨?_, Nat.mod_lt _ (by decide)⟩
  rw [mean_word ha hb hc hd ha' hb' hc' hd', colorOf_word (by omega) (by omega) (by omega) (by omega), colorOf_word ha hb hc hd, colorOf_word ha' hb' hc' hd']
  simp only [Vp8l.average2, Vp8l.each, byte_mean ha ha', byte_mean hb hb', byte_mean hc hc', byte_mean hd hd']

/-! ## All pixels -/

/-- The pixel number i of a picture with w columns, without its green in red and blue -/
def plainAt (pixels : Nat → Nat) (stride w i : Nat) : Nat := lessGreen (pixels (i / w * stride + i % w))

/-- What the file has for it -/
def restAt (pixels : Nat → Nat) (stride w i : Nat) : Nat := restOf pixels stride (i / w * stride) (i % w)

theorem place_of {w x y : Nat} (h : x < w) : (y * w + x) / w = y ∧ (y * w + x) % w = x := by
  constructor
  · rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h, Nat.add_zero]
  · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h]

/-- The predicted value, if all pixels before are known -/
theorem predicted {pixels : Nat → Nat} {stride w i : Nat} {done : Array Color} (some : 1 ≤ w) (wide : w ≤ stride) (words : ∀ j, pixels j < 2 ^ 32) (size : done.size = i)
    (same : ∀ j < i, done[j]! = colorOf (plainAt pixels stride w j)) :
    Vp8l.add (colorOf (restAt pixels stride w i)) (Vp8l.prediction w 7 done) = colorOf (plainAt pixels stride w i) ∧ restAt pixels stride w i < 2 ^ 32 := by
  obtain ⟨x, y, hx, is⟩ : ∃ x y, x < w ∧ i = y * w + x := ⟨i % w, i / w, Nat.mod_lt _ some, by rw [Nat.mul_comm]; exact (Nat.div_add_mod i w).symm⟩
  obtain ⟨down, across⟩ := place_of (y := y) hx
  rw [← is] at down across
  have light : ∀ j, plainAt pixels stride w j < 2 ^ 32 := fun j => (green_back (words _)).2
  have here : plainAt pixels stride w i = lessGreen (pixels (y * stride + x)) := by unfold plainAt; rw [down, across]
  have left : 0 < x → plainAt pixels stride w (i - 1) = lessGreen (pixels (y * stride + x - 1)) := fun h => by
    obtain ⟨a, b⟩ := place_of (y := y) (show x - 1 < w by omega)
    unfold plainAt; rw [show i - 1 = y * w + (x - 1) by omega, a, b, show y * stride + (x - 1) = y * stride + x - 1 by omega]
  have up : 0 < y → i ≥ w ∧ plainAt pixels stride w (i - w) = lessGreen (pixels (y * stride + x - stride)) := fun h => by
    obtain ⟨z, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
    have a1 : (z + 1) * w = z * w + w := Nat.succ_mul z w
    have a2 : (z + 1) * stride = z * stride + stride := Nat.succ_mul z stride
    obtain ⟨a, b⟩ := place_of (y := z) hx
    refine ⟨by omega, ?_⟩
    unfold plainAt; rw [show i - w = z * w + x by omega, a, b, show (z + 1) * stride + x - stride = z * stride + x by omega]
  have rest : restAt pixels stride w i = subtract (lessGreen (pixels (y * stride + x))) (if x = 0 ∧ y = 0 then 4278190080 else if y = 0 then lessGreen (pixels (y * stride + x - 1)) else
      if x = 0 then lessGreen (pixels (y * stride + x - stride)) else
        (((lessGreen (pixels (y * stride + x - 1)) ^^^ lessGreen (pixels (y * stride + x - stride))) >>> 1 &&& 2139062143) + (lessGreen (pixels (y * stride + x - 1)) &&& lessGreen (pixels (y * stride + x - stride)))) % 2 ^ 32) := by
    have positive : (y * stride > 0) = (y ≠ 0) := by
      apply propext; constructor
      · intro h e; subst e; omega
      · intro h; exact Nat.mul_pos (by omega) (by omega)
    unfold restAt restOf lessNear
    rw [down, across]
    simp only [View.get, View.move, positive]
    by_cases hx0 : x = 0 <;> by_cases hy0 : y = 0
    · subst hx0; subst hy0; simp
    · subst hx0
      have : stride ≤ y * stride := Nat.le_mul_of_pos_left _ (by omega)
      simp [hy0, show ((y : Int) * (stride : Int) + -(stride : Int)).toNat = y * stride - stride by rw [← Int.natCast_mul]; omega, show ((y : Int) * (stride : Int)).toNat = y * stride by rw [← Int.natCast_mul]; omega]
    · subst hy0; simp [hx0, show ((x : Int) + -1).toNat = x - 1 by omega]
    · have : stride ≤ y * stride := Nat.le_mul_of_pos_left _ (by omega)
      simp [hx0, hy0, show ((y : Int) * (stride : Int) + (x : Int) + -(stride : Int)).toNat = y * stride + x - stride by rw [← Int.natCast_mul]; omega,
        show ((y : Int) * (stride : Int) + (x : Int) + -1).toNat = y * stride + x - 1 by rw [← Int.natCast_mul]; omega, show ((y : Int) * (stride : Int) + (x : Int)).toNat = y * stride + x by rw [← Int.natCast_mul]; omega]
  have back : ∀ q, q < 2 ^ 32 → restAt pixels stride w i = subtract (lessGreen (pixels (y * stride + x))) q → Vp8l.prediction w 7 done = colorOf q →
      Vp8l.add (colorOf (restAt pixels stride w i)) (Vp8l.prediction w 7 done) = colorOf (plainAt pixels stride w i) ∧ restAt pixels stride w i < 2 ^ 32 := fun q hq a b => by
    rw [a, b, here]; exact subtract_back (green_back (words _)).2 hq
  by_cases hx0 : x = 0 <;> by_cases hy0 : y = 0
  · refine back 4278190080 (by decide) (by rw [rest, if_pos ⟨hx0, hy0⟩]) ?_
    have : i = 0 := by rw [is, hx0, hy0]; omega
    unfold Vp8l.prediction; rw [size, this]; rfl
  · obtain ⟨more, above⟩ := up (by omega)
    refine back _ (light (i - w)) (by rw [rest, if_neg (fun h => hy0 h.2), if_neg hy0, if_pos hx0, above]) ?_
    unfold Vp8l.prediction
    rw [size]
    simp only [show i ≠ 0 by omega, show ¬ i < w by omega, show i % w = 0 by omega, if_true, if_false]
    exact same _ (by omega)
  · have : i = x := by rw [is, hy0]; omega
    refine back _ (light (i - 1)) (by rw [rest, if_neg (fun h => hx0 h.1), if_pos hy0, left (by omega)]) ?_
    unfold Vp8l.prediction
    rw [size]
    simp only [show i ≠ 0 by omega, show i < w by omega, if_true, if_false]
    exact same _ (by omega)
  · obtain ⟨more, above⟩ := up (by omega)
    have mean := mean_color (light (i - 1)) (light (i - w))
    refine back _ mean.2 (by rw [rest, if_neg (fun h => hx0 h.1), if_neg hy0, if_neg hx0, left (by omega), above]) ?_
    unfold Vp8l.prediction
    rw [size]
    simp only [show i ≠ 0 by omega, show ¬ i < w by omega, show i % w ≠ 0 by omega, if_false, Vp8l.predict]
    rw [same _ (by omega), same _ (by omega), mean.1]

theorem push_at {done : Array Color} {c : Color} {n j : Nat} (size : done.size = n) : (done.push c)[j]! = if j = n then c else done[j]! := by
  subst size
  simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_push]
  split <;> rfl

/-- **The two transforms of the simple way give the pixels back**, if the file has these numbers and the mode 7 for all blocks. -/
theorem undone {pixels : Nat → Nat} {stride w h bits : Nat} {modes : Grid Color} (some : 1 ≤ w) (wide : w ≤ stride) (words : ∀ j, pixels j < 2 ^ 32)
    (mode : ∀ x y, x < w → y < h → (modes.at (x / 2 ^ bits) (y / 2 ^ bits)).g = 7) :
    (Vp8l.undoPredictor bits modes (.make w h fun x y => colorOf (restAt pixels stride w (y * w + x)))).map Vp8l.addGreen = .make w h fun x y => colorOf (pixels (y * stride + x)) := by
  have back : ∀ i, i / w * w + i % w = i := fun i => by rw [Nat.mul_comm]; exact Nat.div_add_mod i w
  let values := (Array.ofFn fun i : Fin (w * h) => colorOf (restAt pixels stride w ((i : Nat) / w * w + i % w)))
  have all := Array.foldl_induction (as := values) (motive := fun k (done : Array Color) => done.size = k ∧ ∀ j < k, done[j]! = colorOf (plainAt pixels stride w j)) (init := #[])
    (f := fun done residual => done.push (Vp8l.add residual (Vp8l.prediction w (modes.at (done.size % w / 2 ^ bits) (done.size / w / 2 ^ bits)).g.toNat done)))
    ⟨rfl, fun j hj => absurd hj (by omega)⟩ (by
      intro i done ⟨size, same⟩
      have inside : (i : Nat) < w * h := by have := i.isLt; simp only [values, Array.size_ofFn] at this; exact this
      have value : values[i] = colorOf (restAt pixels stride w i) := by
        simp only [values, Fin.getElem_fin, Array.getElem_ofFn, back]
      have seven : (modes.at (done.size % w / 2 ^ bits) (done.size / w / 2 ^ bits)).g.toNat = 7 := by
        rw [mode _ _ (Nat.mod_lt _ some) (by rw [size]; exact Nat.div_lt_of_lt_mul inside)]; rfl
      refine ⟨by rw [Array.size_push, size], fun j hj => ?_⟩
      rw [seven, value, (predicted some wide words size same).1, push_at size]
      by_cases e : j = i
      · rw [if_pos e, e]
      · rw [if_neg e]; exact same j (by omega))
  obtain ⟨-, all⟩ := all
  have count : values.size = w * h := Array.size_ofFn
  simp only [Vp8l.undoPredictor, Grid.map, Grid.make, Grid.mk.injEq, true_and]
  apply Array.ext
  · simp only [Array.size_map, Array.size_ofFn]
  · intro i h1 h2
    simp only [Array.size_ofFn] at h2
    simp only [Array.getElem_map, Array.getElem_ofFn]
    rw [show i / w * w + i % w = i from back i]
    refine (congrArg Vp8l.addGreen (all i (by rw [count]; exact h2))).trans ?_
    unfold plainAt
    exact (green_back (words _)).1

end Kotsubu.Spec.Writer.Followed
