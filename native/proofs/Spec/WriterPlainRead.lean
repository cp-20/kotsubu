import Spec.WriterPlainHead
import Spec.WriterSent

/-! # Reading what the simple way has written gives the same pixels

The last step puts all parts together. `reads_back` is about a file with the head and the pixels, and `lossless` about a call of
vp8l_write_plain() with a plan of vp8l_plan_plain() for the same pixels. -/

namespace Kotsubu.Spec.Writer.Followed

open Vp8l (Code Coding Decoded Group readCode readBits readPixels readImage)

/-- The picture of these pixels: w columns and h rows, which begin `stride` words behind each other -/
def pictureOf (pixels : Nat → Nat) (stride w h : Nat) : Picture := .make w h fun x y => colorOf (pixels (y * stride + x))

/-- A code with a single symbol whose number is 0: four bits -/
theorem zero_read {f : File} {i n stop p size : Nat} {v : Nat → Bool} (file : InFile f i n stop v) (h : Holds v p 4 1) (low : n ≤ p) (high : p + 4 ≤ stop) (some : 1 ≤ size) :
    Reads f size (i + (p - n)) (.symbol 0) (i + (p + 4 - n)) := by
  have a := h.split (c := 1) (d := 3)
  have d := a.2.split (c := 1) (d := 2)
  have g := d.2.split (c := 1) (d := 1)
  have r1 := file.number a.1 (by omega) (by omega) (by decide)
  have r2 := file.number d.1 (by omega) (by omega) (by decide)
  have r3 := file.number g.1 (by omega) (by omega) (by decide)
  have r4 := file.number g.2 (by omega) (by omega) (by decide)
  have := simple_read (f := f) (i := i + (p - n)) (m := 0) (wide := 0) (first := 0) (second := 0) (size := size) (code := .symbol 0) (by decide) r1
    (by rw [show i + (p - n) + 1 = i + (p + 1 - n) by omega]; exact r2) (by rw [show i + (p - n) + 1 + 1 = i + (p + 1 + 1 - n) by omega]; exact r3)
    (by rw [show i + (p - n) + 1 + 1 + 1 = i + (p + 1 + 1 + 1 - n) by omega]; exact r4) (fun h => absurd h (by decide)) (by omega) (fun h => absurd h (by decide)) (by rw [if_neg (by decide)]; exact WriteAnyCode.one_code (by omega))
  rw [show i + (p - n) + 3 + (1 + 7 * 0) + 8 * 0 = i + (p + 4 - n) by omega] at this; exact this

/-- The code of the predictors: a single symbol, 7 -/
theorem seven_read {f : File} {i n stop p : Nat} {v : Nat → Bool} (file : InFile f i n stop v) (h : Holds v p 11 61) (low : n ≤ p) (high : p + 11 ≤ stop) :
    Reads f 280 (i + (p - n)) (.symbol 7) (i + (p + 11 - n)) := by
  have a := h.split (c := 1) (d := 10)
  have d := a.2.split (c := 1) (d := 9)
  have g := d.2.split (c := 1) (d := 8)
  have r1 := file.number a.1 (by omega) (by omega) (by decide)
  have r2 := file.number d.1 (by omega) (by omega) (by decide)
  have r3 := file.number g.1 (by omega) (by omega) (by decide)
  have r4 := file.number g.2 (by omega) (by omega) (by decide)
  have := simple_read (f := f) (i := i + (p - n)) (m := 0) (wide := 1) (first := 7) (second := 0) (size := 280) (code := .symbol 7) (by decide) r1
    (by rw [show i + (p - n) + 1 = i + (p + 1 - n) by omega]; exact r2) (by rw [show i + (p - n) + 1 + 1 = i + (p + 1 + 1 - n) by omega]; exact r3)
    (by rw [show i + (p - n) + 1 + 1 + 1 = i + (p + 1 + 1 + 1 - n) by omega]; exact r4) (fun h => absurd h (by decide)) (by decide) (fun h => absurd h (by decide)) (by rw [if_neg (by decide)]; exact WriteAnyCode.one_code (by decide))
  rw [show i + (p - n) + 3 + (1 + 7 * 1) + 8 * 0 = i + (p + 11 - n) by omega] at this; exact this

/-- An image whose codes all have a single symbol takes no bits. -/
theorem same_everywhere (f : File) (i w h : Nat) {g : Group} {a b c d : Nat} (green : g.green = .symbol a) (red : g.red = .symbol b) (blue : g.blue = .symbol c) (alpha : g.alpha = .symbol d) (small : a < 256) :
    ∃ p : Grid Color, readPixels { w, h, cacheBits := 0, group := fun _ _ => g } f i = .ok (p, i) ∧ p.w = w ∧ p.h = h ∧ ∀ (k : Nat) (hk : k < p.values.size), p.values[k].g = a.toUInt8 := by
  let e : Coding := { w, h, cacheBits := 0, group := fun _ _ => g }
  have all : ∀ steps k (r : Decoded), k + steps = w * h → r.pixels.size = k → (∀ j < k, (r.pixels[j]!).g = a.toUInt8) →
      ∃ r' : Decoded, Vp8l.readRest e steps r f i = .ok (r', i) ∧ ∀ j < w * h, (r'.pixels[j]!).g = a.toUInt8 := by
    intro steps
    induction steps with
    | zero => intro k r s _ same; obtain rfl : k = w * h := by omega
              exact ⟨r, rfl, same⟩
    | succ steps ih =>
      intro k r s size same
      have go : r.pixels.size < e.w * e.h := by rw [size]; show k < w * h; omega
      obtain ⟨r', reads, same'⟩ := ih (k + 1) (r.push e ⟨b.toUInt8, a.toUInt8, c.toUInt8, d.toUInt8⟩) (by omega) (by show (r.pixels.push _).size = k + 1; rw [Array.size_push, size]) (fun j hj => by
        show ((r.pixels.push _)[j]!).g = _
        rw [push_at size]
        by_cases s : j = k
        · rw [if_pos s]
        · rw [if_neg s]; exact same j (by omega))
      refine ⟨r', ?_, same'⟩
      have one : Vp8l.readNext e r f i = .ok (r.push e ⟨b.toUInt8, a.toUInt8, c.toUInt8, d.toUInt8⟩, i) := by
        simp only [Vp8l.readNext, e, green, red, blue, alpha, Code.read, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, small, if_true]
      simp only [Vp8l.readRest, go, if_true, bind, ReaderT.bind, StateT.bind, Except.bind, one]
      exact reads
  obtain ⟨r, reads, same⟩ := all (w * h) 0 ⟨#[], .replicate (Vp8l.cacheSize 0) ⟨0, 0, 0, 0⟩⟩ (by omega) rfl (fun j hj => absurd hj (Nat.not_lt_zero j))
  refine ⟨.make w h fun x y => r.pixels[y * w + x]!, ?_, rfl, rfl, fun k hk => ?_⟩
  · simp only [readPixels, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure]
    rw [show Vp8l.readRest e (w * h) _ f i = _ from reads]
  · simp only [Grid.make, Array.size_ofFn] at hk ⊢
    simp only [Array.getElem_ofFn]
    rw [show k / w * w + k % w = k by rw [Nat.mul_comm]; exact Nat.div_add_mod k w]
    exact same k hk

theorem at_inside {p : Grid Color} {value : UInt8} (all : ∀ (k : Nat) (hk : k < p.values.size), p.values[k].g = value) {x y : Nat} (hx : x < p.w) (hy : y < p.h) : (p.at x y).g = value := by
  have inside : y * p.w + x < p.values.size := by
    rw [p.size, Nat.mul_comm p.w]
    have : (y + 1) * p.w ≤ p.h * p.w := Nat.mul_le_mul_right _ hy
    rw [Nat.succ_mul] at this; omega
  simp only [Grid.at, Grid.get?, hx, hy, and_self, if_true, Array.getElem?_eq_getElem inside, Option.getD_some]
  exact all _ inside

theorem round_up {w x bits : Nat} (h : x < w) : x / 2 ^ bits < Vp8l.divRoundUp w (2 ^ bits) := by
  unfold Vp8l.divRoundUp
  have some := Nat.two_pow_pos bits
  rw [Nat.div_lt_iff_lt_mul some]
  have a := Nat.div_add_mod (w + 2 ^ bits - 1) (2 ^ bits)
  have b := Nat.mod_lt (w + 2 ^ bits - 1) some
  rw [Nat.mul_comm] at a
  omega

/-! ## Steps of the reader -/

theorem no_cache {f : File} {i : Nat} (zero : lowBits f i 1 = .ok 0) : Vp8l.readCacheInfo f i = .ok (0, i + 1) := by
  simp only [Vp8l.readCacheInfo, readBits, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, zero, if_true]

theorem no_groups {f : File} {i w h : Nat} (zero : lowBits f i 1 = .ok 0) : Vp8l.readMetaPrefix w h f i = .ok (none, i + 1) := by
  simp only [Vp8l.readMetaPrefix, readBits, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, zero, if_true]

theorem five_codes {f : File} {i0 i1 i2 i3 i4 i5 : Nat} {g : Group} (h0 : Reads f 280 i0 g.green i1) (h1 : Reads f 256 i1 g.red i2) (h2 : Reads f 256 i2 g.blue i3) (h3 : Reads f 256 i3 g.alpha i4)
    (h4 : Reads f 40 i4 g.distance i5) : Vp8l.readGroup 0 f i0 = .ok (g, i5) ∧ Vp8l.strictGroup f 0 i0 = .ok i5 := by
  replace h0 : Reads f (256 + 24 + Vp8l.cacheSize 0) i0 g.green i1 := h0
  constructor
  · simp only [Vp8l.readGroup, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, h0.reads, h1.reads, h2.reads, h3.reads, h4.reads]
  · simp only [Vp8l.strictGroup, List.foldlM_cons, List.foldlM_nil, bind, Except.bind, pure, Except.pure, h0.strict, h1.strict, h2.strict, h3.strict, h4.strict]

theorem next_transform {f : File} {h steps w i type next inner w' stop : Nat} {used : List Nat} {t : Vp8l.Transform} {rest : List Vp8l.Transform} (one : lowBits f i 1 = .ok 1) (kind : lowBits f (i + 1) 2 = .ok type)
    (new : used.contains type = false) (this : Vp8l.readTransform w h type f (i + 1 + 2) = .ok ((t, inner), next)) (more : Vp8l.readTransforms h steps (type :: used) inner f next = .ok ((rest, w'), stop)) :
    Vp8l.readTransforms h (steps + 1) used w f i = .ok ((t :: rest, w'), stop) := by
  simp only [Vp8l.readTransforms, readBits, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, one, kind, new, rule, Bool.not_false, lifted, this, more, if_true, if_false,
    show ((1 : Nat) = 0) = False by simp]

theorem no_transform {f : File} {h steps w i : Nat} {used : List Nat} (zero : lowBits f i 1 = .ok 0) : Vp8l.readTransforms h (steps + 1) used w f i = .ok (([], w), i + 1) := by
  simp only [Vp8l.readTransforms, readBits, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, zero, if_true]

/-- The same steps for the rule about single symbols -/
theorem strict_green {f : File} {h steps w i : Nat} (one : lowBits f i 1 = .ok 1) (kind : lowBits f (i + 1) 2 = .ok 2) (more : Vp8l.strictCodes f h steps w (i + 3) = .ok ()) :
    Vp8l.strictCodes f h (steps + 1) w i = .ok () := by
  have this : Vp8l.readTransform w h 2 f (i + 3) = .ok ((.subtractGreen, w), i + 3) := rfl
  simp only [Vp8l.strictCodes, bind, Except.bind, pure, Except.pure, one_bit one, kind, this, more, if_false, show ((1 : Nat) = 0) = False by simp, show ((2 : Nat) ≠ 2) = False by simp]

theorem strict_predictions {f : File} {h steps w i next inner : Nat} {t : Vp8l.Transform} (one : lowBits f i 1 = .ok 1) (kind : lowBits f (i + 1) 2 = .ok 0) (image : Vp8l.strictEntropyCodedImage f (i + 3 + 3) = .ok ())
    (this : Vp8l.readTransform w h 0 f (i + 3) = .ok ((t, inner), next)) (more : Vp8l.strictCodes f h steps inner next = .ok ()) : Vp8l.strictCodes f h (steps + 1) w i = .ok () := by
  simp only [Vp8l.strictCodes, bind, Except.bind, pure, Except.pure, one_bit one, kind, this, image, more, if_true, if_false, show ((1 : Nat) = 0) = False by simp, show ((0 : Nat) ≠ 2) = True by simp,
    show ((0 : Nat) = 3) = False by simp]

theorem strict_image {f : File} {h steps w i stop : Nat} (zero : lowBits f i 1 = .ok 0) (cache : lowBits f (i + 1) 1 = .ok 0) (meta' : lowBits f (i + 1 + 1) 1 = .ok 0)
    (codes : Vp8l.strictGroup f 0 (i + 1 + 1 + 1) = .ok stop) : Vp8l.strictCodes f h (steps + 1) w i = .ok () := by
  simp only [Vp8l.strictCodes, bind, Except.bind, pure, Except.pure, one_bit zero, no_cache cache, no_groups meta', if_true]
  simp [codes, bind, Except.bind, pure, Except.pure]

open Vp8lPlanPlain (Headed Front mostOf lengths)

/-- **From these bits, the definition of the format reads the same picture.** The reader stops behind the last pixel. -/
theorem reads_back {p : Plain} {pixels : Nat → Nat} {stride w h alpha n stop : Nat} {v v' : Nat → Bool} {place : Nat → Nat} {code : Nat → Code} {f : File} (head : Headed p pixels stride w h alpha n v place code)
    (sizes : 1 ≤ w ∧ w ≤ stride ∧ w ≤ 8192 ∧ 1 ≤ h ∧ h ≤ 8192) (small : alpha ≤ 1) (words : ∀ j, pixels j < 2 ^ 32) (file : InFile f 0 0 stop v') (old : ∀ i < n, v' i = v i)
    (there : ∀ q < h, ∀ y < w, PixelAt p.codes v' (n + allBits (lengths p) pixels stride w q + rowBits (lengths p) pixels stride (q * stride) y) (restOf pixels stride (q * stride) y))
    (end' : stop = n + allBits (lengths p) pixels stride w h) :
    readImage f 0 = .ok (pictureOf pixels stride w h, stop) ∧ Vp8l.strictCodes f h 5 w 40 = .ok () ∧ lowBit f 36 = .ok alpha := by
  obtain ⟨w1, ws, wm, h1, hm⟩ := sizes
  have a := head.first
  have g0 : place 0 ≤ place 1 := head.grows 0 (by omega)
  have g1 : place 1 ≤ place 2 := head.grows 1 (by omega)
  have g2 : place 2 ≤ place 3 := head.grows 2 (by omega)
  have g3 : place 3 ≤ place 4 := head.grows 3 (by omega)
  have up : 80 ≤ place 4 ∧ (∀ c < 4, 80 ≤ place c ∧ place (c + 1) ≤ place 4) := by
    refine ⟨by omega, fun c hc => ?_⟩
    rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl
    · exact ⟨by omega, show place 1 ≤ place 4 by omega⟩
    · exact ⟨by omega, show place 2 ≤ place 4 by omega⟩
    · exact ⟨by omega, show place 3 ≤ place 4 by omega⟩
    · exact ⟨by omega, show place 4 ≤ place 4 by omega⟩
  obtain ⟨dist, n4⟩ := head.distance
  have front := head.front.agree (v' := v') fun i hi => old i (by omega)
  -- The numbers of the head
  have alphaBits := front.hint.split (c := 1) (d := 3)
  have version : alpha / 2 ^ 1 = 0 := by omega
  rw [version] at alphaBits
  have green := front.green.split (c := 1) (d := 2)
  have pred := front.predictor.split (c := 1) (d := 5)
  have pred' := pred.2.split (c := 2) (d := 3)
  have rest := front.rest.split (c := 1) (d := 2)
  have rest' := rest.2.split (c := 1) (d := 1)
  have m1 : lowBits f 0 8 = .ok 47 := file.number front.magic (by omega) (by omega) (by decide)
  have m2 : lowBits f 8 14 = .ok (w - 1) := file.number front.width (by omega) (by omega) (by omega)
  have m3 : lowBits f 22 14 = .ok (h - 1) := file.number front.height (by omega) (by omega) (by omega)
  have m4 : lowBits f 36 1 = .ok (alpha % 2 ^ 1) := file.number alphaBits.1 (by omega) (by omega) (by omega)
  have m5 : lowBits f 37 3 = .ok 0 := file.number alphaBits.2 (by omega) (by omega) (by decide)
  have m6 : lowBits f 40 1 = .ok 1 := file.number green.1 (by omega) (by omega) (by decide)
  have m7 : lowBits f 41 2 = .ok 2 := file.number green.2 (by omega) (by omega) (by decide)
  have m8 : lowBits f 43 1 = .ok 1 := file.number pred.1 (by omega) (by omega) (by decide)
  have m9 : lowBits f 44 2 = .ok 0 := file.number pred'.1 (by omega) (by omega) (by decide)
  have m10 : lowBits f 46 3 = .ok 7 := file.number pred'.2 (by omega) (by omega) (by decide)
  have m11 : lowBits f 49 1 = .ok 0 := file.number front.cache (by omega) (by omega) (by decide)
  have m12 : lowBits f 77 1 = .ok 0 := file.number rest.1 (by omega) (by omega) (by decide)
  have m13 : lowBits f 78 1 = .ok 0 := file.number rest'.1 (by omega) (by omega) (by decide)
  have m14 : lowBits f 79 1 = .ok 0 := file.number rest'.2 (by omega) (by omega) (by decide)
  have c0 : Reads f 280 50 (.symbol 7) 61 := seven_read file front.mean (by omega) (by omega)
  have c1 : Reads f 256 61 (.symbol 0) 65 := zero_read (size := 256) file (front.none 0 (by omega)) (by omega) (by omega) (by decide)
  have c2 : Reads f 256 65 (.symbol 0) 69 := zero_read (size := 256) file (front.none 1 (by omega)) (by omega) (by omega) (by decide)
  have c3 : Reads f 256 69 (.symbol 0) 73 := zero_read (size := 256) file (front.none 2 (by omega)) (by omega) (by omega) (by decide)
  have c4 : Reads f 40 73 (.symbol 0) 77 := zero_read (size := 40) file (front.none 3 (by omega)) (by omega) (by omega) (by decide)
  -- The five codes for the pixels
  have code' : ∀ c < 4, Reads f (mostOf c) (0 + (place c - 0)) (code c) (0 + (place (c + 1) - 0)) := fun c hc => by
    have low := up.2 c hc
    have grow := head.grows c hc
    have := head.reads c hc f (0 + (place c - 0)) fun j j1 j2 => by
      have := file j (by omega) (by omega)
      rw [show 0 + (place c - 0) + (j - place c) = 0 + (j - 0) by omega, this, old j (by omega)]
    rw [show 0 + (place c - 0) + (place (c + 1) - place c) = 0 + (place (c + 1) - 0) by omega] at this; exact this
  have k0 := code' 0 (by omega); have k1 := code' 1 (by omega); have k2 := code' 2 (by omega); have k3 := code' 3 (by omega)
  have k4 := zero_read (size := 40) file (dist.agree old (by omega)) (by omega) (by omega) (by decide)
  simp only [mostOf, show ((1 : Nat) = 0) = False by simp, show ((2 : Nat) = 0) = False by simp, show ((3 : Nat) = 0) = False by simp, if_true, if_false] at k0 k1 k2 k3
  rw [head.first] at k0
  -- The picture of the predictors
  obtain ⟨modes, modes', mw, mh, seven⟩ := same_everywhere f 77 (Vp8l.divRoundUp w (2 ^ 9)) (Vp8l.divRoundUp h (2 ^ 9)) (g := { green := .symbol 7, red := .symbol 0, blue := .symbol 0, alpha := .symbol 0, distance := .symbol 0 })
    rfl rfl rfl rfl (by decide)
  have few : modes.values.all (fun p => p.g < 14) = true := by
    rw [Array.all_eq_true]
    intro i hi
    rw [seven i hi]; decide
  -- The pixels
  have size : startOf (fun c v => p.codes c v >>> 16) pixels stride w n (w * h) = stop := by
    unfold startOf
    rw [Nat.mul_div_cancel_left _ (by omega), Nat.mul_mod_right, end']; rfl
  have main := pixels_read (codes := p.codes) (g := { green := code 0, red := code 1, blue := code 2, alpha := code 3, distance := .symbol 0 }) (h := h) (stride := stride) (pixels := pixels) (n := n) (i := n) (stop := stop) (v := v') (f := f) w1
    (fun j j1 j2 => by have := file j (by omega) j2; rw [show n + (j - n) = 0 + (j - 0) by omega]; exact this)
    (fun k hk => by
      have row : k / w < h := Nat.div_lt_of_lt_mul hk
      exact there (k / w) row (k % w) (Nat.mod_lt _ w1))
    (fun k hk c hc s which => by
      have row : k / w < h := Nat.div_lt_of_lt_mul hk
      have := (head.leads c hc (k / w) row (k % w) (Nat.mod_lt _ w1) s which).2.2
      intro f i bits
      have := this f i bits
      rcases which with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact this) (by rw [size]; exact Nat.le_refl _)
  rw [size] at main
  have undo := undone (h := h) (bits := 9) (modes := modes) w1 ws words fun x y hx hy => at_inside seven (by rw [mw]; exact round_up hx) (by rw [mh]; exact round_up hy)
  have stop' : n ≤ stop := by omega
  have w' : w - 1 + 1 = w := by omega
  have h' : h - 1 + 1 = h := by omega
  simp only [Nat.sub_zero, Nat.zero_add] at k0 k1 k2 k3 k4
  rw [n4.symm] at k4
  rw [show n + (stop - n) = stop by omega] at main
  -- One step of the reader after the other
  obtain ⟨group1, strict1⟩ := five_codes (g := { green := .symbol 7, red := .symbol 0, blue := .symbol 0, alpha := .symbol 0, distance := .symbol 0 }) c0 c1 c2 c3 c4
  obtain ⟨group2, strict2⟩ := five_codes (g := { green := code 0, red := code 1, blue := code 2, alpha := code 3, distance := .symbol 0 }) k0 k1 k2 k3 k4
  have transform : Vp8l.readTransform w h 0 f 46 = .ok ((.predictor 9 modes, w), 77) := by
    simp only [Vp8l.readTransform, Vp8l.readEntropyCodedImage, readBits, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, m10, show (46 : Nat) + 3 = 49 from rfl, no_cache m11,
      show (49 : Nat) + 1 = 50 from rfl, group1, show (7 : Nat) + 2 = 9 from rfl, modes', rule, few, if_true, lifted]
  have transforms : Vp8l.readTransforms h 5 [] w f 40 = .ok (([.subtractGreen, .predictor 9 modes], w), 78) :=
    next_transform (type := 2) (next := 43) (inner := w) m6 m7 rfl rfl (next_transform (type := 0) (next := 77) (inner := w) m8 m9 rfl transform (no_transform m12))
  have image : Vp8l.readSpatiallyCodedImage w h f 78 = .ok (.make w h fun x y => colorOf (restAt pixels stride w (y * w + x)), stop) := by
    simp only [Vp8l.readSpatiallyCodedImage, Vp8l.readGroups, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, no_cache m13, show (78 : Nat) + 1 = 79 from rfl, no_groups m14,
      show (79 : Nat) + 1 = 80 from rfl, group2, main]
  -- The rule for single symbols, for all ten codes
  have picture : Vp8l.strictEntropyCodedImage f 49 = .ok () := by
    simp only [Vp8l.strictEntropyCodedImage, no_cache m11, show (49 : Nat) + 1 = 50 from rfl, strict1, bind, Except.bind, pure, Except.pure]
  have rules : Vp8l.strictCodes f h 5 w 40 = .ok () := strict_green m6 m7 (strict_predictions m8 m9 picture transform (strict_image m12 m13 m14 strict2))
  refine ⟨?_, rules, by rw [one_bit m4]; congr 1; omega⟩
  simp only [readImage, Vp8l.readImageStream, readBits, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, m1, show (0 : Nat) + 8 = 8 from rfl, m2, show (8 : Nat) + 14 = 22 from rfl, m3,
    show (22 : Nat) + 14 = 36 from rfl, m4, show (36 : Nat) + 1 = 37 from rfl, m5, show (37 : Nat) + 3 = 40 from rfl, rule, decide_true, if_true, lifted, w', h', transforms, image]
  exact congrArg (fun p => Except.ok (p, stop)) undo

end Kotsubu.Spec.Writer.Followed
