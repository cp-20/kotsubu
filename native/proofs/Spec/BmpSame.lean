import Spec.BmpRuns
import Spec.BmpFollowed

/-! # The program in C that follows the BMP reader means the same

The proofs of bmp.c use a program of their own (native/proofs/memory/bitmap.h). BmpFollowed.lean is
a translation of it. Here, it gives the size and the color of BmpPlaces.lean for each pixel, and
by `statement` in BmpRuns.lean those are the ones of the definition.

`Shows` puts the parts together in the way in which the C code does: the layout, the place of a
row or the steps through the runs, and then the palette or the fields. -/

namespace Kotsubu.Spec.Bmp.Same

open Places
open Followed

variable {any : Any} {s : State}

/-- The C program can read the bytes of the file. It doesn't say what is behind the end. -/
def Has (f : File) (data : Nat → Nat) : Prop := ∀ i, i < f.size → data i = (f.get! i).toNat

theorem ne_zero {b : Bool} : ((b.toNat : Nat) : Int) ≠ 0 ↔ b = true := by cases b <;> simp

theorem byte_small (f : File) (i : Nat) : (f.get! i).toNat < 256 := UInt8.toNat_lt _

/-! ## Words and the layout -/

theorem word_is {f : File} {data : Nat → Nat} (has : Has f data) {i n : Nat} (size : n = 2 ∨ n = 3 ∨ n = 4)
    (inside : i + n ≤ f.size) (small : i + 4 ≤ 2 ^ 32) : bitmapSaysWord any s data i n = word f i n := by
  have a := byte_small f i; have b := byte_small f (i + 1); have c := byte_small f (i + 2); have d := byte_small f (i + 3)
  rcases size with rfl | rfl | rfl
  · simp only [word, folded f i _ inside, Except.toOption, Option.getD_some]
    simp only [bitmapSaysWord, Nat.mod_eq_of_lt (show i + 1 < 2 ^ 32 by omega), has i (by omega), has (i + 1) (by omega)]
    simp [List.range, List.range.loop]; omega
  · simp only [word, folded f i _ inside, Except.toOption, Option.getD_some]
    simp only [bitmapSaysWord, Nat.mod_eq_of_lt (show i + 1 < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show i + 2 < 2 ^ 32 by omega),
      has i (by omega), has (i + 1) (by omega), has (i + 2) (by omega)]
    simp [List.range, List.range.loop]; omega
  · simp only [word, folded f i _ inside, Except.toOption, Option.getD_some]
    simp only [bitmapSaysWord, Nat.mod_eq_of_lt (show i + 1 < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show i + 2 < 2 ^ 32 by omega),
      Nat.mod_eq_of_lt (show i + 3 < 2 ^ 32 by omega),
      has i (by omega), has (i + 1) (by omega), has (i + 2) (by omega), has (i + 3) (by omega)]
    simp [List.range, List.range.loop]; omega

theorem word_small (f : File) (i n : Nat) : word f i n < 256 ^ n := by
  unfold word
  induction n generalizing i with
  | zero => simp [little, Except.toOption]
  | succ n ih =>
    have pos : 0 < 256 ^ n := Nat.pow_pos (by decide)
    rw [little]
    cases here : byte f i with
    | error e => simp [Bind.bind, Except.bind, Except.toOption, Nat.pow_succ]; omega
    | ok b =>
      have small : b < 256 := by
        obtain ⟨_, rfl⟩ : i < f.size ∧ (f.get! i).toNat = b := by
          have := (ReadFacts.byte_ok (f := f) (i := i) (next := pure) (x := b)).mp (by rw [here]; rfl)
          exact ⟨this.1, ReadFacts.pure_ok.mp this.2⟩
        exact byte_small f i
      have more := ih (i + 1)
      cases rest : little f (i + 1) n with
      | error e => simp [Bind.bind, Except.bind, Except.toOption, Nat.pow_succ]; omega
      | ok v =>
        rw [rest] at more
        simp only [Except.toOption, Option.getD_some] at more
        simp only [Bind.bind, Except.bind, Except.toOption, Pure.pure, Except.pure, Option.getD_some, Nat.pow_succ]
        omega

/-- The header of the definition in the form of the C program -/
def form (h : Header) : BitmapLayout :=
  ⟨h.start, h.size, h.w, h.h, h.bits, h.compression, h.colors, if h.down then 1 else 0⟩

theorem sizes_are {n : Nat} (kind : [12, 40, 52, 56, 108, 124].contains n = true) :
    n = 12 ∨ n = 40 ∨ n = 52 ∨ n = 56 ∨ n = 108 ∨ n = 124 := by
  simpa using kind

theorem layout_is {f : File} {data : Nat → Nat} (has : Has f data) (first : 26 ≤ f.size)
    (kind : [12, 40, 52, 56, 108, 124].contains (layout f).size = true) (whole : 14 + (layout f).size ≤ f.size) :
    bitmapSaysLayout any s data = form (layout f) := by
  have size : (layout f).size = word f 14 4 := rfl
  rw [size] at kind whole
  have kinds := sizes_are kind
  have one := word_is (any := any) (s := s) has (i := 14) (n := 4) (by decide) (by omega) (by decide)
  have start := word_is (any := any) (s := s) has (i := 10) (n := 4) (by decide) (by omega) (by decide)
  by_cases old : word f 14 4 = 12
  · have w := word_is (any := any) (s := s) has (i := 18) (n := 2) (by decide) (by omega) (by decide)
    have h := word_is (any := any) (s := s) has (i := 20) (n := 2) (by decide) (by omega) (by decide)
    have bits := word_is (any := any) (s := s) has (i := 24) (n := 2) (by decide) (by omega) (by decide)
    have small := word_small f 20 2
    have low : ¬2 ^ 31 ≤ word f 20 2 := by omega
    simp only [bitmapSaysLayout, form, layout, one, start, w, h, bits, old, beq_self_eq_true, ite_true, low, decide_false,
      Bool.false_eq_true, ite_false, Bool.toNat_false, Int.natCast_zero]
  · have long : 54 ≤ f.size := by omega
    have w := word_is (any := any) (s := s) has (i := 18) (n := 4) (by decide) (by omega) (by decide)
    have h := word_is (any := any) (s := s) has (i := 22) (n := 4) (by decide) (by omega) (by decide)
    have bits := word_is (any := any) (s := s) has (i := 28) (n := 2) (by decide) (by omega) (by decide)
    have comp := word_is (any := any) (s := s) has (i := 30) (n := 4) (by decide) (by omega) (by decide)
    have colors := word_is (any := any) (s := s) has (i := 46) (n := 4) (by decide) (by omega) (by decide)
    have small := word_small f 22 4
    have other : (word f 14 4 == 12) = false := by simp [old]
    simp only [bitmapSaysLayout, form, layout, one, start, w, h, bits, comp, colors, old, other, Bool.false_eq_true, ite_false]
    by_cases down : 2 ^ 31 ≤ word f 22 4
    · have flip : (0 + (2 ^ 32 - word f 22 4)) % 2 ^ 32 = 2 ^ 32 - word f 22 4 := by omega
      simp only [down, flip, decide_true, ite_true, Bool.toNat_true]
      rfl
    · simp only [down, decide_false, Bool.false_eq_true, ite_false, Bool.toNat_false]
      rfl

/-! ## What an accepted file has -/

structure Fine (f : File) (h : Header) : Prop where
  first : 26 ≤ f.size
  kind : h.size = 12 ∨ h.size = 40 ∨ h.size = 52 ∨ h.size = 56 ∨ h.size = 108 ∨ h.size = 124
  whole : 14 + h.size ≤ f.size
  wide : 0 < h.w ∧ h.w ≤ 8192
  high : 0 < h.h ∧ h.h ≤ 8192
  area : h.w * h.h ≤ 4194304
  bits : h.depths.contains h.bits = true
  up : h.down = false ∨ h.compression ≠ 1 ∧ h.compression ≠ 2
  fit : colorsFit f h = true

theorem fine {f : File} {h : Header} (ok : accepts f h = true) : Fine f h := by
  simp only [accepts, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨first, kind⟩, whole⟩, w⟩, h'⟩, w'⟩, h''⟩, area⟩, bits⟩, up⟩, fit⟩ := ok
  exact ⟨first, sizes_are kind, whole, ⟨w, w'⟩, ⟨h', h''⟩, area, bits, up, fit⟩

theorem Fine.depth {f : File} {h : Header} (ok : Fine f h) :
    (h.compression = 0 ∧ (h.bits = 1 ∨ h.bits = 4 ∨ h.bits = 8 ∨ h.bits = 24 ∨ (h.size ≠ 12 ∧ (h.bits = 16 ∨ h.bits = 32)))) ∨
    (h.compression = 1 ∧ h.bits = 8) ∨ (h.compression = 2 ∧ h.bits = 4) ∨
    ((h.compression = 3 ∨ h.compression = 6) ∧ (h.bits = 16 ∨ h.bits = 32)) := by
  have d := ok.bits
  unfold Header.depths at d
  split at d
  · split at d <;> simp at d <;> omega
  all_goals (simp at d <;> omega)

theorem depth_is {f : File} {h : Header} (ok : Fine f h) : bitmapSaysDepth any s (form h) ≠ 0 := by
  have d := ok.depth
  have up := ok.up
  rcases d with ⟨c, d⟩ | ⟨c, d⟩ | ⟨c, d⟩ | ⟨c, d⟩
  · simp only [bitmapSaysDepth, form, c, beq_self_eq_true, ite_true, ne_zero, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
    omega
  · have : h.down = false := by simpa [c] using up
    simp [bitmapSaysDepth, form, c, d, this]
  · have : h.down = false := by simpa [c] using up
    simp [bitmapSaysDepth, form, c, d, this]
  · rcases c with c | c <;> rcases d with d | d <;> simp [bitmapSaysDepth, form, c, d]

/-! ## The palette -/

theorem entry_is (h : Header) : bitmapSaysEntry any s (form h) = entry h := by
  simp [bitmapSaysEntry, form, entry]

theorem entries_is {f : File} {h : Header} (ok : Fine f h) (start : h.start < 2 ^ 32) (small : h.bits ≤ 8) :
    bitmapSaysEntries any s (form h) = entries h := by
  have all : (if h.bits = 1 then 2 else if h.bits = 4 then 16 else 256) = 2 ^ h.bits := by
    have : h.bits = 1 ∨ h.bits = 4 ∨ h.bits = 8 := by have := ok.depth; omega
    rcases this with d | d | d <;> simp [d]
  have kind := ok.kind
  have offset : (14 + h.size) % 2 ^ 32 = 14 + h.size := by omega
  have room : (if h.start < 14 + h.size then 0 else (h.start + (2 ^ 32 - (14 + h.size))) % 2 ^ 32 / entry h) =
      (h.start - (14 + h.size)) / entry h := by
    split
    · rw [Nat.sub_eq_zero_of_le (by omega), Nat.zero_div]
    · congr 1; omega
  simp only [bitmapSaysEntries, entry_is]
  simp only [form, all, offset, decide_eq_true_eq, room, entries, Bool.or_eq_true, beq_iff_eq]
  generalize (h.start - (14 + h.size)) / entry h = r
  generalize 2 ^ h.bits = a
  by_cases none : h.colors = 0
  · simp only [none, true_or, ite_true]; split <;> omega
  · by_cases many : h.colors > a
    · simp only [none, many, false_or, ite_true, ite_false]; split <;> omega
    · simp only [none, many, false_or, ite_false]; split <;> omega

/-- A color in one number, as the C code stores it -/
def pack (c : Color) : Nat := c.b.toNat + 256 * c.g.toNat + 65536 * c.r.toNat + 16777216 * c.a.toNat

theorem color_is {f : File} {h : Header} {data : Nat → Nat} (has : Has f data) (limit : f.size ≤ 8388608) (ok : Fine f h)
    (start : h.start < 2 ^ 32) (small : h.bits ≤ 8) (i : Nat) :
    bitmapSaysColor any s (form h) data i = pack (palette f h i) := by
  have fit := ok.fit
  simp only [colorsFit, small, ite_true, Bool.and_eq_true, decide_eq_true_eq] at fit
  simp only [bitmapSaysColor, entries_is ok start small, entry_is, palette, decide_eq_true_eq]
  by_cases inside : i < entries h
  · have kind := ok.kind
    have before : i * entry h + entry h ≤ entries h * entry h := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ inside
    have three : 3 ≤ entry h := by unfold entry; split <;> omega
    have place : (((14 + (form h).size) % 2 ^ 32) + (i * entry h) % 2 ^ 32) % 2 ^ 32 = 14 + h.size + i * entry h := by
      change (((14 + h.size) % 2 ^ 32) + _) % _ = _
      omega
    rw [ite_eq_left inside, ite_eq_left inside, place, word_is has (by decide) (by omega) (by omega)]
    simp only [word, folded f _ _ (show 14 + h.size + i * entry h + 3 ≤ f.size by omega), Except.toOption, Option.getD_some, pack]
    have a := byte_small f (14 + h.size + i * entry h); have b := byte_small f (14 + h.size + i * entry h + 1)
    have c := byte_small f (14 + h.size + i * entry h + 2)
    simp [List.range, List.range.loop]; omega
  · rw [ite_eq_right inside, ite_eq_right inside]; rfl

/-! ## The masks -/

theorem alpha_is (h : Header) : (bitmapSaysAlpha any s (form h) != 0) = alphaMask h := by
  rw [Bool.eq_iff_iff, bne_iff_ne]
  rw [bitmapSaysAlpha, ne_zero]
  simp [form, alphaMask]

theorem most_is {n : Nat} (few : n ≤ 32) : bitmapSaysMost any s n = 2 ^ n - 1 := by
  have pos : 0 < 2 ^ n := Nat.pow_pos (by decide)
  have small : 2 ^ n ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) few
  simp only [bitmapSaysMost, Nat.one_shiftLeft]
  omega

/-- The bits of a mask are where the definition finds them. -/
def Masks (mask : Nat) (c : Channel) : Prop := c.low + c.bits ≤ 32 ∧ mask = (2 ^ c.bits - 1) * 2 ^ c.low

theorem single_is {mask : Nat} {c : Channel} (shape : Masks mask c) : bitmapSaysSingle any s mask ≠ 0 := by
  obtain ⟨inside, rfl⟩ := shape
  have all : ∀ low, low < 33 → ∀ n, n < 33 → low + n ≤ 32 →
      ((2 ^ n - 1) * 2 ^ low &&& (((2 ^ n - 1) * 2 ^ low + ((2 ^ n - 1) * 2 ^ low &&& ((0 + (2 ^ 32 - (2 ^ n - 1) * 2 ^ low)) % 2 ^ 32))) % 2 ^ 32)) = 0 := by
    decide
  rw [bitmapSaysSingle, all c.low (by omega) c.bits (by omega) inside]
  decide

/-- A mask that is there, before it is cut to the size of a pixel -/
theorem raw_mask {f : File} {h : Header} {data : Nat → Nat} (has : Has f data) (packed : h.compression ≠ 0)
    (bits : h.bits = 16 ∨ h.bits = 32) {k : Nat} (few : k < 4) (present : k ≠ 3 ∨ alphaMask h = true) (inside : 54 + 4 * k + 4 ≤ f.size) :
    bitmapSaysMask any s (form h) data k = word f (54 + 4 * k) 4 % 2 ^ h.bits := by
  have small := word_small f (54 + 4 * k) 4
  have place : (54 + (4 * k) % 2 ^ 32) % 2 ^ 32 = 54 + 4 * k := by omega
  have no : ¬((form h).compression == 0) = true := by simpa [form] using packed
  have there : ¬((k == 3) && !(bitmapSaysAlpha any s (form h) != 0)) = true := by
    rw [alpha_is]; rcases present with p | p <;> simp [p]
  rw [bitmapSaysMask, ite_eq_right no, ite_eq_right there, place, word_is has (by decide) inside (by omega)]
  rcases bits with d | d
  · simp [form, d]
  · rw [show ((form h).depth == 16) = false by simp [form, d], d]
    simp only [Bool.false_eq_true, ite_false]
    omega

/-- The rule about masks, for the bits as Places finds them -/
theorem contiguous_masks {f : File} {h : Header} {k : Nat} (bits : h.bits = 16 ∨ h.bits = 32) (packed : h.compression ≠ 0)
    (present : k ≠ 3 ∨ alphaMask h = true) (one : contiguous f h k = true) :
    Masks (word f (54 + 4 * k) 4 % 2 ^ h.bits) (field f h k) := by
  have small : word f (54 + 4 * k) 4 % 2 ^ h.bits < 2 ^ 32 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide))) (Nat.pow_le_pow_right (by decide) (by omega))
  have active : ¬(k = 3 ∧ (!alphaMask h) = true) := by rcases present with p | p <;> simp [p]
  refine mask_shape small ?_
  rw [field, ite_eq_right packed, ite_eq_right active]
  simp only [contiguous, decide_eq_true_eq] at one
  simp only [channel, ReadFacts.rule_ok, decide_eq_true_eq, ReadFacts.pure_ok]
  exact ⟨one, rfl⟩

theorem mask_is {f : File} {h : Header} {data : Nat → Nat} (has : Has f data) (ok : Fine f h) (large : ¬h.bits ≤ 8) {k : Nat} (few : k < 4) :
    Masks (bitmapSaysMask any s (form h) data k) (field f h k) := by
  have fit := ok.fit
  have depth := ok.depth
  simp only [colorsFit, large, ite_false] at fit
  by_cases usual : h.compression = 0
  · have d : h.bits = 16 ∨ h.bits = 24 ∨ h.bits = 32 := by omega
    have c : ((form h).compression == 0) = true := by simp [form, usual]
    rw [bitmapSaysMask, ite_eq_left c, field, ite_eq_left usual]
    have four : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases d with d | d | d <;> rcases four with rfl | rfl | rfl | rfl <;> simp [form, d, Masks]
  · have d : h.bits = 16 ∨ h.bits = 32 := by omega
    rw [ite_eq_right usual] at fit
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil, Bool.or_eq_true, Bool.not_eq_true'] at fit
    obtain ⟨⟨room, ⟨r, _⟩, ⟨g, _⟩, ⟨b, _⟩, _⟩, a⟩ := fit
    by_cases present : k ≠ 3 ∨ alphaMask h = true
    · rw [raw_mask has usual d few present (by
        rcases present with p | p
        · split at room <;> omega
        · rw [ite_eq_left p] at room; omega)]
      refine contiguous_masks d usual present ?_
      have four : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases four with rfl | rfl | rfl | rfl
      · exact r
      · exact g
      · exact b
      · have : alphaMask h = true := by simpa using present
        simpa [this] using a
    · have three : k = 3 := by omega
      have none : alphaMask h = false := by simpa [three] using present
      have no : ¬((form h).compression == 0) = true := by simpa [form] using usual
      have absent : ((k == 3) && !(bitmapSaysAlpha any s (form h) != 0)) = true := by rw [alpha_is]; simp [three, none]
      rw [bitmapSaysMask, ite_eq_right no, ite_eq_left absent, field, ite_eq_right usual, ite_eq_left (by simp [three, none])]
      simp [Masks]

/-- The C program accepts at least all of the files that Places does. -/
theorem accepts_is {f : File} {data : Nat → Nat} (has : Has f data) (limit : f.size ≤ 8388608) (ok : Fine f (layout f)) :
    bitmapSaysAccepts any s data f.size ≠ 0 := by
  have kind := ok.kind
  have one := word_is (any := any) (s := s) has (i := 14) (n := 4) (by decide) (by have := ok.first; omega) (by decide)
  have size : (layout f).size = word f 14 4 := rfl
  have readable : bitmapSaysReadable any s data f.size ≠ 0 := by
    have first := ok.first; have whole := ok.whole
    rw [size] at kind whole
    simp only [bitmapSaysReadable, one, decide_eq_true_eq, Nat.not_lt.mpr first, ite_false, ne_zero, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
    omega
  have start : (layout f).start < 2 ^ 32 := word_small f 10 4
  have colors : bitmapSaysColorsFit any s (form (layout f)) data f.size ≠ 0 := by
    have fit := ok.fit
    by_cases small : (layout f).bits ≤ 8
    · have small' : (form (layout f)).depth ≤ 8 := small
      simp only [colorsFit, small, ite_true, Bool.and_eq_true, decide_eq_true_eq] at fit
      simp only [bitmapSaysColorsFit, small', decide_true, ite_true, entries_is ok start small, entry_is, ne_zero, Bool.and_eq_true, decide_eq_true_eq]
      change _ ∧ (((14 + (layout f).size) % 2 ^ 32) + _) % 2 ^ 32 ≤ _
      omega
    · have large : ¬(form (layout f)).depth ≤ 8 := small
      have shape (k : Nat) (few : k < 4) := mask_is (any := any) (s := s) has ok small few
      simp only [colorsFit, small, ite_false] at fit
      simp only [bitmapSaysColorsFit, large, decide_false, Bool.false_eq_true, ite_false]
      by_cases usual : (layout f).compression = 0
      · rw [ite_eq_left (by simp [form, usual])]; decide
      · rw [ite_eq_right usual] at fit
        rw [ite_eq_right (by simp [form, usual])]
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil] at fit
        obtain ⟨⟨room, ⟨_, r⟩, ⟨_, g⟩, ⟨_, b⟩, _⟩, _⟩ := fit
        have some {k : Nat} (few : k < 4) (pos : 0 < (field f (layout f) k).bits) :
            bitmapSaysMask any s (form (layout f)) data k ≠ 0 := by
          rw [(shape k few).2]
          have := Nat.one_lt_two_pow (Nat.ne_of_gt pos)
          exact Nat.mul_ne_zero (by omega) (Nat.ne_of_gt (Nat.pow_pos (by decide)))
        simp only [ne_zero, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
        refine ⟨⟨⟨⟨⟨⟨⟨?_, some (by decide) r⟩, some (by decide) g⟩, some (by decide) b⟩, single_is (shape 0 (by decide))⟩,
          single_is (shape 1 (by decide))⟩, single_is (shape 2 (by decide))⟩, single_is (shape 3 (by decide))⟩
        have := alpha_is (any := any) (s := s) (layout f)
        by_cases more : alphaMask (layout f) = true
        · rw [ite_eq_left more] at room
          rw [ite_eq_left (by rw [← bne_iff_ne, this]; exact more)]; omega
        · rw [ite_eq_right more] at room
          rw [ite_eq_right (by rw [← bne_iff_ne, this]; exact more)]; omega
  have area := ok.area; have w := ok.wide; have h := ok.high
  rw [bitmapSaysAccepts, ite_eq_right (by simpa using readable)]
  rw [layout_is has ok.first (by rcases kind with k | k | k | k | k | k <;> simp [k]) ok.whole]
  simp only [ne_zero, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
  refine ⟨⟨⟨⟨⟨⟨w.1, w.2⟩, h.1⟩, h.2⟩, ?_⟩, depth_is ok⟩, colors⟩
  change ((layout f).w * (layout f).h) % 2 ^ 32 ≤ _
  omega

/-! ## The levels -/

theorem level_is {low n v : Nat} (few : n ≤ 32) :
    bitmapSaysLevel any s (bitmapSaysField any s low n) v = (level ⟨low, n⟩ v).toNat := by
  rw [← shifted_level]
  by_cases none : n = 0
  · subst none; simp [bitmapSaysField, bitmapSaysLevel, shifted, expand]
  have fields : bitmapSaysField any s low n =
      ⟨2 ^ n - 1, (2 ^ (expand n).1 - 1) / 2, 255 * (expand n).2, low, (expand n).1⟩ := by
    by_cases short : n < 8
    · have : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
      have e : expand (m + 8) = (m + 8, 1) := rfl
      simp only [bitmapSaysField, show ¬m + 8 = 3 by omega, show ¬m + 8 = 6 by omega, show ¬m + 8 = 5 by omega, show ¬m + 8 = 7 by omega,
        show ¬m + 8 < 8 by omega, show ¬m + 8 = 1 by omega, show ¬m + 8 = 2 by omega, show ¬m + 8 = 4 by omega, show ¬m + 8 = 0 by omega,
        beq_iff_eq, Bool.or_eq_true, or_false, ite_false, decide_false, Bool.false_eq_true, most_is few, e]
  obtain ⟨wide, times, product⟩ := expanded n (Nat.pos_of_ne_zero none)
  have bound : (expand n).1 ≤ 32 := by
    by_cases short : n < 8
    · have : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
      exact few
  rw [fields]
  simp only [bitmapSaysLevel, shifted, none, ite_false, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]
  have inside := Nat.mod_lt (v / 2 ^ low) (Nat.pow_pos (n := n) (show 0 < 2 by decide))
  have most : 2 ^ (expand n).1 ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) bound
  have value : v / 2 ^ low % 2 ^ n * (255 * (expand n).2) ≤ 255 * (2 ^ (expand n).1 - 1) := by
    rw [product, Nat.mul_comm 255 (expand n).2, ← Nat.mul_assoc, Nat.mul_comm 255 _]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  generalize v / 2 ^ low % 2 ^ n * (255 * (expand n).2) = a at value ⊢
  have more : (a + (2 ^ (expand n).1 - 1) / 2) / 2 ^ (expand n).1 < 256 :=
    Nat.div_lt_of_lt_mul (by omega)
  have last : (a + (2 ^ (expand n).1 - 1) / 2 + (a + (2 ^ (expand n).1 - 1) / 2) / 2 ^ (expand n).1 + 1) / 2 ^ (expand n).1 < 2 ^ 32 := by
    refine Nat.lt_of_le_of_lt (Nat.div_le_div_left (show 2 ^ 8 ≤ 2 ^ (expand n).1 by omega) (by decide)) ?_
    omega
  generalize 2 ^ (expand n).1 = p at *
  rw [Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show a + (p - 1) / 2 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show a + (p - 1) / 2 + (a + (p - 1) / 2) / p < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show a + (p - 1) / 2 + (a + (p - 1) / 2) / p + 1 < 2 ^ 64 by omega), Nat.mod_eq_of_lt last]

end Kotsubu.Spec.Bmp.Same
