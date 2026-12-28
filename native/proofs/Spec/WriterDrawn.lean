import Spec.WriterTableWhole

/-! # A reader follows the items of any picture

`Goes` in WriterGoes.lean is for indices with one group of codes. This is the same for all pictures that have items: a new pixel can have
up to four of them, a pixel can come from the cache of colors, and each pixel can belong to another group of codes. `Drawn` says what the
items stand for. `Drawn.image` is what a reader gets from their bits: exactly these pixels. -/

namespace Kotsubu.Spec.Writer.Followed

open Vp8l (Code Coding Decoded Group readNext readRest distanceOf cacheIndex)

/-- A picture and its items -/
structure Drawing where
  w : Nat
  /-- 0 without a cache -/
  cacheBits : Nat
  /-- How many items a new pixel has. The other channels have the same value everywhere. -/
  each : Nat
  /-- The pixels, as a reader has to get them -/
  want : Nat → Color
  /-- Item k of pixel p, if it is a new one -/
  parts : Nat → Nat → Nat
  /-- The group of codes that a pixel belongs to -/
  group : Nat → Nat
  item : Nat → Nat
  /-- The group whose codes an item is written with -/
  of : Nat → Nat

namespace Drawing

/-- Where the cache has the color of pixel p -/
def place (P : Drawing) (p : Nat) : Nat := cacheIndex P.cacheBits (P.want p)

end Drawing

/-- The first i items are the first p pixels. A token begins behind them. -/
inductive Drawn (P : Drawing) : Nat → Nat → Prop
  | start : Drawn P 0 0
  | new {i p : Nat} (before : Drawn P i p) (is : ∀ k < P.each, P.item (i + k) = P.parts p k) (of : ∀ k < P.each, P.of (i + k) = P.group p) : Drawn P (i + P.each) (p + 1)
  | known {i p j : Nat} (before : Drawn P i p) (cache : 0 < P.cacheBits) (is : P.item i = 280 + P.place p) (of : P.of i = P.group p) (early : j < p) (same : P.want j = P.want p)
      (last : ∀ l, j < l → l < p → P.place l ≠ P.place p) : Drawn P (i + 1) (p + 1)
  | copy {i p length code : Nat} (before : Drawn P i p) (long : 1 ≤ length ∧ length ≤ 4096) (far : 1 ≤ code ∧ code ≤ 2 ^ 20)
      (says : ∀ k < countOf length, P.item (i + k) = itemOf length 256 k) (says' : ∀ k < countOf code, P.item (i + countOf length + k) = itemOf code 2072 k)
      (of : ∀ k < countOf length + countOf code, P.of (i + k) = P.group p) (inside : distanceOf P.w code ≤ p) (same : ∀ k < length, P.want (p + k) = P.want (p + k - distanceOf P.w code)) :
      Drawn P (i + countOf length + countOf code) (p + length)

/-- The bits of n items are in the file from here on. Item i has c i bits with the values x i, as its entry in the table of its group says. -/
structure ShownBy (P : Drawing) (f : File) (begin : Nat) (tables : Nat → Nat → Nat) (c : Nat → Nat) (x : Nat → Nat → Bool) (n : Nat) : Prop where
  entry : ∀ i < n, Entry (tables (P.of i) (P.item i)) (c i) (x i)
  bits : ∀ i < n, ∀ j < c i, lowBit f (begin + sumTo c i + j) = .ok (x i j).toNat

/-- The codes of a group in the order of the items: green, red, blue, alpha -/
def channelOf (g : Group) (k : Nat) : Code := if k = 0 then g.green else if k = 1 then g.red else if k = 2 then g.blue else g.alpha

/-- What the tables have to say about the items that are there -/
structure CoversAll (P : Drawing) (tables : Nat → Nat → Nat) (codes : Nat → Group) (n : Nat) : Prop where
  new : ∀ i p, i + P.each ≤ n → (∀ k < P.each, P.item (i + k) = P.parts p k) → (∀ k < P.each, P.of (i + k) = P.group p) →
    ∃ s : Nat → Nat, s 0 < 256 ∧ P.want p = ⟨(s 1).toUInt8, (s 0).toUInt8, (s 2).toUInt8, (s 3).toUInt8⟩ ∧
      (∀ k < P.each, Codeword (tables (P.group p)) (P.parts p k) (channelOf (codes (P.group p)) k) (s k)) ∧ ∀ k, P.each ≤ k → k < 4 → channelOf (codes (P.group p)) k = .symbol (s k)
  known : ∀ i < n, 280 ≤ P.item i → P.item i < 280 + 2 ^ P.cacheBits → Codeword (tables (P.of i)) (P.item i) (codes (P.of i)).green (P.item i)
  length : ∀ i < n, 256 ≤ P.item i → P.item i < 280 → Codeword (tables (P.of i)) (P.item i) (codes (P.of i)).green (P.item i)
  far : ∀ i < n, 2072 ≤ P.item i → P.item i < 2112 → Codeword (tables (P.of i)) (P.item i) (codes (P.of i)).distance (P.item i - 2072)
  raw : ∀ i < n, ∀ y, 1 ≤ y → y < 128 → tables (P.of i) (2112 + y) = entry (rawCode y)

theorem sumTo_after (f : Nat → Nat) (n : Nat) : ∀ m, sumTo f (n + m) = sumTo f n + sumTo (fun j => f (n + j)) m := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih => show sumTo f (n + m) + f (n + m) = sumTo f n + (sumTo (fun j => f (n + j)) m + f (n + m)); rw [ih]; omega

/-- What a decoder has after p pixels: these pixels, and in its cache the last color of each place -/
structure Good (P : Drawing) (d : Decoded) (p : Nat) : Prop where
  size : d.pixels.size = p
  pixels : ∀ j < p, d.pixels[j]! = P.want j
  room : 0 < P.cacheBits → d.cache.size = 2 ^ P.cacheBits
  cache : 0 < P.cacheBits → ∀ j < p, (∀ l, j < l → l < p → P.place l ≠ P.place j) → d.cache[P.place j]! = P.want j

theorem set_at {cache : Array Color} {k j : Nat} {c : Color} (inside : k < cache.size) : (cache.setIfInBounds k c)[j]! = if k = j then c else cache[j]! := by
  simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases e : k = j
  · rw [if_pos e, if_pos e, if_pos inside]; rfl
  · rw [if_neg e, if_neg e]

section
variable {P : Drawing} {E : Coding}

theorem Good.push {d : Decoded} {p : Nat} (good : Good P d p) (bits : E.cacheBits = P.cacheBits) (few : P.cacheBits ≤ 11) : Good P (d.push E (P.want p)) (p + 1) := by
  refine ⟨by show (d.pixels.push _).size = _; rw [Array.size_push, good.size], fun j hj => ?_, fun some => by show (d.cache.setIfInBounds _ _).size = _; rw [Array.size_setIfInBounds]; exact good.room some, fun some j hj last => ?_⟩
  · show (d.pixels.push _)[j]! = _
    rw [push_at good.size]
    by_cases e : j = p
    · rw [if_pos e, e]
    · rw [if_neg e]; exact good.pixels j (by omega)
  · show (d.cache.setIfInBounds (cacheIndex E.cacheBits (P.want p)) (P.want p))[P.place j]! = _
    rw [bits, set_at (by rw [good.room some]; exact Vp8l.Steps.index_small few _)]
    by_cases e : j = p
    · subst e; exact if_pos rfl
    · rw [if_neg (show ¬ cacheIndex P.cacheBits (P.want p) = P.place j from last p (by omega) (by omega))]
      exact good.cache some j (by omega) fun l h1 h2 => last l h1 (by omega)

theorem Good.copy {distance : Nat} (one : 1 ≤ distance) (bits : E.cacheBits = P.cacheBits) (few : P.cacheBits ≤ 11) : ∀ (length : Nat) (d : Decoded) (p : Nat), Good P d p → distance ≤ p →
    (∀ k < length, P.want (p + k) = P.want (p + k - distance)) → Good P (d.copy E distance length) (p + length) := by
  intro length
  induction length with
  | zero => intro d p good _ _; exact good
  | succ length ih =>
    intro d p good inside same
    have color : d.pixels[d.pixels.size - distance]! = P.want p := by
      rw [good.size, good.pixels _ (by omega)]
      have := same 0 (by omega)
      rw [Nat.add_zero] at this; exact this.symm
    show Good P ((d.push E d.pixels[d.pixels.size - distance]!).copy E distance length) (p + (length + 1))
    rw [color, show p + (length + 1) = p + 1 + length by omega]
    exact ih _ _ (good.push bits few) (by omega) fun k hk => by
      have := same (k + 1) (by omega)
      rw [show p + 1 + k = p + (k + 1) by omega]; exact this

variable {f : File} {begin n : Nat} {tables : Nat → Nat → Nat} {c : Nat → Nat} {x : Nat → Nat → Bool} {codes : Nat → Group}

/-- The items of one token, which all belong to the same group -/
theorem ShownBy.part (h : ShownBy P f begin tables c x n) {i m q : Nat} (fits : i + m ≤ n) (of : ∀ k < m, P.of (i + k) = q) :
    Shown f (begin + sumTo c i) (tables q) (fun k => P.item (i + k)) (fun k => c (i + k)) (fun k => x (i + k)) m := by
  refine ⟨fun k hk => ?_, fun k hk j hj => ?_⟩
  · have := h.entry (i + k) (by omega)
    rw [of k hk] at this; exact this
  · have := h.bits (i + k) (by omega) j hj
    rw [sumTo_after c i k, ← Nat.add_assoc] at this; exact this

/-- One channel of a new pixel: an item, or a value that is the same everywhere -/
theorem channel_read {table item c : Nat → Nat} {x : Nat → Nat → Bool} {b each k s : Nat} {code : Code} (shown : Shown f b table item c x each) (word : k < each → Codeword table (item k) code s) (alone : each ≤ k → code = .symbol s) :
    code.read f (b + sumTo c (min k each)) = .ok (s, b + sumTo c (min (k + 1) each)) := by
  by_cases h : k < each
  · rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]; exact shown.reads h (word h)
  · rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega), alone (by omega)]; rfl

/-- **After the items of some tokens, a reader has their pixels.** -/
theorem Drawn.followed {i p h : Nat} (drawn : Drawn P i p) (shown : ShownBy P f begin tables c x n) (covers : CoversAll P tables codes n) (is : E = { w := P.w, h, cacheBits := P.cacheBits, group := fun x y => codes (P.group (y * P.w + x)) })
    (each : 1 ≤ P.each ∧ P.each ≤ 4) (bits : P.cacheBits ≤ 11) (few : i ≤ n) (fits : p ≤ P.w * h) {d : Decoded} (none : Good P d 0) :
    ∃ steps ≤ p, ∃ d' : Decoded, Good P d' p ∧ ∀ rest, readRest E (steps + rest) d f begin = readRest E rest d' f (begin + sumTo c i) := by
  have cacheBits : E.cacheBits = P.cacheBits := by rw [is]
  have width : E.w = P.w := by rw [is]
  have height : E.h = h := by rw [is]
  have groups : ∀ p, E.group (p % E.w) (p / E.w) = codes (P.group p) := fun p => by
    rw [is]; show codes (P.group (p / P.w * P.w + p % P.w)) = _
    rw [Nat.mul_comm, Nat.div_add_mod]
  induction drawn with
  | start => exact ⟨0, Nat.le_refl _, d, none, fun rest => by rw [Nat.zero_add]; rfl⟩
  | @new i p before items of ih =>
    obtain ⟨steps, less, d', good, reads⟩ := ih (by omega) (by omega)
    obtain ⟨s, low, color, words, alone⟩ := covers.new i p few items of
    have part := shown.part few of
    have word : ∀ k, k < P.each → Codeword (tables (P.group p)) (P.item (i + k)) (channelOf (codes (P.group p)) k) (s k) := fun k hk => by rw [items k hk]; exact words k hk
    have r0 := channel_read (k := 0) part (word 0) (fun h => absurd h (by omega))
    have r1 := channel_read (k := 1) part (word 1) (fun h => alone 1 h (by omega))
    have r2 := channel_read (k := 2) part (word 2) (fun h => alone 2 h (by omega))
    have r3 := channel_read (k := 3) part (word 3) (fun h => alone 3 h (by omega))
    rw [show min 0 P.each = 0 by omega, show sumTo (fun k => c (i + k)) 0 = 0 from rfl, Nat.add_zero] at r0
    have stop : begin + sumTo c i + sumTo (fun k => c (i + k)) P.each = begin + sumTo c (i + P.each) := by rw [Nat.add_assoc, ← sumTo_after]
    rw [show min (3 + 1) P.each = P.each by omega, stop] at r3
    simp only [Nat.zero_add, Nat.reduceAdd] at r0 r1 r2
    have r0 : (codes (P.group p)).green.read f (begin + sumTo c i) = _ := r0
    have r1 : (codes (P.group p)).red.read f _ = _ := r1
    have r2 : (codes (P.group p)).blue.read f _ = _ := r2
    have r3 : (codes (P.group p)).alpha.read f _ = _ := r3
    have next : readNext E d' f (begin + sumTo c i) = .ok (d'.push E (P.want p), begin + sumTo c (i + P.each)) := by
      rw [color]
      simp only [readNext, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, good.size, groups, r0, r1, r2, r3, low, if_true]
    refine ⟨steps + 1, by omega, _, good.push cacheBits bits, fun rest => ?_⟩
    have go : d'.pixels.size < E.w * E.h := by rw [good.size, width, height]; omega
    rw [show steps + 1 + rest = steps + (rest + 1) by omega, reads]
    simp only [readRest, go, if_true, bind, ReaderT.bind, StateT.bind, Except.bind, next]
  | @known i p j before cache item of early same last ih =>
    obtain ⟨steps, less, d', good, reads⟩ := ih (by omega) (by omega)
    have small : P.place p < 2 ^ P.cacheBits := Vp8l.Steps.index_small bits _
    have word := covers.known i (by omega) (by omega) (by omega)
    rw [of] at word
    have part := shown.part (i := i) (m := 1) (q := P.group p) few (fun k hk => by rw [show i + k = i by omega]; exact of)
    have first := part.reads (i := 0) (by omega) word
    rw [show sumTo (fun k => c (i + k)) 0 = 0 from rfl, Nat.add_zero, Nat.add_assoc, ← sumTo_after] at first
    have found : d'.cache[P.item i - (256 + 24)]! = P.want p := by
      have place : P.place j = P.place p := by unfold Drawing.place; rw [same]
      rw [item, show 280 + P.place p - (256 + 24) = P.place p by omega, ← place, good.cache cache j early fun l h1 h2 => by rw [place]; exact last l h1 h2, same]
    have next : readNext E d' f (begin + sumTo c i) = .ok (d'.push E (P.want p), begin + sumTo c (i + 1)) := by
      simp only [readNext, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, good.size, groups, first, show ¬ P.item i < 256 by omega, show ¬ P.item i < 256 + 24 by omega, if_false, found]
    refine ⟨steps + 1, by omega, _, good.push cacheBits bits, fun rest => ?_⟩
    have go : d'.pixels.size < E.w * E.h := by rw [good.size, width, height]; omega
    rw [show steps + 1 + rest = steps + (rest + 1) by omega, reads]
    simp only [readRest, go, if_true, bind, ReaderT.bind, StateT.bind, Except.bind, next]
  | @copy i p length code before long far says says' of inside same ih =>
    obtain ⟨steps, less, d', good, reads⟩ := ih (by omega) (by omega)
    obtain ⟨y, rfl⟩ : ∃ y, length = y + 1 := ⟨length - 1, by omega⟩
    obtain ⟨z, rfl⟩ : ∃ z, code = z + 1 := ⟨code - 1, by omega⟩
    have sy : y < 2 ^ 20 := by omega
    have sz : z < 2 ^ 20 := by omega
    have p1 := prefix_length (y := y) (by omega)
    have p2 := prefix_small sz
    have c1 : 1 ≤ countOf (y + 1) := by rw [show countOf (y + 1) = _ from count_is ⟨⟩ ⟨⟩ sy]; omega
    have c2 : 1 ≤ countOf (z + 1) := by rw [show countOf (z + 1) = _ from count_is ⟨⟩ ⟨⟩ sz]; omega
    have h1 : P.item i = 256 + prefixOf y := by have := says 0 (by omega); rw [Nat.add_zero] at this; rw [this]; exact first_is ⟨⟩ ⟨⟩ sy (by decide)
    have h2 : P.item (i + countOf (y + 1)) = 2072 + prefixOf z := by have := says' 0 (by omega); rw [Nat.add_zero] at this; rw [this]; exact first_is ⟨⟩ ⟨⟩ sz (by decide)
    have o1 : P.of i = P.group p := by have := of 0 (by omega); rwa [Nat.add_zero] at this
    have o2 := of (countOf (y + 1)) (by omega)
    have w1 := covers.length i (by omega) (by omega) (by omega)
    have w2 := covers.far (i + countOf (y + 1)) (by omega) (by omega) (by omega)
    have raw := covers.raw i (by omega)
    rw [h1, o1] at w1; rw [h2, o2, show 2072 + prefixOf z - 2072 = prefixOf z by omega] at w2; rw [o1] at raw
    have part := shown.part (i := i) (m := countOf (y + 1) + countOf (z + 1)) (by omega) of
    obtain ⟨r1, r2⟩ := part.number (i := 0) raw sy (by decide) (fun k hk => by show P.item (i + (0 + k)) = _; rw [Nat.zero_add]; exact says k hk) (by omega) w1
    obtain ⟨r3, r4⟩ := part.number (i := countOf (y + 1)) raw sz (by decide) (fun k hk => by show P.item (i + (countOf (y + 1) + k)) = _; rw [← Nat.add_assoc]; exact says' k hk) (by omega) w2
    rw [show sumTo (fun k => c (i + k)) 0 = 0 from rfl, Nat.add_zero] at r1
    simp only [Nat.zero_add] at r1 r2
    have end' : begin + sumTo c i + sumTo (fun k => c (i + k)) (countOf (y + 1) + countOf (z + 1)) = begin + sumTo c (i + countOf (y + 1) + countOf (z + 1)) := by rw [Nat.add_assoc, ← sumTo_after, Nat.add_assoc]
    rw [end'] at r4
    have near : E.group (p % P.w) (p / P.w) = codes (P.group p) := by have := groups p; rwa [width] at this
    have one : 1 ≤ distanceOf P.w (z + 1) := Vp8l.Steps.distance_positive P.w (z + 1) (by omega)
    have next : readNext E d' f (begin + sumTo c i) = .ok (d'.copy E (distanceOf P.w (z + 1)) (y + 1), begin + sumTo c (i + countOf (y + 1) + countOf (z + 1))) := by
      simp only [readNext, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, good.size, groups, r1, show ¬ 256 + prefixOf y < 256 by omega, show 256 + prefixOf y < 256 + 24 by omega, if_true, if_false,
        show 256 + prefixOf y - 256 = prefixOf y by omega, r2, r3, r4, rule, width, height, near, inside, fits, lifted, decide_true]
    refine ⟨steps + 1, by omega, _, Good.copy one cacheBits bits (y + 1) d' p good inside same, fun rest => ?_⟩
    have go : d'.pixels.size < E.w * E.h := by rw [good.size, width, height]; omega
    rw [show steps + 1 + rest = steps + (rest + 1) by omega, reads]
    simp only [readRest, go, if_true, bind, ReaderT.bind, StateT.bind, Except.bind, next]

/-- **If the items go to the last pixel, a reader gets the whole picture**, and stops behind the last item. -/
theorem Drawn.image {h : Nat} (drawn : Drawn P n (P.w * h)) (shown : ShownBy P f begin tables c x n) (covers : CoversAll P tables codes n) (each : 1 ≤ P.each ∧ P.each ≤ 4) (bits : P.cacheBits ≤ 11) :
    Vp8l.readPixels { w := P.w, h, cacheBits := P.cacheBits, group := fun x y => codes (P.group (y * P.w + x)) } f begin = .ok (.make P.w h fun x y => P.want (y * P.w + x), begin + sumTo c n) := by
  have empty : Good P ⟨#[], .replicate (Vp8l.cacheSize P.cacheBits) ⟨0, 0, 0, 0⟩⟩ 0 :=
    ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero j), fun some => by rw [Array.size_replicate]; exact if_neg (by omega), fun _ j hj => absurd hj (Nat.not_lt_zero j)⟩
  obtain ⟨steps, less, d', good, reads⟩ := drawn.followed (h := h) shown covers rfl each bits (Nat.le_refl _) (Nat.le_refl _) empty
  have last : ∀ rest, readRest { w := P.w, h, cacheBits := P.cacheBits, group := fun x y => codes (P.group (y * P.w + x)) } rest d' f (begin + sumTo c n) = .ok (d', begin + sumTo c n) := fun rest => by
    cases rest with
    | zero => rfl
    | succ rest =>
      have stop : ¬ d'.pixels.size < P.w * h := by rw [good.size]; omega
      simp only [readRest, stop, if_false]; rfl
  have whole := (reads (P.w * h - steps)).trans (last _)
  rw [show steps + (P.w * h - steps) = P.w * h by omega] at whole
  simp only [Vp8l.readPixels, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure]
  rw [show readRest _ (P.w * h) _ f begin = _ from whole]
  (try simp only)
  congr 2
  simp only [Grid.make, Grid.mk.injEq, true_and]
  apply Array.ext
  · simp only [Array.size_ofFn]
  · intro j h1 h2
    simp only [Array.size_ofFn] at h2
    simp only [Array.getElem_ofFn]
    rw [show j / P.w * P.w + j % P.w = j by rw [Nat.mul_comm]; exact Nat.div_add_mod j P.w]
    exact good.pixels j h2
end

end Kotsubu.Spec.Writer.Followed
