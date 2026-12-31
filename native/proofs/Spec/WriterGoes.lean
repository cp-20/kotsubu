import Spec.WriterNumbers
import Spec.WriterIndexCodes
import Spec.Vp8lSteps

/-! # A reader follows the items to the last pixel

An index is one item, and a copy has those of its length and of its distance code. `Goes` says that some items stand for the first
pixels of a picture of indices. CBMC has to prove that for the C code. Here is the rest: if the bits of all items are in a file, one
behind the other, and the table has the codewords of the reader, then the reader gets exactly these pixels, and stops behind the last
item. -/

namespace Kotsubu.Spec.Writer.Followed

open Vp8l (Code Coding Decoded Group readNext readRest readValue distanceOf)
open ItemsFollowed (itemsSayCount itemsSayNumber)

/-- How many items a number has -/
def countOf (x : Nat) : Nat := itemsSayCount ⟨⟩ ⟨⟩ x

/-- Item k of a number -/
def itemOf (x first k : Nat) : Nat := itemsSayNumber ⟨⟩ ⟨⟩ x first k

/-- The first i items are the first p pixels of a picture with w columns. A token begins behind them. -/
inductive Goes (item value : Nat → Nat) (w : Nat) : Nat → Nat → Prop
  | start : Goes item value w 0 0
  | one {i p : Nat} (before : Goes item value w i p) (is : item i = value p) (small : value p < 256) : Goes item value w (i + 1) (p + 1)
  | copy {i p length code : Nat} (before : Goes item value w i p) (long : 1 ≤ length ∧ length ≤ 4096) (far : 1 ≤ code ∧ code ≤ 2 ^ 20)
      (says : ∀ k < countOf length, item (i + k) = itemOf length 256 k) (says' : ∀ k < countOf code, item (i + countOf length + k) = itemOf code 2072 k)
      (inside : distanceOf w code ≤ p) (same : ∀ k < length, value (p + k) = value (p + k - distanceOf w code)) : Goes item value w (i + countOf length + countOf code) (p + length)

/-- The bits of n items are in the file from here on. Item i has c i bits with the values x i, as its entry says. -/
structure Shown (f : File) (begin : Nat) (table item c : Nat → Nat) (x : Nat → Nat → Bool) (n : Nat) : Prop where
  entry : ∀ i < n, Entry (table (item i)) (c i) (x i)
  bits : ∀ i < n, ∀ j < c i, lowBit f (begin + sumTo c i + j) = .ok (x i j).toNat

/-- What the table has to say about the items that are there -/
structure Covers (table item symbols : Nat → Nat) (g : Group) (n : Nat) : Prop where
  index : ∀ i < n, item i < 256 → Codeword table (item i) g.green (symbols (item i))
  length : ∀ i < n, 256 ≤ item i → item i < 280 → Codeword table (item i) g.green (item i)
  far : ∀ i < n, 2072 ≤ item i → item i < 2112 → Codeword table (item i) g.distance (item i - 2072)
  raw : ∀ y, 1 ≤ y → y < 128 → table (2112 + y) = entry (rawCode y)

/-- An entry has only one number of bits, and one value for each. -/
theorem Entry.same {e c d : Nat} {x y : Nat → Bool} (h : Entry e c x) (g : Entry e d y) : d = c ∧ ∀ j < c, y j = x j := by
  have n : d = c := by rw [← h.count, ← g.count]
  subst n
  exact ⟨rfl, fun j hj => (g.bits j hj).symm.trans (h.bits j hj)⟩

section
variable {f : File} {begin n : Nat} {table item c symbols : Nat → Nat} {x : Nat → Nat → Bool} {g : Group}

theorem Shown.reads (h : Shown f begin table item c x n) {i s : Nat} {code : Code} (low : i < n) (word : Codeword table (item i) code s) :
    code.read f (begin + sumTo c i) = .ok (s, begin + sumTo c (i + 1)) := by
  obtain ⟨d, y, entry, -, reads⟩ := word
  obtain ⟨e, same⟩ := (h.entry i low).same entry
  subst e
  have := reads f (begin + sumTo c i) fun k hk => by rw [h.bits i low k hk, same k hk]
  rw [show begin + sumTo c (i + 1) = begin + sumTo c i + c i by show begin + (sumTo c i + c i) = _; omega]
  exact this

/-- The items of a number: a prefix with a codeword, and the bits behind it -/
theorem Shown.number (h : Shown f begin table item c x n) (raw : ∀ y, 1 ≤ y → y < 128 → table (2112 + y) = Followed.entry (rawCode y)) {i y first s : Nat} {code : Code} (small : y < 2 ^ 20) (low : first < 2 ^ 16)
    (says : ∀ k < countOf (y + 1), item (i + k) = itemOf (y + 1) first k) (inside : i + countOf (y + 1) ≤ n) (word : Codeword table (first + prefixOf y) code s) :
    code.read f (begin + sumTo c i) = .ok (s, begin + sumTo c (i + 1)) ∧ readValue (prefixOf y) f (begin + sumTo c (i + 1)) = .ok (y + 1, begin + sumTo c (i + countOf (y + 1))) := by
  have count : countOf (y + 1) = 1 + (followBits y + 5) / 6 := count_is ⟨⟩ ⟨⟩ small
  have head : item i = first + prefixOf y := by have := says 0 (by omega); rw [Nat.add_zero] at this; rw [this]; exact first_is ⟨⟩ ⟨⟩ small low
  refine ⟨h.reads (by omega) (by rw [head]; exact word), ?_⟩
  -- Each piece has its bits
  have piece : ∀ k, 1 ≤ k → 6 * (k - 1) < followBits y → c (i + k) = pieceLong y k ∧ ∀ j < pieceLong y k, x (i + k) j = (restBits y).testBit (6 * (k - 1) + j) := fun k one there => by
    have most : pieceLong y k ≤ 6 := Nat.min_le_right _ _
    have is : item (i + k) = 2112 + (2 ^ pieceLong y k + restBits y / 2 ^ (6 * (k - 1)) % 2 ^ pieceLong y k) := by rw [says k (by omega)]; exact piece_is ⟨⟩ ⟨⟩ small one there
    have lowBits := Nat.mod_lt (restBits y / 2 ^ (6 * (k - 1))) (Nat.two_pow_pos (pieceLong y k))
    have grow : 2 ^ pieceLong y k ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) most
    have some := Nat.two_pow_pos (pieceLong y k)
    have e := h.entry (i + k) (by omega)
    rw [is, raw _ (by omega) (by omega)] at e
    obtain ⟨n', same⟩ := e.same (raw_entry most lowBits)
    exact ⟨n'.symm, fun j hj => by rw [← same j (by omega)]; exact piece_bits hj⟩
  have places : ∀ k, 6 * k ≤ followBits y + 5 → sumTo c (i + 1 + k) = sumTo c (i + 1) + min (6 * k) (followBits y) := by
    intro k
    induction k with
    | zero => intro _; rw [Nat.mul_zero, Nat.zero_min]; rfl
    | succ k ih =>
      intro more
      have there : 6 * (k + 1 - 1) < followBits y := by omega
      have := (piece (k + 1) (by omega) there).1
      show sumTo c (i + 1 + k) + c (i + 1 + k) = _
      rw [ih (by omega), show i + 1 + k = i + (k + 1) by omega, this]
      unfold pieceLong; omega
  have end' : sumTo c (i + countOf (y + 1)) = sumTo c (i + 1) + followBits y := by
    rw [count, show i + (1 + (followBits y + 5) / 6) = i + 1 + (followBits y + 5) / 6 by omega, places _ (by omega)]; omega
  rw [end', ← Nat.add_assoc]
  refine value_back small (number_read (Nat.mod_lt _ (Nat.two_pow_pos _)) fun j hj => ?_)
  have there : 6 * (j / 6 + 1 - 1) < followBits y := by omega
  obtain ⟨long, values⟩ := piece (j / 6 + 1) (by omega) there
  have in' : j % 6 < pieceLong y (j / 6 + 1) := by unfold pieceLong; omega
  have at' := h.bits (i + (j / 6 + 1)) (by omega) (j % 6) (by omega)
  rw [values _ in', show i + (j / 6 + 1) = i + 1 + j / 6 by omega, places _ (by omega), show begin + (sumTo c (i + 1) + min (6 * (j / 6)) (followBits y)) + j % 6 = begin + sumTo c (i + 1) + j by omega,
    show 6 * (j / 6 + 1 - 1) + j % 6 = j by omega] at at'
  exact at'

/-- The color of an index in the image of the file -/
def indexColor (s : Nat) : Color := ⟨(0 : Nat).toUInt8, s.toUInt8, (0 : Nat).toUInt8, (0 : Nat).toUInt8⟩

/-- A copy of earlier pixels -/
theorem copied {e : Coding} {want : Nat → Color} {distance : Nat} (one : 1 ≤ distance) : ∀ (length : Nat) (d : Decoded), distance ≤ d.pixels.size → (∀ j < d.pixels.size, d.pixels[j]! = want j) →
    (∀ k < length, want (d.pixels.size + k) = want (d.pixels.size + k - distance)) →
    (d.copy e distance length).pixels.size = d.pixels.size + length ∧ ∀ j < d.pixels.size + length, (d.copy e distance length).pixels[j]! = want j := by
  intro length
  induction length with
  | zero => intro d _ all _; exact ⟨rfl, all⟩
  | succ length ih =>
    intro d inside all same
    have size : (d.push e d.pixels[d.pixels.size - distance]!).pixels.size = d.pixels.size + 1 := by show (d.pixels.push _).size = _; rw [Array.size_push]
    have next := ih (d.push e d.pixels[d.pixels.size - distance]!) (by omega) (fun j hj => by
      show (d.pixels.push _)[j]! = _
      rw [push_at rfl]
      by_cases last : j = d.pixels.size
      · rw [if_pos last, last, all _ (by omega)]
        have := same 0 (by omega)
        rw [Nat.add_zero] at this; exact this.symm
      · rw [if_neg last]; exact all j (by omega)) (fun k hk => by
      have := same (k + 1) (by omega)
      rw [size, show d.pixels.size + 1 + k = d.pixels.size + (k + 1) by omega]; exact this)
    rw [size] at next
    exact ⟨by rw [show d.pixels.size + (length + 1) = d.pixels.size + 1 + length by omega]; exact next.1, fun j hj => next.2 j (by omega)⟩

/-- **After the items of some tokens, a reader has their pixels.** -/
theorem Goes.followed {value : Nat → Nat} {w h i p : Nat} (goes : Goes item value w i p) (shown : Shown f begin table item c x n) (covers : Covers table item symbols g n)
    (empty : g.red = .symbol 0 ∧ g.blue = .symbol 0 ∧ g.alpha = .symbol 0) (small : ∀ i < 256, symbols i < 256) (few : i ≤ n) (fits : p ≤ w * h) {d : Decoded} (none : d.pixels.size = 0) :
    ∃ steps ≤ p, ∃ d' : Decoded, d'.pixels.size = p ∧ (∀ j < p, d'.pixels[j]! = indexColor (symbols (value j))) ∧
      ∀ rest, readRest { w, h, cacheBits := 0, group := fun _ _ => g } (steps + rest) d f begin = readRest { w, h, cacheBits := 0, group := fun _ _ => g } rest d' f (begin + sumTo c i) := by
  induction goes with
  | start => exact ⟨0, Nat.le_refl _, d, none, fun j hj => absurd hj (Nat.not_lt_zero j), fun rest => by rw [Nat.zero_add]; rfl⟩
  | @one i p before is low ih =>
    obtain ⟨steps, less, d', size, all, reads⟩ := ih (by omega) (by omega)
    have word := covers.index i (by omega) (by rw [is]; exact low)
    have first := shown.reads (by omega) word
    have sym := small (item i) (by rw [is]; exact low)
    have next : readNext { w, h, cacheBits := 0, group := fun _ _ => g } d' f (begin + sumTo c i) = .ok (d'.push { w, h, cacheBits := 0, group := fun _ _ => g } (indexColor (symbols (value p))), begin + sumTo c (i + 1)) := by
      rw [← is]
      simp only [readNext, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, first, sym, if_true, empty.1, empty.2.1, empty.2.2, Code.read]; rfl
    refine ⟨steps + 1, by omega, d'.push { w, h, cacheBits := 0, group := fun _ _ => g } (indexColor (symbols (value p))), by show (d'.pixels.push _).size = _; rw [Array.size_push, size], fun j hj => ?_, fun rest => ?_⟩
    · show (d'.pixels.push _)[j]! = _
      rw [push_at size]
      by_cases last : j = p
      · rw [if_pos last, last]
      · rw [if_neg last]; exact all j (by omega)
    · have go : d'.pixels.size < w * h := by omega
      rw [show steps + 1 + rest = steps + (rest + 1) by omega, reads]
      simp only [readRest, go, if_true, bind, ReaderT.bind, StateT.bind, Except.bind, next]
  | @copy i p length code before long far says says' inside same ih =>
    obtain ⟨steps, less, d', size, all, reads⟩ := ih (by omega) (by omega)
    obtain ⟨y, rfl⟩ : ∃ y, length = y + 1 := ⟨length - 1, by omega⟩
    obtain ⟨z, rfl⟩ : ∃ z, code = z + 1 := ⟨code - 1, by omega⟩
    have sy : y < 2 ^ 20 := by omega
    have sz : z < 2 ^ 20 := by omega
    have p1 := prefix_length (y := y) (by omega)
    have p2 := prefix_small sz
    have c1 : 1 ≤ countOf (y + 1) := by rw [show countOf (y + 1) = _ from count_is ⟨⟩ ⟨⟩ sy]; omega
    have c2 : 1 ≤ countOf (z + 1) := by rw [show countOf (z + 1) = _ from count_is ⟨⟩ ⟨⟩ sz]; omega
    have h1 : item i = 256 + prefixOf y := by have := says 0 (by omega); rw [Nat.add_zero] at this; rw [this]; exact first_is ⟨⟩ ⟨⟩ sy (by decide)
    have h2 : item (i + countOf (y + 1)) = 2072 + prefixOf z := by have := says' 0 (by omega); rw [Nat.add_zero] at this; rw [this]; exact first_is ⟨⟩ ⟨⟩ sz (by decide)
    have w1 := covers.length i (by omega) (by omega) (by omega)
    have w2 := covers.far (i + countOf (y + 1)) (by omega) (by omega) (by omega)
    rw [h1] at w1; rw [h2, show 2072 + prefixOf z - 2072 = prefixOf z by omega] at w2
    obtain ⟨r1, r2⟩ := shown.number covers.raw sy (by decide) says (by omega) w1
    obtain ⟨r3, r4⟩ := shown.number covers.raw sz (by decide) says' (by omega) w2
    have one : 1 ≤ distanceOf w (z + 1) := Vp8l.Steps.distance_positive w (z + 1) (by omega)
    have next : readNext { w, h, cacheBits := 0, group := fun _ _ => g } d' f (begin + sumTo c i) =
        .ok (d'.copy { w, h, cacheBits := 0, group := fun _ _ => g } (distanceOf w (z + 1)) (y + 1), begin + sumTo c (i + countOf (y + 1) + countOf (z + 1))) := by
      simp only [readNext, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, r1, show ¬ 256 + prefixOf y < 256 by omega, show 256 + prefixOf y < 256 + 24 by omega, if_true, if_false,
        show 256 + prefixOf y - 256 = prefixOf y by omega, r2, r3, r4, rule, size, inside, fits, lifted, decide_true]
    obtain ⟨size', all'⟩ := copied (e := { w, h, cacheBits := 0, group := fun _ _ => g }) (want := fun j => indexColor (symbols (value j))) one (y + 1) d' (by omega) (by rw [size]; exact all) (fun k hk => by
      show indexColor (symbols (value _)) = indexColor (symbols (value _)); rw [size, same k hk])
    rw [size] at size' all'
    refine ⟨steps + 1, by omega, _, size', all', fun rest => ?_⟩
    have go : d'.pixels.size < w * h := by omega
    rw [show steps + 1 + rest = steps + (rest + 1) by omega, reads]
    simp only [readRest, go, if_true, bind, ReaderT.bind, StateT.bind, Except.bind, next]

/-- **If the items go to the last pixel, a reader gets the whole image of indices**, and stops behind the last item. -/
theorem Goes.image {value : Nat → Nat} {w h : Nat} (goes : Goes item value w n (w * h)) (shown : Shown f begin table item c x n) (covers : Covers table item symbols g n)
    (empty : g.red = .symbol 0 ∧ g.blue = .symbol 0 ∧ g.alpha = .symbol 0) (small : ∀ i < 256, symbols i < 256) :
    Vp8l.readPixels { w, h, cacheBits := 0, group := fun _ _ => g } f begin = .ok (.make w h fun x y => indexColor (symbols (value (y * w + x))), begin + sumTo c n) := by
  obtain ⟨steps, less, d', size, all, reads⟩ := goes.followed (h := h) shown covers empty small (Nat.le_refl _) (Nat.le_refl _) (d := ⟨#[], .replicate (Vp8l.cacheSize 0) ⟨0, 0, 0, 0⟩⟩) rfl
  have last : ∀ rest, readRest { w, h, cacheBits := 0, group := fun _ _ => g } rest d' f (begin + sumTo c n) = .ok (d', begin + sumTo c n) := fun rest => by
    cases rest with
    | zero => rfl
    | succ rest =>
      have stop : ¬ d'.pixels.size < w * h := by omega
      simp only [readRest, stop, if_false]; rfl
  have whole := (reads (w * h - steps)).trans (last _)
  rw [show steps + (w * h - steps) = w * h by omega] at whole
  simp only [Vp8l.readPixels, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure]
  rw [show readRest _ (w * h) _ f begin = _ from whole]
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
