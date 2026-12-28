import Spec.WriterNearFound

/-! # The fast way for the frames of an animation loses nothing

`frame_lossless` puts together what write_token_head() and write_tokens() write, what parse_pixels() finds, and the new order of the colors.
CBMC proves these facts in native/vp8l.c: `SPOT_SAYS` for the tokens, the promise of compare_pixels() for equal pixels, and that of
sort_colors() for the colors. What only people have checked is that vp8l_colors() calls these functions one after the other with the same
values, and that append_tokens() moves the first bytes without a change. -/

namespace Kotsubu.Spec.Writer.Followed

open Vp8l (widthBits)

/-- With an index in each byte, its number in the file is that of its color. -/
theorem newNumber_eight {ranks : Nat → Nat} (small : ∀ i < 2 ^ 8, ranks i < 2 ^ 8) {symbol : Nat} (low : symbol < 256) : newNumber ranks 8 symbol = ranks symbol := by
  obtain ⟨x, joined, is⟩ := (newNumber_is (b := 8) (Or.inr (Or.inr (Or.inr rfl))) small symbol).1 low
  have part := parts_join (k := 0) (Or.inr (Or.inr (Or.inr rfl))) small joined (by decide)
  rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.div_one, Nat.mod_eq_of_lt (show symbol < 2 ^ 8 from low), Nat.mod_eq_of_lt (show x % 256 < 2 ^ 8 from Nat.mod_lt _ (by decide))] at part
  rw [is, part]

theorem wide_table {n : Nat} (many : 17 ≤ n) : widthBits n = 0 := by
  unfold widthBits
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem same_width {n : Nat} (many : 17 ≤ n) (w : Nat) : Vp8l.divRoundUp w (2 ^ widthBits n) = w := by
  rw [wide_table many]
  show (w + 1 - 1) / 1 = w
  rw [Nat.div_one, Nat.add_sub_cancel]

theorem index_alone {n : Nat} (many : 17 ≤ n) (w : Nat) (value : Nat → Nat) (x y : Nat) : indexAt n w value x y = value (y * w + x) % 256 := by
  unfold indexAt
  rw [same_width many, wide_table many]
  show value (y * w + x / 1) / 2 ^ (8 / 1 * (x % 1)) % 2 ^ (8 / 1) = _
  simp only [Nat.mod_one, Nat.div_one, Nat.mul_zero, Nat.pow_zero, Nat.reducePow]

/-- **A frame that vp8l_colors() writes with a table of colors has the pixels of its picture.** `old` are the colors in the order of
their first use, and `ranks` has the place of each one in the file. -/
theorem frame_lossless {a : WriteTokenHead.State} {start start' out : Pointer} {w h n size count fuel : Nat} {v : Nat → Bool} {memory' last : Memory} {final : Bits} {tokens first old pixel : Nat → Nat}
    (enough : 2000 ≤ fuel)
    -- The head and the codes
    (width : a.w = w) (height : a.h = h) (number : a.count = n) (sizes : 1 ≤ w ∧ w ≤ 8192 ∧ 1 ≤ h ∧ h ≤ 8192) (few : 17 ≤ n ∧ n ≤ 256) (words : ∀ i, a.colors i < 2 ^ 32)
    (bits : a.bits = (8 : Nat)) (small : ∀ i, a.ranks i < 256) (weight : sumTo a.uses 280 < 2 ^ 32 - 1) (before : Wrote start a.memory a.b 0 v) (used : a.b.used = 0)
    -- The tokens, at another place
    (block : out.block = start'.block) (place : out.place - start'.place = (WriteTokenHead.run fuel a).b.out.place - start.place)
    (same : ∀ i : Nat, (i : Int) < (WriteTokenHead.run fuel a).b.out.place - start.place → memory' start'.block (start'.place + (i : Int)) = (WriteTokenHead.run fuel a).memory start.block (start.place + (i : Int)))
    (batches : Batches tokens (WriteTokenHead.run fuel a).codes fuel memory' { (WriteTokenHead.run fuel a).b with out := out } count last final) (some : 0 < count)
    (counted : ∀ t < count, a.uses (symbolOf (tokens t)) ≠ 0)
    -- What the tokens and the colors mean
    (found : Found tokens first (fun i => if i < size then old i else 2 ^ 32) pixel w count (w * h)) (order : ∀ i < size, a.ranks i < n ∧ a.colors (a.ranks i) = old i) (most : size ≤ 256)
    (hint : a.opaque ≠ 0 ↔ ∀ r < h, ∀ x < w, pixel (r * w + x) >>> 24 = 255) (words' : ∀ j, pixel j < 2 ^ 32) :
    Holding (pictureOf pixel w w h) (fileOf (fun i => last start'.block (start'.place + (i : Int))) (sizeFrom start' final)) := by
  obtain ⟨length, value, left, near, says, names, bytes, colors⟩ := found.near sizes.1
  have inside : ∀ y < h, ∀ x < w, y * w + x < w * h := fun y hy x hx => by
    have := Nat.mul_le_mul_right w (show y + 1 ≤ h by omega)
    rw [Nat.succ_mul, Nat.mul_comm h w] at this
    omega
  refine near_lossless (value := value) (length := length) (left := left) (stride := w) (pixels := pixel) enough width height number sizes ⟨by omega, few.2⟩ words bits (Or.inr (Or.inr (Or.inr rfl)))
    (fun i _ => small i) weight before used block place same batches some counted (by rw [same_width few.1]; exact near) (by rw [same_width few.1]; exact sizes.1) says names bytes hint (fun y hy x hx => ?_) words'
  have low := bytes (y * w + x)
  have color := colors (y * w + x) (inside y hy x hx)
  have known : value (y * w + x) < size := by
    by_cases k : value (y * w + x) < size
    · exact k
    · have color : (if value (y * w + x) < size then old (value (y * w + x)) else 2 ^ 32) = pixel (y * w + x) := color
      rw [if_neg k] at color
      have := words' (y * w + x)
      omega
  have color : (if value (y * w + x) < size then old (value (y * w + x)) else 2 ^ 32) = pixel (y * w + x) := color
  rw [if_pos known] at color
  have at' : indexAt n w (fun k => newNumber a.ranks 8 (value k)) x y = a.ranks (value (y * w + x)) := by
    rw [index_alone few.1]
    show newNumber a.ranks 8 (value (y * w + x)) % 256 = _
    rw [newNumber_eight (fun i _ => small i) low, Nat.mod_eq_of_lt (small _)]
  rw [at']
  exact ⟨(order _ known).1, (order _ known).2.trans color⟩

end Kotsubu.Spec.Writer.Followed
