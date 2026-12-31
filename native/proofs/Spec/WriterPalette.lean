import Spec.WriterPacked

/-! # A palette with copies, from the recorded search to the bytes

For one group of codes, count_items and the token records refer to the
same sequence of items. The packed width is measured in bytes of indices.
A copy can read from earlier in the same copy. -/

namespace Kotsubu.Spec.Writer.Followed

open Vp8l (widthBits)

/-- The search and the counter each observe an arbitrary item. -/
structure Notes (item value uses : Nat → Nat) (w h n : Nat) (words : Nat → Nat) where
  there : Nat → Prop
  first : Nat → Nat
  behind : Nat → Nat
  count : Nat → Nat
  distance : Nat → Nat
  code : Nat → Nat
  after : Nat → Nat → Nat
  said : Said item value w n (w * h) there first behind count distance code
  none : ∀ s < 4096, after 0 s = 0
  one : ∀ s < 4096, ∀ k < n, after (k + 1) s =
    (after k s + if ((words k >>> 3) &&& 4095) = s then 1 else 0) % 2 ^ 32
  last : ∀ s < 4096, uses s = after n s

/-- Construct the search and counter record directly from calls of the
    generated count_items program. The zero, increment and final count
    facts follow from the slices. The caller need not supply them. -/
def Notes.of_calls {item value uses words : Nat → Nat} {w h n fuel : Nat}
    {there : Nat → Prop} {first behind count distance code : Nat → Nat}
    (said : Said item value w n (w * h) there first behind count distance code)
    (calls : CountCalls words fuel n uses) (items : ∀ i < n, words i = 8 * item i)
    (small : ∀ k < w * h, value k < 256) (enough : n ≤ fuel) (fits : n + 4 < 2 ^ 32) :
    Notes item value uses w h n words := by
  have kinds := (said.goes said.positive small).kinds
  refine ⟨there, first, behind, count, distance, code, fun i s => timesOf item i s, said,
    fun s _ => rfl, ?_, calls.frequencies fits enough items kinds⟩
  intro s hs k hk
  have bound := Nat.le_trans (sumTo_has (f := timesOf item k) hs) (times_sum item k 4096)
  rw [counted_symbol (items k hk) (kinds k hk), Nat.mod_eq_of_lt (by split <;> omega)]
  rfl

theorem Notes.positive {item value uses words : Nat → Nat} {w h n : Nat} (r : Notes item value uses w h n words) :
    0 < n := by
  exact r.said.positive

/-- The end of the list accounts for both the rectangular image and all
    frequency counters, including those of symbols that were never used. -/
theorem Notes.list {item value uses words : Nat → Nat} {w h n : Nat} (r : Notes item value uses w h n words)
    (small : ∀ k < w * h, value k < 256) (items : ∀ k < n, words k = 8 * item k) :
    Goes item value w n (w * h) ∧ (n < 2 ^ 32 → ∀ j < 4096, uses j = timesOf item n j) := by
  have path := r.said.goes r.positive small
  refine ⟨path, fun fits => counted_all fits r.none ?_ r.last⟩
  intro s hs k hk
  rw [r.one s hs k hk, counted_symbol (items k hk) (path.kinds k hk)]

/-- The file writer compares one arbitrary slot before and after the
    buffer can move. INDEX_ENTRY masks the observer to twelve bits. -/
def Selected (actual first : Nat → Nat) : Prop :=
  ∀ word : Nat, actual (word &&& 4095) = first (word &&& 4095)

theorem Selected.kind {actual first : Nat → Nat} (h : Selected actual first)
    (j : Nat) (used : Kind j) : actual j = first j := by
  have small : j < 2 ^ 12 := by rcases used with r | r | r <;> omega
  have same := h j
  rw [show (4095 : Nat) = 2 ^ 12 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt small] at same
  exact same

/-- One prefix item and at most three six-bit items. -/
theorem number_items {x : Nat} (lo : 1 ≤ x) (hi : x ≤ 2 ^ 20) :
    countOf x ≤ 4 ∧ (x = 1 → countOf x = 1) := by
  have top : x - 1 < 2 ^ 20 := by omega
  have size : countOf (x - 1 + 1) = _ := count_is ⟨⟩ ⟨⟩ top
  rw [Nat.sub_add_cancel lo] at size
  constructor
  · by_cases tiny : x - 1 < 2
    · rw [size, followBits, ite_eq_left tiny]
      decide
    · have := (highest (by omega) top).1
      omega
  · intro first
    rw [size, first]
    rfl

/-- A one-byte copy can use the full distance field. Longer copies
    consume at least two bytes and at most eight items. -/
theorem Goes.size {item value : Nat → Nat} {w n span : Nat}
    (goes : Goes item value w n span) : n ≤ 5 * span := by
  induction goes with
  | start => exact Nat.le_refl 0
  | one => omega
  | @copy i p length code _ long far _ _ _ _ ih =>
    obtain ⟨few, unit⟩ := number_items long.1 (by omega)
    have := (number_items far.1 far.2).1
    by_cases one : length = 1
    · have := unit one
      omega
    · omega

/-- The writer can address the complete list and its four trailing
    items even for a maximum-size input rectangle. -/
theorem Goes.fits {item value : Nat → Nat} {w h n colors : Nat}
    (goes : Goes item value (Vp8l.divRoundUp w (2 ^ widthBits colors)) n
      (Vp8l.divRoundUp w (2 ^ widthBits colors) * h))
    (width : w ≤ 8192) (height : h ≤ 8192) : n + 4 < 2 ^ 32 := by
  have columns : Vp8l.divRoundUp w (2 ^ widthBits colors) ≤ w := by
    unfold Vp8l.divRoundUp widthBits
    split
    · omega
    split
    · omega
    split <;> omega
  have pixels := Nat.mul_le_mul (Nat.le_trans columns width) height
  have := goes.size
  omega

/-- A successful write preserves the intended colors. Indexed follows
    the indices through pairing and sorting, and Notes follows the
    tokens and their frequency counters. -/
theorem palette_written {a : WriteIndexHead.State} {c : WriteIndexStart.State} {e : WriteLastItems.State} {start start' start'' out : Pointer} {w h n stride fuel : Nat} {v : Nat → Bool} {item value pixels : Nat → Nat} (enough : 2000 ≤ fuel)
    -- write_index_head() gets a table of n colors, and the new place of each one.
    (width : a.w = w) (height : a.h = h) (count : a.count = n) (sizes : 1 ≤ w ∧ w ≤ 8192 ∧ 1 ≤ h ∧ h ≤ 8192) (few : 1 ≤ n ∧ n ≤ 256) (words : ∀ i < n, a.colors i < 2 ^ 32) (bits : a.bits = ((8 / 2 ^ widthBits n : Nat) : Int))
    (before : Wrote start a.memory a.b 0 v) (used : a.b.used = 0)
    -- write_index_start() goes on behind it, perhaps at another place.
    (block : out.block = start'.block) (place : out.place - start'.place = (WriteIndexHead.run fuel a).b.out.place - start.place) (next : c.b = { (WriteIndexHead.run fuel a).b with out := out })
    (same : ∀ i : Nat, (i : Int) < (WriteIndexHead.run fuel a).b.out.place - start.place → c.memory start'.block (start'.place + (i : Int)) = (WriteIndexHead.run fuel a).memory start.block (start.place + (i : Int)))
    (symbols : ∀ i < 256, c.symbols i = (WriteIndexHead.run fuel a).symbols i)
    -- write_last_items() goes on behind that, perhaps at another place again.
    (block' : e.to.block = start''.block) (place' : e.to.place - start''.place = (WriteIndexStart.run fuel c).b.out.place - start'.place)
    (next' : e.b.bits = (WriteIndexStart.run fuel c).b.bits ∧ e.b.used = (WriteIndexStart.run fuel c).b.used)
    (same' : ∀ i : Nat, (i : Int) < (WriteIndexStart.run fuel c).b.out.place - start'.place → e.memory start''.block (start''.place + (i : Int)) = (WriteIndexStart.run fuel c).memory start'.block (start'.place + (i : Int)))
    (table : Selected e.table (WriteIndexStart.run fuel c).table) (items : ∀ i < e.n, e.items i = 8 * item i) (steps : e.n ≤ fuel) (room : 40 ≤ e.room ∧ e.room < 2 ^ 32)
    -- What the items, the indices and the colors mean
    (records : Notes item value c.uses (Vp8l.divRoundUp w (2 ^ widthBits n)) h e.n e.items)
    (draw : Indexed n w h stride pixels a.colors a.ranks value) (seen : draw.origins)
    -- sort_colors supplies the flag before padding the palette with repeat_last().
    {alpha : Nat} (bit : a.opaque = if alpha = 255 then 1 else 0)
    (forward : (∀ i < draw.used, draw.original i >>> 24 = 255) → alpha = 255)
    (back : alpha = 255 → ∀ i < draw.used, draw.original i >>> 24 = 255)
    (success : (WriteLastItems.run fuel e).result ≠ 2 ^ 32 - 1) :
      Holding (pictureOf pixels stride w h) (fileOf (fun i => (WriteLastItems.run fuel e).memory start''.block (start''.place + (i : Int))) ((e.to.place - start''.place).toNat + (WriteLastItems.run fuel e).result)) := by
  have small := draw.bytes few.2
  obtain ⟨goes, counts⟩ := records.list small items
  have fits := goes.fits sizes.2.1 sizes.2.2.2
  exact (table_file enough width height count sizes few words bits (draw.small few.2) before used
    block place next same symbols (counts (by omega)) block' place' next' same' table.kind items records.positive
    ⟨fits, steps⟩ room goes (draw.flag seen bit forward back) small (draw.pixel few.2)).resolve_left success

end Kotsubu.Spec.Writer.Followed
