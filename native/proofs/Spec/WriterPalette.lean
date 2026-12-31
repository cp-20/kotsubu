import Spec.WriterPacked

/-! # A palette with copies, from the recorded search to the bytes

For one group of codes, count_items and the token records refer to the
same sequence of items. The packed width is measured in bytes of indices.
A copy can read from earlier in the same copy. -/

namespace Kotsubu.Spec.Writer.Followed

open Vp8l (widthBits)

/-- The search and the counter each observe an arbitrary item. -/
structure Notes (item value uses : Nat → Nat) (w h n : Nat) where
  there : Nat → Prop
  first : Nat → Nat
  behind : Nat → Nat
  count : Nat → Nat
  distance : Nat → Nat
  code : Nat → Nat
  after : Nat → Nat → Nat
  said : Said item value w n (w * h) there first behind count distance code
  none : ∀ s, after 0 s = 0
  one : ∀ s, ∀ k < n, after (k + 1) s = after k s + if item k = s then 1 else 0
  last : ∀ s < 4096, uses s = after n s

theorem Notes.positive {item value uses : Nat → Nat} {w h n : Nat} (r : Notes item value uses w h n) :
    0 < n := by
  have start := r.said.start.1
  have bound := (r.said.inside 0 start).2
  by_cases plain : r.distance 0 = 0
  · have first := (r.said.new 0 start plain).2.1
    omega
  · obtain ⟨_, far, _, length, _⟩ := r.said.copy 0 start plain
    have within : r.code 0 - 1 < 2 ^ 20 := by omega
    have positive : countOf (r.code 0 - 1 + 1) = _ := count_is ⟨⟩ ⟨⟩ within
    rw [Nat.sub_add_cancel far.1] at positive
    omega

/-- The end of the list accounts for both the rectangular image and all
    frequency counters, including those of symbols that were never used. -/
theorem Notes.list {item value uses : Nat → Nat} {w h n : Nat} (r : Notes item value uses w h n)
    (small : ∀ k, value k < 256) :
    Goes item value w n (w * h) ∧ ∀ j < 4096, uses j = timesOf item n j :=
  ⟨r.said.goes r.positive small, counted_all r.none r.one r.last⟩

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

/-- A successful write preserves the intended colors. Indexed follows
    the indices through pairing and sorting, and Notes follows the
    tokens and their frequency counters. -/
theorem palette_written {a : WriteIndexHead.State} {c : WriteIndexStart.State} {e : WriteLastItems.State} {start start' start'' out : Pointer} {w h n stride fuel : Nat} {v : Nat → Bool} {item value pixels : Nat → Nat} (enough : 2000 ≤ fuel)
    -- write_index_head() gets a table of n colors, and the new place of each one.
    (width : a.w = w) (height : a.h = h) (count : a.count = n) (sizes : 1 ≤ w ∧ w ≤ 8192 ∧ 1 ≤ h ∧ h ≤ 8192) (few : 1 ≤ n ∧ n ≤ 256) (words : ∀ i, a.colors i < 2 ^ 32) (bits : a.bits = ((8 / 2 ^ widthBits n : Nat) : Int))
    (bytes : ∀ i, a.symbols i < 256) (before : Wrote start a.memory a.b 0 v) (used : a.b.used = 0)
    -- write_index_start() goes on behind it, perhaps at another place.
    (block : out.block = start'.block) (place : out.place - start'.place = (WriteIndexHead.run fuel a).b.out.place - start.place) (next : c.b = { (WriteIndexHead.run fuel a).b with out := out })
    (same : ∀ i : Nat, (i : Int) < (WriteIndexHead.run fuel a).b.out.place - start.place → c.memory start'.block (start'.place + (i : Int)) = (WriteIndexHead.run fuel a).memory start.block (start.place + (i : Int)))
    (symbols : c.symbols = (WriteIndexHead.run fuel a).symbols)
    -- write_last_items() goes on behind that, perhaps at another place again.
    (block' : e.to.block = start''.block) (place' : e.to.place - start''.place = (WriteIndexStart.run fuel c).b.out.place - start'.place)
    (next' : e.b.bits = (WriteIndexStart.run fuel c).b.bits ∧ e.b.used = (WriteIndexStart.run fuel c).b.used)
    (same' : ∀ i : Nat, (i : Int) < (WriteIndexStart.run fuel c).b.out.place - start'.place → e.memory start''.block (start''.place + (i : Int)) = (WriteIndexStart.run fuel c).memory start'.block (start'.place + (i : Int)))
    (table : Selected e.table (WriteIndexStart.run fuel c).table) (items : ∀ i < e.n, e.items i = 8 * item i) (number : e.n + 4 < 2 ^ 32 ∧ e.n ≤ fuel) (room : 40 ≤ e.room ∧ e.room < 2 ^ 32)
    -- What the items, the indices and the colors mean
    (records : Notes item value c.uses (Vp8l.divRoundUp w (2 ^ widthBits n)) h e.n)
    (hint : a.opaque ≠ 0 ↔ ∀ r < h, ∀ x < w, pixels (r * stride + x) >>> 24 = 255) (small : ∀ k, value k < 256)
    (draw : Indexed n w h stride pixels a.colors a.ranks value) (words' : ∀ j, pixels j < 2 ^ 32)
    (success : (WriteLastItems.run fuel e).result ≠ 2 ^ 32 - 1) :
      Holding (pictureOf pixels stride w h) (fileOf (fun i => (WriteLastItems.run fuel e).memory start''.block (start''.place + (i : Int))) ((e.to.place - start''.place).toNat + (WriteLastItems.run fuel e).result)) := by
  obtain ⟨goes, counts⟩ := records.list small
  exact (table_file enough width height count sizes few words bits (draw.small few.2) bytes before used
    block place next same symbols counts block' place' next' same' table.kind items records.positive
    number room goes hint small (draw.pixel few.2) words').resolve_left success

end Kotsubu.Spec.Writer.Followed
