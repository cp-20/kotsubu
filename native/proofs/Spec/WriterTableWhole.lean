import Spec.WriterTableRead
import Spec.WriterItems

/-! # The way with a table of colors is lossless

`table_lossless` is about the C functions of this way, one after the other: write_table_head() writes the size and the colors,
write_index_codes() the codes for the indices, fill_raw() completes the table of entries, and write_items() writes the indices and the
copies. Between them, C may move the file to another place. Then `readVp8l`, the definition of the format, reads the given pixels.

What the theorem takes as given is about numbers and not about bits: that the items stand for the indices (`Goes`), that each of them was
counted, and that each index stands for the color of its pixel. -/

namespace Kotsubu.Spec.Writer.Followed

open Vp8l (Code Group readImage widthBits)

/-! ## The items have entries -/

/-- An index or the prefix of a length, the prefix of a distance, or bits as they are -/
def Kind (j : Nat) : Prop := j < 280 ∨ (2072 ≤ j ∧ j < 2112) ∨ (2113 ≤ j ∧ j < 2240)

/-- The items of a number behind the first one are bits as they are. -/
theorem number_kinds {y first : Nat} (small : y < 2 ^ 20) (low : first < 2 ^ 16) (head : Kind (first + prefixOf y)) : ∀ k < countOf (y + 1), Kind (itemOf (y + 1) first k) := by
  intro k hk
  have count : countOf (y + 1) = 1 + (followBits y + 5) / 6 := count_is ⟨⟩ ⟨⟩ small
  by_cases z : k = 0
  · subst z; rw [show itemOf (y + 1) first 0 = first + prefixOf y from first_is ⟨⟩ ⟨⟩ small low]; exact head
  · rw [show itemOf (y + 1) first k = _ from piece_is ⟨⟩ ⟨⟩ small (show 1 ≤ k by omega) (show 6 * (k - 1) < followBits y by omega)]
    have most : pieceLong y k ≤ 6 := Nat.min_le_right _ _
    have lowBits := Nat.mod_lt (restBits y / 2 ^ (6 * (k - 1))) (Nat.two_pow_pos (pieceLong y k))
    have grow : 2 ^ pieceLong y k ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) most
    have some := Nat.two_pow_pos (pieceLong y k)
    exact Or.inr (Or.inr ⟨by omega, by omega⟩)

theorem Goes.kinds {item value : Nat → Nat} {w i p : Nat} (goes : Goes item value w i p) : ∀ j < i, Kind (item j) := by
  induction goes with
  | start => intro j hj; exact absurd hj (Nat.not_lt_zero j)
  | @one i p before is low ih =>
    intro j hj
    by_cases e : j = i
    · subst e; rw [is]; exact Or.inl (by omega)
    · exact ih j (by omega)
  | @copy i p length code before long far says says' inside same ih =>
    obtain ⟨y, rfl⟩ : ∃ y, length = y + 1 := ⟨length - 1, by omega⟩
    obtain ⟨z, rfl⟩ : ∃ z, code = z + 1 := ⟨code - 1, by omega⟩
    have p1 := prefix_length (y := y) (by omega)
    have p2 := prefix_small (y := z) (by omega)
    intro j hj
    by_cases a : j < i
    · exact ih j a
    · by_cases b : j < i + countOf (y + 1)
      · have := says (j - i) (by omega)
        rw [show i + (j - i) = j by omega] at this
        rw [this]; exact number_kinds (by omega) (by decide) (Or.inl (by omega)) _ (by omega)
      · have := says' (j - (i + countOf (y + 1))) (by omega)
        rw [show i + countOf (y + 1) + (j - (i + countOf (y + 1))) = j by omega] at this
        rw [this]; exact number_kinds (by omega) (by decide) (Or.inr (Or.inl ⟨by omega, by omega⟩)) _ (by omega)

theorem Codeword.other {table table' : Nat → Nat} {j s : Nat} {code : Code} (word : Codeword table j code s) (same : table' j = table j) : Codeword table' j code s := by
  unfold Codeword at word ⊢; rw [same]; exact word

theorem offset_is (table : Nat → Nat) (j : Nat) : atOffset table (8 * j) = table j := by
  unfold atOffset atByte
  rw [if_pos (Nat.mul_mod_right 8 j), Nat.mul_div_cancel_left _ (by decide)]

/-! ## From one function to the next -/

/-- The same bytes at another place, and the same bits that wait -/
theorem Wrote.elsewhere {start start' out : Pointer} {memory memory' : Memory} {b : Bits} {n : Nat} {v : Nat → Bool} (is : Wrote start memory b n v) (block : out.block = start'.block)
    (place : out.place - start'.place = b.out.place - start.place) (same : ∀ i : Nat, (i : Int) < b.out.place - start.place → memory' start'.block (start'.place + (i : Int)) = memory start.block (start.place + (i : Int))) :
    Wrote start' memory' { b with out := out } n v := by
  obtain ⟨k, _, p, number, done, waits⟩ := is
  refine ⟨k, block, by show out.place = _; omega, number, fun i hi => ?_, waits⟩
  rw [← done i hi]
  unfold bitFrom
  rw [same (i / 8) (by omega)]

/-- The bits that wait go to the top of the word. -/
def topOf (b : Bits) (out : Pointer) : Top := { out := out, bits := if b.used ≠ 0 then (b.bits <<< (64 - b.used)) % 2 ^ 64 else 0, used := b.used }

theorem Wrote.topped {start : Pointer} {memory : Memory} {b : Bits} {n : Nat} {v : Nat → Bool} (is : Wrote start memory b n v) (low : b.used ≤ 7) :
    Topped start memory (topOf b b.out).out (topOf b b.out).bits (topOf b b.out).used n v := by
  obtain ⟨k, block, place, number, done, waits⟩ := is
  refine ⟨k, block, place, number, done, ?_, fun i hi => ?_⟩
  · show (if b.used ≠ 0 then _ else 0) < _
    split
    · exact Nat.mod_lt _ (by decide)
    · decide
  · have hi : i < b.used := hi
    show (if b.used ≠ 0 then _ else 0 : Nat).testBit (64 - b.used + i) = _
    rw [if_pos (by omega), Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, waits, show decide (64 - b.used + i < 64) = true from decide_eq_true (by omega),
      show decide (64 - b.used + i ≥ 64 - b.used) = true from decide_eq_true (by omega), show 64 - b.used + i - (64 - b.used) = i by omega, decide_eq_true hi]
    rfl

/-- The memory after `to[complete] &= (1 << t.used) - 1` -/
def zeroed (memory : Memory) (t : Top) : Memory := fun block at' => if block = t.out.block ∧ at' = t.out.place then memory block at' % 2 ^ t.used else memory block at'

/-- How many bytes there are, with the last one that isn't complete -/
def bytesOf (start : Pointer) (t : Top) : Nat := (t.out.place - start.place).toNat + (decide (t.used > 0)).toNat

/-- Each bit of the file: those that were written, and zeros behind them -/
theorem file_bits {start : Pointer} {memory : Memory} {t : Top} {stop : Nat} {v : Nat → Bool} (h : Topped start memory t.out t.bits t.used stop v) (used : t.used ≤ 7) (ready' : Ready memory t.out t.bits t.used) :
    (stop + 7) / 8 = bytesOf start t ∧ ∀ i < 8 * bytesOf start t, lowBit (fileOf (fun i => zeroed memory t start.block (start.place + (i : Int))) (bytesOf start t)) i = .ok (decide (i < stop) && v i).toNat := by
  obtain ⟨k, block, place, number, done, waits⟩ := h
  have size : bytesOf start t = k + (t.used + 7) / 8 := by
    unfold bytesOf
    rw [show (t.out.place - start.place).toNat = k by omega]
    by_cases z : t.used > 0
    · rw [decide_eq_true z]; show k + 1 = _; omega
    · rw [decide_eq_false z]; show k + 0 = _; omega
  refine ⟨by omega, fun i hi => ?_⟩
  rw [fileOf_bit hi]
  (try simp only)
  unfold zeroed
  by_cases low : i < 8 * k
  · rw [if_neg (by omega), show decide (i < stop) = true from decide_eq_true (by omega), Bool.true_and]
    exact congrArg (fun b : Bool => Except.ok b.toNat) (done i low)
  · have here : i / 8 = k := by omega
    rw [if_pos ⟨block.symm, by rw [place, here]⟩, Nat.testBit_mod_two_pow, here, ← block, ← place]
    by_cases more : i % 8 < t.used
    · rw [ready' _ more, waits.bits _ more, show 8 * k + i % 8 = i by omega, decide_eq_true more, show decide (i < stop) = true from decide_eq_true (by omega)]
    · rw [decide_eq_false more, show decide (i < stop) = false from decide_eq_false (by omega), Bool.false_and, Bool.false_and]

/-- write_table_head(), and what write_indices() and write_with_care() write in front of the codes: there is nothing else. -/
theorem table_head {a : WriteTableHead.State} {start start' out : Pointer} {memory' : Memory} {w h n fuel : Nat} {v : Nat → Bool} (width : a.w = w) (height : a.h = h) (count : a.count = n)
    (sizes : 1 ≤ w ∧ w ≤ 8192 ∧ 1 ≤ h ∧ h ≤ 8192) (few : 1 ≤ n ∧ n ≤ 256) (before : Wrote start a.memory a.b 0 v) (used : a.b.used = 0) (enough : 2000 ≤ fuel) {s : Memory × Bits}
    (is : spill (WriteTableHead.run fuel a).memory (put (WriteTableHead.run fuel a).b 0 2) = s) (block : out.block = start'.block) (place : out.place - start'.place = s.2.out.place - start.place)
    (same : ∀ i : Nat, (i : Int) < s.2.out.place - start.place → memory' start'.block (start'.place + (i : Int)) = s.1 start.block (start.place + (i : Int))) :
    ∃ v' q, Wrote start' memory' (put { s.2 with out := out } 0 1) (q + 3) v' ∧ (put { s.2 with out := out } 0 1).used ≤ 8 ∧ TableHead v' a.colors w h (!(a.opaque != 0)).toNat n q := by
  obtain ⟨v1, q, wrote, low, front, table⟩ := WriteTableHead.written width height count sizes few before used enough
  have after := table.after
  have p1 := (wrote.put (x := 0) (c := 2) (by decide) (by omega)).spill (by rw [WriteLengths.put_total (by omega)]; omega)
  have low' : (spill (WriteTableHead.run fuel a).memory (put (WriteTableHead.run fuel a).b 0 2)).2.used ≤ 7 := seven _
  rw [is] at p1 low'
  have p2 := (p1.elsewhere block place same).put (x := 0) (c := 1) (by decide) (by show s.2.used + 1 ≤ 64; omega)
  have old : ∀ i < q, behind (q + 2) (behind q v1 0) 0 i = v1 i := fun i hi => by simp only [behind, show i < q + 2 by omega, hi, if_true]
  refine ⟨_, q, p2, by rw [WriteLengths.put_total (by show s.2.used + 1 < 2 ^ 32; omega)]; show s.2.used + 1 ≤ 8; omega, front.agree fun i hi => old i (by omega), table.agree old, ?_, Holds.new _ _ _ _⟩
  exact (Holds.new v1 q 2 0).keep (Nat.le_refl _) 0

/-! ## The whole file -/

/-- **The file of the way with a table of colors has the given picture**, or write_items() says that there is no room. -/
theorem table_lossless {a : WriteTableHead.State} {c : WriteIndexCodes.State} {r : FillRaw.State} {e : WriteItems.State} {start start' start'' out out' : Pointer} {w h n stride fuel : Nat} {v : Nat → Bool} {s : Memory × Bits}
    {item value pixels : Nat → Nat} (enough : 2000 ≤ fuel)
    -- The head
    (width : a.w = w) (height : a.h = h) (count : a.count = n) (sizes : 1 ≤ w ∧ w ≤ 8192 ∧ 1 ≤ h ∧ h ≤ 8192) (few : 1 ≤ n ∧ n ≤ 256) (words : ∀ i < n, a.colors i < 2 ^ 32)
    (before : Wrote start a.memory a.b 0 v) (used : a.b.used = 0) (is : spill (WriteTableHead.run fuel a).memory (put (WriteTableHead.run fuel a).b 0 2) = s)
    -- The codes, perhaps at another place
    (block : out.block = start'.block) (place : out.place - start'.place = s.2.out.place - start.place) (bits : c.b = put { s.2 with out := out } 0 1)
    (same : ∀ i : Nat, (i : Int) < s.2.out.place - start.place → c.memory start'.block (start'.place + (i : Int)) = s.1 start.block (start.place + (i : Int)))
    (symbols : ∀ i < 256, c.symbols i < 256) (weight : sumTo c.uses 280 < 2 ^ 32 - 1) (weight' : sumTo c.fars 40 < 2 ^ 32 - 1) (entries : r.table = (WriteIndexCodes.run fuel c).table)
    -- The items, perhaps at another place again
    (block' : out'.block = start''.block) (place' : out'.place - start''.place = (WriteIndexCodes.run fuel c).b.out.place - start'.place) (top : e.to = topOf (WriteIndexCodes.run fuel c).b out')
    (same' : ∀ i : Nat, (i : Int) < (WriteIndexCodes.run fuel c).b.out.place - start'.place → e.memory start''.block (start''.place + (i : Int)) = (WriteIndexCodes.run fuel c).memory start'.block (start'.place + (i : Int)))
    (table : ∀ j, Kind j → e.table j = (FillRaw.run fuel r).table j) (items : ∀ i < e.n, e.items i = 8 * item i) (some : 0 < e.n) (number : e.n + 4 < 2 ^ 32 ∧ e.n ≤ fuel) (room : 40 ≤ e.room ∧ e.room < 2 ^ 32)
    (counted : ∀ i < e.n, item i < 280 → c.uses (item i) ≠ 0) (counted' : ∀ i < e.n, 2072 ≤ item i → item i < 2112 → c.fars (item i - 2072) ≠ 0)
    -- What the items and the colors mean
    (goes : Goes item value (Vp8l.divRoundUp w (2 ^ widthBits n)) e.n (Vp8l.divRoundUp w (2 ^ widthBits n) * h)) (hint : a.opaque ≠ 0 ↔ ∀ r < h, ∀ x < w, pixels (r * stride + x) >>> 24 = 255)
    (bytes : ∀ k < Vp8l.divRoundUp w (2 ^ widthBits n) * h, value k < 256)
    (says : ∀ y < h, ∀ x < w, indexAt n w (fun k => c.symbols (value k)) x y < n ∧ a.colors (indexAt n w (fun k => c.symbols (value k)) x y) = pixels (y * stride + x)) :
    (WriteItems.run fuel e).result = 0 ∨ ((WriteItems.run fuel e).result = 1 ∧ (WriteItems.run fuel e).to.used ≤ 7 ∧ start''.place ≤ out'.place ∧ out'.place ≤ (WriteItems.run fuel e).to.out.place ∧
      (WriteItems.run fuel e).to.out.place + 8 ≤ out'.place + (e.room : Int) ∧
      Holding (pictureOf pixels stride w h) (fileOf (fun i => zeroed (WriteItems.run fuel e).memory (WriteItems.run fuel e).to start''.block (start''.place + (i : Int))) (bytesOf start'' (WriteItems.run fuel e).to))) := by
  obtain ⟨v1, q, wrote, low, head⟩ := table_head (memory' := c.memory) width height count sizes few before used enough is block place same
  rw [← bits] at wrote low
  obtain ⟨v2, stop1, g, there⟩ := WriteIndexCodes.written (a := c) (fuel := fuel) symbols weight weight' wrote (by omega) enough
  generalize WriteIndexCodes.run fuel c = u at entries place' top same' there
  -- The table has an entry for each item
  have filled : ∀ j, Kind j → e.table j = if 2113 ≤ j ∧ j < 2240 then entry (rawCode (j - 2112)) else u.table j := fun j kind => by
    rw [table j kind, FillRaw.filled (by omega) j, entries]
  have covers : Covers e.table item c.symbols g e.n := by
    refine ⟨fun i hi l => ?_, fun i hi l l' => ?_, fun i hi l l' => ?_, fun y one less => ?_⟩
    · exact (there.index _ l (counted i hi (by omega))).other (by rw [filled (item i) (.inl (by omega)), if_neg (by omega)])
    · have := there.length (item i - 256) (by omega) (by rw [show 256 + (item i - 256) = item i by omega]; exact counted i hi l')
      rw [show 256 + (item i - 256) = item i by omega] at this
      exact this.other (by rw [filled (item i) (.inl l'), if_neg (by omega)])
    · have := there.far (item i - 2072) (by omega) (counted' i hi l l')
      rw [show 2072 + (item i - 2072) = item i by omega] at this
      exact this.other (by rw [filled (item i) (.inr (.inl ⟨l, l'⟩)), if_neg (by omega)])
    · rw [filled (2112 + y) (.inr (.inr ⟨by omega, by omega⟩)), if_pos (by omega), show 2112 + y - 2112 = y by omega]
  have kinds := goes.kinds
  have each : ∀ i, ∃ p : Nat × (Nat → Bool), (i < e.n → Entry (e.table (item i)) p.1 p.2) ∧ (e.n ≤ i → p.1 = 0) := fun i => by
    by_cases hi : i < e.n
    · have : ∃ d y, Entry (e.table (item i)) d y := by
        rcases kinds i hi with l | ⟨l, l'⟩ | ⟨l, l'⟩
        · by_cases l' : item i < 256
          · obtain ⟨d, y, h, -⟩ := covers.index i hi l'; exact ⟨d, y, h⟩
          · obtain ⟨d, y, h, -⟩ := covers.length i hi (by omega) l; exact ⟨d, y, h⟩
        · obtain ⟨d, y, h, -⟩ := covers.far i hi l l'; exact ⟨d, y, h⟩
        · have small : ∀ y < 128, 1 ≤ y → ∃ d y', Entry (entry (rawCode y)) d y' := fun y less one => by
            obtain ⟨b1, b2, b3, b4⟩ := rawCode_is y less one
            exact ⟨_, _, entry_code (by rw [b1]; omega) (by rw [b1, b2]; exact b4)⟩
          rw [filled (item i) (.inr (.inr ⟨l, l'⟩)), if_pos ⟨l, l'⟩]; exact small _ (by omega) (by omega)
      obtain ⟨d, y, h⟩ := this
      exact ⟨(d, y), fun _ => h, fun no => absurd no (by omega)⟩
    · exact ⟨(0, fun _ => false), fun no => absurd no hi, fun _ => rfl⟩
  obtain ⟨p, each⟩ := Classical.skolem.mp each
  -- The bits of the items
  have moved := (there.wrote.elsewhere (memory' := e.memory) block' place' same').topped (show u.b.used ≤ 7 from there.used)
  have at' : topOf { u.b with out := out' } { u.b with out := out' }.out = e.to := by rw [top]; rfl
  rw [at'] at moved
  have nothing : Entry (atOffset e.table 16904) 0 fun _ => false := by
    rw [show (16904 : Nat) = 8 * 2113 from rfl, offset_is, filled 2113 (.inr (.inr ⟨by decide, by decide⟩)), if_pos (by decide)]
    exact (raw_entry (n := 0) (v := 0) (by decide) (by decide)).empty
  rcases WriteItems.written (a := e) (fuel := fuel) (c := fun i => (p i).1) (x := fun i => (p i).2) moved (by rw [top]; exact there.used) (fun i hi => by rw [items i hi]; rcases kinds i hi with l | l | l <;> omega)
    (fun i hi => by rw [items i hi, offset_is]; exact (each i).1 hi) (fun i hi => (each i).2 hi) nothing room number.1 number.2 with ⟨zero, -⟩ | ⟨one, used', ready', end', v3, all⟩
  · exact Or.inl zero
  have places : start''.place ≤ out'.place ∧ out'.place ≤ (WriteItems.run fuel e).to.out.place := by
    obtain ⟨k1, -, p1, n1, -⟩ := moved
    obtain ⟨k2, -, p2, n2, -⟩ := all.topped
    rw [top] at p1 n1
    have p1 : out'.place = start''.place + (k1 : Int) := p1
    have n1 : stop1 = 8 * k1 + u.b.used := n1
    omega
  rw [show e.to.out = out' by rw [top]; rfl] at end'
  refine Or.inr ⟨one, used', places.1, places.2, end', ?_⟩
  generalize WriteItems.run fuel e = t at used' ready' all ⊢
  obtain ⟨stop, values⟩ := file_bits all.topped used' (ready' some)
  have size := fileOf_size (fun i => zeroed t.memory t.to start''.block (start''.place + (i : Int))) (bytesOf start'' t.to)
  generalize fileOf (fun i => zeroed t.memory t.to start''.block (start''.place + (i : Int))) (bytesOf start'' t.to) = f at values size ⊢
  rw [← size] at values stop
  have after := there.after
  have total : stop1 ≤ stop1 + sumTo (fun i => (p i).1) e.n := Nat.le_add_right _ _
  have file : InFile f 0 0 (stop1 + sumTo (fun i => (p i).1) e.n) v3 := fun j _ hj => by
    rw [show 0 + (j - 0) = j by omega, values j (by omega), decide_eq_true hj, Bool.true_and]
  have old : ∀ i < q + 3, v3 i = v1 i := fun i hi => by rw [all.old i (by omega), there.old i hi]
  have codes := there.reads f (q + 3) (fun j h1 h2 => by
    have := file j (Nat.zero_le _) (by omega)
    rw [show q + 3 + (j - (q + 3)) = 0 + (j - 0) by omega, this, all.old j h2])
  rw [show q + 3 + (stop1 - (q + 3)) = stop1 by omega] at codes
  have shown : Shown f stop1 e.table item (fun i => (p i).1) (fun i => (p i).2) e.n := ⟨fun i hi => (each i).1 hi, fun i hi j hj => by
    have grow : sumTo (fun i => (p i).1) (i + 1) ≤ sumTo (fun i => (p i).1) e.n := sumTo_small (by omega)
    have next : sumTo (fun i => (p i).1) (i + 1) = sumTo (fun i => (p i).1) i + (p i).1 := rfl
    have hj' : j < (p i).1 := hj
    have := file (stop1 + sumTo (fun i => (p i).1) i + j) (Nat.zero_le _) (by omega)
    rw [show 0 + (stop1 + sumTo (fun i => (p i).1) i + j - 0) = stop1 + sumTo (fun i => (p i).1) i + j by omega] at this
    rw [this, all.each i hi j hj]⟩
  have image := goes.image shown covers there.empty symbols
  have small : (!(a.opaque != 0)).toNat ≤ 1 := by cases (!(a.opaque != 0)) <;> decide
  have hint' : (!(a.opaque != 0)).toNat = 0 ↔ ∀ r < h, ∀ x < w, pixels (r * stride + x) >>> 24 = 255 := by
    rw [← hint]
    by_cases z : a.opaque = 0
    · simp [z]
    · simp [z]
  obtain ⟨back, rules, bit⟩ := table_reads (value := fun k => c.symbols (value k)) (pixels := pixels) (stride := stride) file (head.agree old) sizes few small words (by omega) codes.1 codes.2 image (fun k hk => symbols _ (bytes k hk)) says
  have zeros : ∀ i, stop1 + sumTo (fun i => (p i).1) e.n ≤ i → i < 8 * f.size → lowBit f i = .ok 0 := fun i h1 h2 => by
    rw [values i h2, decide_eq_false (by omega), Bool.false_and]; rfl
  refine ⟨?_, ?_, _, back, stop.symm, zeros⟩
  · simp only [readVp8l, back, bind, Except.bind, pure, Except.pure]
  · have inputs : ∀ y < h, ∀ x < w, pixels (y * stride + x) < 2 ^ 32 := by
      intro y hy x hx
      obtain ⟨inside, atPixel⟩ := says y hy x hx
      rw [← atPixel]
      exact words _ inside
    have shown := alpha_shown_in inputs hint' small
    have rest := zero_bits (f := f) (i := stop1 + sumTo (fun i => (p i).1) e.n) (n := 8 * f.size - (stop1 + sumTo (fun i => (p i).1) e.n)) fun j hj => zeros _ (by omega) (by omega)
    simp only [Webp.strictVp8l, back, bind, Except.bind, pure, Except.pure, show (pictureOf pixels stride w h).h = h from rfl, show (pictureOf pixels stride w h).w = w from rfl, rules, bit, shown, rule, decide_true, if_true, stop, rest]

end Kotsubu.Spec.Writer.Followed
