import Spec.WriterTableWhole
import Spec.WriterSymbols

/-! # A file with a table of colors, as the C functions write it

write_index_head(), write_index_start() and write_last_items() write a whole file with a table of colors, one after the other. This is
what `table_file` says about them: a reader gets the given picture. These things have to be true for it, and are about other functions:
- Each pixel has an index, and the table has its color at the place that `ranks` gives for this index (index_pixels(), sort_colors()).
- The items stand for the indices (find_drawing_tokens()), and `uses` counts them. `CountItems.counts` says so for count_items().
- Between two of the functions, the file can move, but its bytes stay the same. -/

namespace Kotsubu.Spec.Writer.Followed

open Vp8l (widthBits)

namespace WriteIndexHead

/-- What write_table_head() gets -/
def headOf (a : State) : WriteTableHead.State := { a.writeTableHead with b := a.b, w := a.w, h := a.h, «opaque» := a.«opaque», colors := a.colors, count := a.count, memory := a.memory }

/-- Behind write_table_head() -/
def begun (fuel : Nat) (s : State) : State :=
  let s := { s with writeTableHead := WriteTableHead.run fuel (headOf s) }
  let s := { s with memory := s.writeTableHead.memory }
  let s := { s with b := s.writeTableHead.b }
  { s with i := 0 }

def finish (s : State) : State := { s with memory := (spill s.memory (put s.b 0 2)).1, b := (spill s.memory (put s.b 0 2)).2 }

theorem run_is (fuel : Nat) (a : State) : run fuel a = finish (loop fuel more1 (step1 fuel) (begun fuel a)) := rfl

/-- **write_index_head() writes the head and two zeros behind it, and gives each index its new number.** -/
theorem written {a : State} {b fuel : Nat} (bits : a.bits = b) (which : b = 1 ∨ b = 2 ∨ b = 4 ∨ b = 8) (small : ∀ i < 2 ^ b, a.ranks i < 2 ^ b) (bytes : ∀ i, a.symbols i < 256) (enough : 256 ≤ fuel) :
    spill (WriteTableHead.run fuel (headOf a)).memory (put (WriteTableHead.run fuel (headOf a)).b 0 2) = ((run fuel a).memory, (run fuel a).b) ∧
      (∀ i, (run fuel a).symbols i < 256) ∧ ∀ i < 256, ∃ x, Joined a.ranks b i 8 x ∧ (run fuel a).symbols i = x % 256 := by
  have b1 : (begun fuel a).memory = (WriteTableHead.run fuel (headOf a)).memory ∧ (begun fuel a).b = (WriteTableHead.run fuel (headOf a)).b := ⟨rfl, rfl⟩
  have b2 : (begun fuel a).ranks = a.ranks ∧ (begun fuel a).bits = a.bits ∧ (begun fuel a).symbols = a.symbols ∧ (begun fuel a).i = 0 := ⟨rfl, rfl, rfl, rfl⟩
  rw [run_is, ← b1.1, ← b1.2]
  generalize begun fuel a = d at b2 ⊢
  obtain ⟨r, t, y, i⟩ := b2
  have all := loop_keeps (more := more1) (step := step1 fuel)
    (fun s => (s.memory = d.memory ∧ s.b = d.b ∧ s.ranks = d.ranks ∧ s.bits = d.bits) ∧ (∀ i, s.symbols i < 256) ∧ ∃ k : Nat, s.i = k ∧ k ≤ 256 ∧ ∀ i < k, ∃ x, Joined a.ranks b i 8 x ∧ s.symbols i = x % 256)
    (fun s => (256 - s.i).toNat) (by
    rintro s ⟨rest, low, k, now, less, done⟩ m
    simp only [more1, decide_eq_true_eq] at m
    have number : (s.i % 2 ^ 32).toNat = k := by omega
    obtain ⟨x, joined, result⟩ := SortedSymbol.joined (a := { s.sortedSymbol with symbol := (s.i % 2 ^ 32).toNat, ranks := s.ranks, bits := s.bits }) (b := b) (fuel := fuel) (by show s.bits = _; rw [rest.2.2.2, t, bits]) which
      (fun i hi => by show s.ranks i < _; rw [rest.2.2.1, r]; exact small i hi) (by show (s.i % 2 ^ 32).toNat < 256; omega) (by omega)
    have joined : Joined s.ranks b (s.i % 2 ^ 32).toNat 8 x := joined
    rw [rest.2.2.1, r, number] at joined
    have symbols : ∀ j, (step1 fuel s).symbols j = if j = k then x % 256 % 2 ^ 8 else s.symbols j := fun j => by
      rw [← result, show k = s.i.toNat by omega]; rfl
    refine ⟨⟨rest, fun j => ?_, k + 1, by show s.i + 1 = _; omega, by omega, fun j hj => ?_⟩, by show (256 - (s.i + 1)).toNat < _; omega⟩
    · rw [symbols]
      by_cases e : j = k
      · rw [if_pos e]; omega
      · rw [if_neg e]; exact low j
    · rw [symbols]
      by_cases e : j = k
      · subst e; rw [if_pos rfl]; exact ⟨x, joined, by omega⟩
      · rw [if_neg e]; exact done j (by omega))
    fuel d ⟨⟨rfl, rfl, rfl, rfl⟩, by rw [y]; exact bytes, 0, i, by omega, fun i hi => absurd hi (Nat.not_lt_zero i)⟩ (by rw [i]; show (256 - (0 : Int)).toNat ≤ _; omega)
  generalize loop fuel more1 (step1 fuel) d = s at all ⊢
  obtain ⟨⟨rest, low, k, now, less, done⟩, stop⟩ := all
  simp only [more1, decide_eq_false_iff_not] at stop
  obtain rfl : k = 256 := by omega
  refine ⟨?_, low, done⟩
  show _ = ((spill s.memory (put s.b 0 2)).1, (spill s.memory (put s.b 0 2)).2)
  rw [rest.1, rest.2.1]

end WriteIndexHead

namespace WriteIndexStart

/-- What write_index_codes() and fill_raw() get -/
def codesOf (c : State) : WriteIndexCodes.State := { c.writeIndexCodes with b := put c.b 0 1, uses := c.uses, fars := fun j => c.uses (2072 + j), symbols := c.symbols, table := c.table, memory := c.memory }

def rawOf (fuel : Nat) (c : State) : FillRaw.State := { c.fillRaw with uses := c.uses, table := (WriteIndexCodes.run fuel (codesOf c)).table }

theorem run_is (fuel : Nat) (c : State) : (run fuel c).memory = (WriteIndexCodes.run fuel (codesOf c)).memory ∧ (run fuel c).b = (WriteIndexCodes.run fuel (codesOf c)).b ∧
    (run fuel c).table = (FillRaw.run fuel (rawOf fuel c)).table := ⟨rfl, rfl, rfl⟩

end WriteIndexStart

namespace WriteLastItems

/-- What write_items() gets -/
def itemsOf (e : State) : WriteItems.State := { e.writeItems with to := topOf e.b e.to, room := e.room, table := e.table, items := e.items, n := e.n, memory := e.memory }

/-- Behind write_items() -/
def finish (s : State) : State :=
  if (!(s.writeItems.result != 0)) then
    { s with result := ((-1) % 2 ^ 32).toNat }
  else
    let s := { s with memory := s.t.out.store s.memory 1 ((Int.bmod (((((((s.t.out.read s.memory 0) : Nat) : Int) % 2 ^ 32).toNat &&& ((((1 : Int) * 2 ^ s.t.used) - 1) % 2 ^ 32).toNat) : Nat) : Int) (2 ^ 32)) % 2 ^ 8).toNat }
    { s with result := ((((s.t.out.place - s.to.place) % 2 ^ 32).toNat + (decide (s.t.used > 0)).toNat) % 2 ^ 32) }

theorem run_is {e : State} (fuel : Nat) (low : e.b.used ≤ 7) :
    ∃ t, run fuel e = finish { e with t := (WriteItems.run fuel (itemsOf e)).to, writeItems := WriteItems.run fuel (itemsOf e), memory := (WriteItems.run fuel (itemsOf e)).memory, result := t } := by
  have top : ({ out := e.to, bits := ((if (e.b.used != 0) then ((e.b.bits <<< ((64 + (2 ^ 32 - e.b.used)) % 2 ^ 32)) % 2 ^ 64) else 0) : Nat), used := e.b.used } : Top) = topOf e.b e.to := by
    unfold topOf
    by_cases z : e.b.used = 0
    · simp [z]
    · have shift : (64 + (2 ^ 32 - e.b.used)) % 2 ^ 32 = 64 - e.b.used := by omega
      rw [shift, if_pos (by simpa using z), if_pos z]
  refine ⟨e.result, ?_⟩
  unfold itemsOf
  rw [← top]
  rfl

/-- The last byte keeps only the bits that count. -/
theorem last_byte {memory : Memory} {t : Top} (used : t.used ≤ 7) :
    t.out.store memory 1 ((Int.bmod (((((((t.out.read memory 0) : Nat) : Int) % 2 ^ 32).toNat &&& ((((1 : Int) * 2 ^ t.used) - 1) % 2 ^ 32).toNat) : Nat) : Int) (2 ^ 32)) % 2 ^ 8).toNat = zeroed memory t := by
  have mask : ((((1 : Int) * 2 ^ t.used) - 1) % 2 ^ 32).toNat = 2 ^ t.used - 1 := (by decide : ∀ u < 8, ((((1 : Int) * 2 ^ u) - 1) % 2 ^ 32).toNat = 2 ^ u - 1) _ (by omega)
  have value : t.out.read memory 0 = memory t.out.block t.out.place := by show memory t.out.block (t.out.place + 0) = _; rw [Int.add_zero]
  have divides : 2 ^ t.used ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 (by omega)
  have low : ∀ y, y % 2 ^ t.used < 2 ^ 8 := fun y => Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) (by omega))
  have number : ((Int.bmod (((((((t.out.read memory 0) : Nat) : Int) % 2 ^ 32).toNat &&& ((((1 : Int) * 2 ^ t.used) - 1) % 2 ^ 32).toNat) : Nat) : Int) (2 ^ 32)) % 2 ^ 8).toNat = memory t.out.block t.out.place % 2 ^ t.used := by
    have word : (((memory t.out.block t.out.place : Nat) : Int) % 2 ^ 32).toNat = memory t.out.block t.out.place % 2 ^ 32 := by omega
    rw [mask, value, Nat.and_two_pow_sub_one_eq_mod, word, Nat.mod_mod_of_dvd _ divides]
    have h := low (memory t.out.block t.out.place)
    generalize memory t.out.block t.out.place % 2 ^ t.used = z at h
    rw [Int.bmod_def]; split <;> omega
  rw [number]
  funext block at'
  simp only [Pointer.store, zeroed]
  by_cases e : block = t.out.block ∧ at' = t.out.place
  · obtain ⟨rfl, rfl⟩ := e
    have h := low (memory t.out.block t.out.place)
    rw [if_pos ⟨rfl, Int.le_refl _, by omega⟩, if_pos ⟨rfl, rfl⟩, show 8 * (t.out.place - t.out.place).toNat = 0 by omega, Nat.shiftRight_zero, Nat.mod_eq_of_lt h]
  · rw [if_neg e, if_neg (by omega)]

end WriteLastItems

theorem sumTo_behind (f : Nat → Nat) (n : Nat) : ∀ m, sumTo f (n + m) = sumTo f n + sumTo (fun j => f (n + j)) m := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih => show sumTo f (n + m) + f (n + m) = sumTo f n + (sumTo (fun j => f (n + j)) m + f (n + m)); rw [ih]; omega

/-! ## What the search for copies promises

CBMC can only look at one item and at the next one. So its promise is about any item that a token begins at. -/

/-- One step of `Goes`: a token begins at item i and pixel p, and the next one at item j and pixel q. -/
def Step (item value : Nat → Nat) (w i p j q : Nat) : Prop :=
  (item i = value p ∧ value p < 256 ∧ j = i + 1 ∧ q = p + 1) ∨
    ∃ length code, (1 ≤ length ∧ length ≤ 4096) ∧ (1 ≤ code ∧ code ≤ 2 ^ 20) ∧ (∀ k < countOf length, item (i + k) = itemOf length 256 k) ∧ (∀ k < countOf code, item (i + countOf length + k) = itemOf code 2072 k) ∧
      Vp8l.distanceOf w code ≤ p ∧ (∀ k < length, value (p + k) = value (p + k - Vp8l.distanceOf w code)) ∧ j = i + countOf length + countOf code ∧ q = p + length

theorem Step.goes {item value : Nat → Nat} {w i p j q : Nat} (step : Step item value w i p j q) (before : Goes item value w i p) : Goes item value w j q := by
  rcases step with ⟨is, small, e, e'⟩ | ⟨length, code, long, far, says, says', inside, same, e, e'⟩
  · rw [e, e']; exact .one before is small
  · rw [e, e']; exact .copy before long far says says' inside same

theorem Step.more {item value : Nat → Nat} {w i p j q : Nat} (step : Step item value w i p j q) : i < j := by
  rcases step with ⟨_, _, e, _⟩ | ⟨length, code, long, _, _, _, _, _, e, _⟩
  · omega
  · have : countOf length = 1 + (followBits (length - 1) + 5) / 6 := by
      have := count_is ⟨⟩ ⟨⟩ (y := length - 1) (by omega)
      rwa [show length - 1 + 1 = length by omega] at this
    omega

/-- **If each token leads to the next one, or to the end, all of them lead to the last pixel.** -/
theorem goes_of_steps {item value : Nat → Nat} {w n all : Nat} {start : Nat → Prop} {pixel : Nat → Nat} (some : 0 < n) (first : start 0 ∧ pixel 0 = 0)
    (steps : ∀ i < n, start i → ∃ j q, Step item value w i (pixel i) j q ∧ ((j = n ∧ q = all) ∨ (j < n ∧ start j ∧ pixel j = q))) : Goes item value w n all := by
  have go : ∀ left i, n - i ≤ left → i < n → start i → Goes item value w i (pixel i) → Goes item value w n all := by
    intro left
    induction left with
    | zero => intro i h l; omega
    | succ left ih =>
      intro i h l s before
      obtain ⟨j, q, step, next⟩ := steps i l s
      have more := step.more
      rcases next with ⟨rfl, rfl⟩ | ⟨l', s', rfl⟩
      · exact step.goes before
      · exact ih j (by omega) l' s' (step.goes before)
  exact go n 0 (by omega) some first.1 (by rw [first.2]; exact .start)

/-- If two calls count one part behind the other, all of it is counted. -/
theorem times_parts (key : Nat → Nat) (n m j : Nat) : timesOf key (n + m) j = timesOf key n j + timesOf (fun i => key (n + i)) m j := sumTo_behind _ n m

/-- **The three functions write a file with the given picture**, or the last one says that there is no room. -/
theorem table_file {a : WriteIndexHead.State} {c : WriteIndexStart.State} {e : WriteLastItems.State} {start start' start'' out : Pointer} {w h n stride fuel : Nat} {v : Nat → Bool} {item value pixels : Nat → Nat} (enough : 2000 ≤ fuel)
    -- write_index_head() gets a table of n colors, and the new place of each one.
    (width : a.w = w) (height : a.h = h) (count : a.count = n) (sizes : 1 ≤ w ∧ w ≤ 8192 ∧ 1 ≤ h ∧ h ≤ 8192) (few : 1 ≤ n ∧ n ≤ 256) (words : ∀ i, a.colors i < 2 ^ 32) (bits : a.bits = ((8 / 2 ^ widthBits n : Nat) : Int))
    (ranks : ∀ i < 2 ^ (8 / 2 ^ widthBits n), a.ranks i < 2 ^ (8 / 2 ^ widthBits n)) (bytes : ∀ i, a.symbols i < 256) (before : Wrote start a.memory a.b 0 v) (used : a.b.used = 0)
    -- write_index_start() goes on behind it, perhaps at another place.
    (block : out.block = start'.block) (place : out.place - start'.place = (WriteIndexHead.run fuel a).b.out.place - start.place) (next : c.b = { (WriteIndexHead.run fuel a).b with out := out })
    (same : ∀ i : Nat, (i : Int) < (WriteIndexHead.run fuel a).b.out.place - start.place → c.memory start'.block (start'.place + (i : Int)) = (WriteIndexHead.run fuel a).memory start.block (start.place + (i : Int)))
    (symbols : c.symbols = (WriteIndexHead.run fuel a).symbols) (counted : ∀ j < 4096, c.uses j = timesOf item e.n j)
    -- write_last_items() goes on behind that, perhaps at another place again.
    (block' : e.to.block = start''.block) (place' : e.to.place - start''.place = (WriteIndexStart.run fuel c).b.out.place - start'.place)
    (next' : e.b.bits = (WriteIndexStart.run fuel c).b.bits ∧ e.b.used = (WriteIndexStart.run fuel c).b.used)
    (same' : ∀ i : Nat, (i : Int) < (WriteIndexStart.run fuel c).b.out.place - start'.place → e.memory start''.block (start''.place + (i : Int)) = (WriteIndexStart.run fuel c).memory start'.block (start'.place + (i : Int)))
    (table : ∀ j, Kind j → e.table j = (WriteIndexStart.run fuel c).table j) (items : ∀ i < e.n, e.items i = 8 * item i) (some : 0 < e.n) (number : e.n + 4 < 2 ^ 32 ∧ e.n ≤ fuel) (room : 40 ≤ e.room ∧ e.room < 2 ^ 32)
    -- What the items, the indices and the colors mean
    (goes : Goes item value (Vp8l.divRoundUp w (2 ^ widthBits n)) e.n (Vp8l.divRoundUp w (2 ^ widthBits n) * h)) (hint : a.opaque ≠ 0 ↔ ∀ r < h, ∀ x < w, pixels (r * stride + x) >>> 24 = 255) (small : ∀ k < Vp8l.divRoundUp w (2 ^ widthBits n) * h, value k < 256)
    (says : ∀ y < h, ∀ x < w, a.ranks (indexAt n w value x y) < n ∧ a.colors (a.ranks (indexAt n w value x y)) = pixels (y * stride + x)) (words' : ∀ j, pixels j < 2 ^ 32) :
    (WriteLastItems.run fuel e).result = 2 ^ 32 - 1 ∨
      Holding (pictureOf pixels stride w h) (fileOf (fun i => (WriteLastItems.run fuel e).memory start''.block (start''.place + (i : Int))) ((e.to.place - start''.place).toNat + (WriteLastItems.run fuel e).result)) := by
  have which : 8 / 2 ^ widthBits n = 1 ∨ 8 / 2 ^ widthBits n = 2 ∨ 8 / 2 ^ widthBits n = 4 ∨ 8 / 2 ^ widthBits n = 8 := by
    unfold widthBits; split; · decide
    split; · decide
    split <;> decide
  have together : 8 / (8 / 2 ^ widthBits n) = 2 ^ widthBits n := by
    unfold widthBits; split; · decide
    split; · decide
    split <;> decide
  obtain ⟨head, low, joined⟩ := WriteIndexHead.written bits which ranks bytes (fuel := fuel) (by omega)
  obtain ⟨s1, s2, s3⟩ := WriteIndexStart.run_is fuel c
  rw [s2] at place' next'
  rw [s1, s2] at same'
  rw [s3] at table
  rw [← symbols] at low joined
  have kinds := goes.kinds
  have less : ∀ i < e.n, item i < 4096 := fun i hi => by rcases kinds i hi with l | l | l <;> omega
  have weight : ∀ m ≤ 4096, sumTo c.uses m ≤ e.n := fun m hm => by rw [sumTo_same fun j hj => counted j (by omega)]; exact times_sum item e.n m
  have used' : ∀ i < e.n, c.uses (item i) ≠ 0 := fun i hi => by rw [counted _ (less i hi)]; have := times_some (key := item) hi; omega
  have index : ∀ y < h, ∀ x < w, indexAt n w (fun k => c.symbols (value k)) x y = a.ranks (indexAt n w value x y) := fun y hy x hx => by
    unfold indexAt
    let row := Vp8l.divRoundUp w (2 ^ widthBits n)
    have column : x / 2 ^ widthBits n < row := by
      unfold row Vp8l.divRoundUp widthBits
      split
      · omega
      split
      · omega
      split <;> omega
    have inside : y * row + x / 2 ^ widthBits n < row * h := calc
      _ < (y + 1) * row := by rw [Nat.succ_mul]; omega
      _ ≤ h * row := Nat.mul_le_mul_right _ hy
      _ = row * h := Nat.mul_comm _ _
    obtain ⟨z, join, is⟩ := joined _ (small _ inside)
    dsimp only [row] at is join
    simp only [is]
    exact parts_join which ranks join (by rw [together]; exact Nat.mod_lt _ (Nat.two_pow_pos _))
  have short : (WriteIndexCodes.run fuel (WriteIndexStart.codesOf c)).b.used ≤ 7 := by
    have := table_head (a := WriteIndexHead.headOf a) (memory' := c.memory) width height count sizes few before used enough head block place same
    obtain ⟨v1, q, wrote, low1, -⟩ := this
    have wrote : Wrote start' c.memory (put c.b 0 1) (q + 3) v1 := by rw [next]; exact wrote
    have low1 : (put c.b 0 1).used ≤ 8 := by rw [next]; exact low1
    obtain ⟨_, _, _, there⟩ := WriteIndexCodes.written (a := WriteIndexStart.codesOf c) (fuel := fuel) (fun i _ => low i) (by have := weight 280 (by omega); show sumTo c.uses 280 < _; omega)
      (by have h1 := weight 2112 (by omega); have h2 : sumTo c.uses 2112 = _ := sumTo_behind c.uses 2072 40; show sumTo (fun j => c.uses (2072 + j)) 40 < _; omega) wrote (show (put c.b 0 1).used ≤ 24 by omega) enough
    exact there.used
  have top : topOf e.b e.to = topOf (WriteIndexCodes.run fuel (WriteIndexStart.codesOf c)).b e.to := by unfold topOf; rw [next'.1, next'.2]
  obtain ⟨old, run⟩ := WriteLastItems.run_is (e := e) fuel (by rw [next'.2]; exact short)
  have whole := table_lossless (a := WriteIndexHead.headOf a) (c := WriteIndexStart.codesOf c) (r := WriteIndexStart.rawOf fuel c) (e := WriteLastItems.itemsOf e) (start := start) (start' := start') (start'' := start'') (out := out) (out' := e.to)
    (item := item) (value := value) (pixels := pixels) (stride := stride) enough width height count sizes few words before used head block place (by show put c.b 0 1 = _; rw [next]) same low
    (by have := weight 280 (by omega); show sumTo c.uses 280 < _; omega) (by have h1 := weight 2112 (by omega); have h2 : sumTo c.uses 2112 = _ := sumTo_behind c.uses 2072 40; show sumTo (fun j => c.uses (2072 + j)) 40 < _; omega) rfl
    block' place' top same' table items some number room (fun i hi _ => used' i hi) (fun i hi l l' => by show c.uses (2072 + (item i - 2072)) ≠ 0; rw [show 2072 + (item i - 2072) = item i by omega]; exact used' i hi)
    goes hint (fun y hy x hx => by
      have := says y hy x hx
      show indexAt n w (fun k => c.symbols (value k)) x y < n ∧ a.colors (indexAt n w (fun k => c.symbols (value k)) x y) = _
      rw [index y hy x hx]; exact this) words'
  rw [run]
  generalize WriteItems.run fuel (WriteLastItems.itemsOf e) = t at whole ⊢
  rcases whole with zero | ⟨one, used7, p1, p2, p3, holding⟩
  · left; unfold WriteLastItems.finish; simp only [zero]; rfl
  · right
    have p3 : t.to.out.place + 8 ≤ e.to.place + (e.room : Int) := p3
    have finished : WriteLastItems.finish { e with t := t.to, writeItems := t, memory := t.memory, result := old } =
        { e with t := t.to, writeItems := t, memory := zeroed t.memory t.to, result := ((((t.to.out.place - e.to.place) % 2 ^ 32).toNat + (decide (t.to.used > 0)).toNat) % 2 ^ 32) } := by
      unfold WriteLastItems.finish
      simp only [one, show (!((1 : Int) != 0)) = false from rfl, Bool.false_eq_true, if_false, WriteLastItems.last_byte used7]
    rw [finished]
    have size : (e.to.place - start''.place).toNat + (((t.to.out.place - e.to.place) % 2 ^ 32).toNat + (decide (t.to.used > 0)).toNat) % 2 ^ 32 = bytesOf start'' t.to := by
      unfold bytesOf
      have : (decide (t.to.used > 0)).toNat ≤ 1 := by cases decide (t.to.used > 0) <;> decide
      omega
    show Holding _ (fileOf _ ((e.to.place - start''.place).toNat + (((t.to.out.place - e.to.place) % 2 ^ 32).toNat + (decide (t.to.used > 0)).toNat) % 2 ^ 32))
    rw [size]
    exact holding

end Kotsubu.Spec.Writer.Followed
