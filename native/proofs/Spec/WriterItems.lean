import Spec.WriterTop

/-! # write_items() writes the bits of all items

`WriteItems.run` is the C function write_items() in native/vp8l-any.c. An item is the place of an entry in a table. The function takes
four of them at once, and writes their bits together if they fit into the word, or else one by one. The last ones can be fewer than
four: the others then become items without any bits. Here is that the output has the bits of all entries, one behind the other. -/

namespace Kotsubu.Spec.Writer.Followed.WriteItems

/-- Add an entry to the word, and write complete bytes. -/
def one (fuel : Nat) (s : State) (e : Nat) : State :=
  let s := { s with bits := ((down s.bits e) ||| e) }
  let s := { s with used := ((s.used + (e &&& 63)) % 2 ^ 64) }
  let s := { s with putEight := PutEight.run fuel { s.putEight with out := s.out, x := (rolled 64 s.bits s.used), memory := s.memory } }
  let s := { s with memory := s.putEight.memory }
  let s := { s with out := (s.out.move (Int.bmod (((s.used >>> 3) : Nat) : Int) (2 ^ 64))) }
  { s with used := (s.used &&& 7) }

/-- Four entries that fit into the word together -/
def together (fuel : Nat) (s : State) : State :=
  let s := { s with bits := ((down ((down ((down ((down s.bits s.a_) ||| s.a_) s.b_) ||| s.b_) s.c_) ||| s.c_) s.d_) ||| s.d_) }
  let s := { s with used := ((s.used + s.sum_) % 2 ^ 64) }
  let s := { s with putEight := PutEight.run fuel { s.putEight with out := s.out, x := (rolled 64 s.bits s.used), memory := s.memory } }
  let s := { s with memory := s.putEight.memory }
  let s := { s with out := (s.out.move (Int.bmod (((s.used >>> 3) : Nat) : Int) (2 ^ 64))) }
  { s with used := (s.used &&& 7) }

/-- `FOUR`, as lean.mjs translates it. The items are in `k_`. -/
def four (fuel : Nat) (s : State) : State :=
  let s := { s with a_ := (atOffset s.table ((s.k_ &&& 65535) % 2 ^ 32)) }
  let s := { s with b_ := (atOffset s.table (((s.k_ >>> 16) &&& 65535) % 2 ^ 32)) }
  let s := { s with c_ := (atOffset s.table (((s.k_ >>> 32) &&& 65535) % 2 ^ 32)) }
  let s := { s with d_ := (atOffset s.table ((s.k_ >>> 48) % 2 ^ 32)) }
  let s := { s with sum_ := (((((((s.a_ + s.b_) % 2 ^ 64) + s.c_) % 2 ^ 64) + s.d_) % 2 ^ 64) &&& 255) }
  let s := if (((decide (s.sum_ ≤ 51)).toNat : Int) != 0) then
      let s := { s with bits := ((down ((down ((down ((down s.bits s.a_) ||| s.a_) s.b_) ||| s.b_) s.c_) ||| s.c_) s.d_) ||| s.d_) }
      let s := { s with used := ((s.used + s.sum_) % 2 ^ 64) }
      let s := { s with putEight := PutEight.run fuel { s.putEight with out := s.out, x := (rolled 64 s.bits s.used), memory := s.memory } }
      let s := { s with memory := s.putEight.memory }
      let s := { s with out := (s.out.move (Int.bmod (((s.used >>> 3) : Nat) : Int) (2 ^ 64))) }
      let s := { s with used := (s.used &&& 7) }
      s
    else
      let s := { s with bits := ((down s.bits s.a_) ||| s.a_) }
      let s := { s with used := ((s.used + (s.a_ &&& 63)) % 2 ^ 64) }
      let s := { s with putEight := PutEight.run fuel { s.putEight with out := s.out, x := (rolled 64 s.bits s.used), memory := s.memory } }
      let s := { s with memory := s.putEight.memory }
      let s := { s with out := (s.out.move (Int.bmod (((s.used >>> 3) : Nat) : Int) (2 ^ 64))) }
      let s := { s with used := (s.used &&& 7) }
      let s := { s with bits := ((down s.bits s.b_) ||| s.b_) }
      let s := { s with used := ((s.used + (s.b_ &&& 63)) % 2 ^ 64) }
      let s := { s with putEight := PutEight.run fuel { s.putEight with out := s.out, x := (rolled 64 s.bits s.used), memory := s.memory } }
      let s := { s with memory := s.putEight.memory }
      let s := { s with out := (s.out.move (Int.bmod (((s.used >>> 3) : Nat) : Int) (2 ^ 64))) }
      let s := { s with used := (s.used &&& 7) }
      let s := { s with bits := ((down s.bits s.c_) ||| s.c_) }
      let s := { s with used := ((s.used + (s.c_ &&& 63)) % 2 ^ 64) }
      let s := { s with putEight := PutEight.run fuel { s.putEight with out := s.out, x := (rolled 64 s.bits s.used), memory := s.memory } }
      let s := { s with memory := s.putEight.memory }
      let s := { s with out := (s.out.move (Int.bmod (((s.used >>> 3) : Nat) : Int) (2 ^ 64))) }
      let s := { s with used := (s.used &&& 7) }
      let s := { s with bits := ((down s.bits s.d_) ||| s.d_) }
      let s := { s with used := ((s.used + (s.d_ &&& 63)) % 2 ^ 64) }
      let s := { s with putEight := PutEight.run fuel { s.putEight with out := s.out, x := (rolled 64 s.bits s.used), memory := s.memory } }
      let s := { s with memory := s.putEight.memory }
      let s := { s with out := (s.out.move (Int.bmod (((s.used >>> 3) : Nat) : Int) (2 ^ 64))) }
      let s := { s with used := (s.used &&& 7) }
      s
  s

/-- The entries of these items, and how many bits they have -/
def entered (s : State) : State :=
  let s := { s with a_ := (atOffset s.table ((s.k_ &&& 65535) % 2 ^ 32)) }
  let s := { s with b_ := (atOffset s.table (((s.k_ >>> 16) &&& 65535) % 2 ^ 32)) }
  let s := { s with c_ := (atOffset s.table (((s.k_ >>> 32) &&& 65535) % 2 ^ 32)) }
  let s := { s with d_ := (atOffset s.table ((s.k_ >>> 48) % 2 ^ 32)) }
  { s with sum_ := (((((((s.a_ + s.b_) % 2 ^ 64) + s.c_) % 2 ^ 64) + s.d_) % 2 ^ 64) &&& 255) }

/-- The entries one by one -/
def apart (fuel : Nat) (s : State) : State := one fuel (one fuel (one fuel (one fuel s s.a_) s.b_) s.c_) s.d_

set_option maxHeartbeats 1000000 in
theorem apart_is (fuel : Nat) (s : State) : four fuel s = if (((decide ((entered s).sum_ ≤ 51)).toNat : Int) != 0) then together fuel (entered s) else apart fuel (entered s) := rfl

/-- The next four items as a number -/
def next (s : State) : Nat := partsOf 16 4 (fun «array index» => s.items (s.i + «array index»))

theorem step1_is (fuel : Nat) (s : State) : step1 fuel s =
    let s := four fuel { s with k := next s, k_ := next s }
    { s with i := ((s.i + 4) % 2 ^ 32) } := rfl

/-- The variables before the loop -/
def begun (s : State) : State :=
  { s with out := s.to.out, last := (s.to.out.move ((((s.room + (2 ^ 32 - 40)) % 2 ^ 32) : Nat) : Int)), bits := s.to.bits, used := s.to.used, k := unknown "write_items.k", i := 0 }

/-- A number whose lowest parts are the r items that are left, and the others have no bits -/
def filled (k some : Nat) : Nat := (k &&& some) ||| (4758125609551938056 &&& (2 ^ 64 - 1 - some))

def someOf (r : Nat) : Nat := ((((1 <<< ((16 * r) % 2 ^ 32)) % 2 ^ 64) + (2 ^ 64 - 1)) % 2 ^ 64)

/-- The end -/
def close (s : State) : State := { s with to := ({ out := s.out, bits := s.bits, used := s.used } : Top), result := s.done }

/-- After the loop -/
def finish (fuel : Nat) (s : State) : State :=
  let s := { s with done := (((decide (((s.n + (2 ^ 32 - s.i)) % 2 ^ 32) < 4)) && (decide (s.out.place ≤ s.last.place))).toNat : Int) }
  let s := if ((s.done != 0) && (decide (s.i < s.n))) then
      let s := { s with some := someOf ((s.n + (2 ^ 32 - s.i)) % 2 ^ 32) }
      let s := { s with nothing := 4758125609551938056 }
      let s := { s with k := next s }
      four fuel { s with k_ := ((s.k &&& s.some) ||| (s.nothing &&& (2 ^ 64 - 1 - s.some))) }
    else
      s
  close s

theorem run_is (fuel : Nat) (a : State) : run fuel a = finish fuel (loop fuel more1 (step1 fuel) (begun a)) := rfl

/-- One to three items are left. -/
theorem finish_some (fuel : Nat) {s : State} {r : Nat} (left : (s.n + (2 ^ 32 - s.i)) % 2 ^ 32 = r) (few : r < 4) (place : s.out.place ≤ s.last.place) (some : s.i < s.n) :
    finish fuel s = close (four fuel { s with done := 1, some := someOf r, nothing := 4758125609551938056, k := next s, k_ := filled (next s) (someOf r) }) := by
  have done : (((decide (((s.n + (2 ^ 32 - s.i)) % 2 ^ 32) < 4)) && (decide (s.out.place ≤ s.last.place))).toNat : Int) = 1 := by rw [left, decide_eq_true few, decide_eq_true place]; rfl
  subst left
  unfold finish
  rw [done]
  have yes : (((1 : Int) != 0) && decide (s.i < s.n)) = true := by rw [decide_eq_true some]; rfl
  exact congrArg close (if_pos yes)

/-- No item is left. -/
theorem finish_none (fuel : Nat) {s : State} (left : (s.n + (2 ^ 32 - s.i)) % 2 ^ 32 < 4) (place : s.out.place ≤ s.last.place) (none : ¬ s.i < s.n) : finish fuel s = close { s with done := 1 } := by
  have done : (((decide (((s.n + (2 ^ 32 - s.i)) % 2 ^ 32) < 4)) && (decide (s.out.place ≤ s.last.place))).toNat : Int) = 1 := by rw [decide_eq_true left, decide_eq_true place]; rfl
  unfold finish
  rw [done]
  have no : ¬ (((1 : Int) != 0) && decide (s.i < s.n)) = true := by rw [decide_eq_false none]; decide
  exact congrArg close (if_neg no)

/-- There is no room left. -/
theorem finish_full (fuel : Nat) {s : State} (place : ¬ s.out.place ≤ s.last.place) : finish fuel s = close { s with done := 0 } := by
  have done : (((decide (((s.n + (2 ^ 32 - s.i)) % 2 ^ 32) < 4)) && (decide (s.out.place ≤ s.last.place))).toNat : Int) = 0 := by rw [decide_eq_false place, Bool.and_false]; rfl
  unfold finish
  rw [done]
  have no : ¬ (((0 : Int) != 0) && decide (s.i < s.n)) = true := by
    rw [show ((0 : Int) != 0) = false from rfl, Bool.false_and]; decide
  exact congrArg close (if_neg no)

/-- What none of the steps changes -/
structure Same (s t : State) : Prop where
  table : t.table = s.table
  items : t.items = s.items
  n : t.n = s.n
  last : t.last = s.last
  i : t.i = s.i
  done : t.done = s.done

theorem Same.trans {s t u : State} (h : Same s t) (g : Same t u) : Same s u :=
  ⟨g.table.trans h.table, g.items.trans h.items, g.n.trans h.n, g.last.trans h.last, g.i.trans h.i, g.done.trans h.done⟩

theorem same_place {u : Nat} (h : u ≤ 64) : Int.bmod (((u >>> 3) : Nat) : Int) (2 ^ 64) = ((u >>> 3 : Nat) : Int) :=
  (by decide : ∀ j < 9, Int.bmod ((j : Nat) : Int) (2 ^ 64) = ((j : Nat) : Int)) _ (by rw [Nat.shiftRight_eq_div_pow]; omega)

section
variable {start : Pointer} {before : Memory} {m k : Nat} {old v : Nat → Bool} {c : Nat → Nat} {x : Nat → Nat → Bool}

theorem one_adds {s : State} {e : Nat} (fuel : Nat) (h : Items start before m old c x k s.memory s.out s.bits s.used v) (low : s.used ≤ 7) (entry : Entry e (c k) (x k)) :
    (∃ v', Items start before m old c x (k + 1) (one fuel s e).memory (one fuel s e).out (one fuel s e).bits (one fuel s e).used v') ∧ (one fuel s e).used ≤ 7 ∧ Same s (one fuel s e) ∧
      Ready (one fuel s e).memory (one fuel s e).out (one fuel s e).bits (one fuel s e).used := by
  have few := entry.few
  obtain ⟨w, all⟩ : ∃ w, Items start before m old c x (k + 1) _ _ _ _ w := ⟨_, (h.more entry (by omega)).flush (by omega)⟩
  obtain ⟨_, _, _, _, _, waits⟩ := (h.more entry (by omega)).topped
  have last := ready (out := s.out) (memory := s.memory) waits.word (show s.used + c k ≤ 64 by omega)
  simp only [one, PutEight.run, down, entry.low, Nat.mod_eq_of_lt (show s.used + c k < 2 ^ 64 by omega), same_place (show s.used + c k ≤ 64 by omega)]
  exact ⟨⟨w, all⟩, seven _, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, last⟩

theorem together_adds {s : State} (fuel : Nat) (h : Items start before m old c x k s.memory s.out s.bits s.used v) (low : s.used ≤ 7) (h0 : Entry s.a_ (c k) (x k)) (h1 : Entry s.b_ (c (k + 1)) (x (k + 1)))
    (h2 : Entry s.c_ (c (k + 2)) (x (k + 2))) (h3 : Entry s.d_ (c (k + 3)) (x (k + 3))) (sum : s.sum_ = c k + c (k + 1) + c (k + 2) + c (k + 3)) (fits : s.sum_ ≤ 51) :
    (∃ v', Items start before m old c x (k + 4) (together fuel s).memory (together fuel s).out (together fuel s).bits (together fuel s).used v') ∧ (together fuel s).used ≤ 7 ∧ Same s (together fuel s) ∧
      Ready (together fuel s).memory (together fuel s).out (together fuel s).bits (together fuel s).used := by
  have f : s.used + c k + c (k + 1) + c (k + 1 + 1) + c (k + 1 + 1 + 1) ≤ 58 := by
    show s.used + c k + c (k + 1) + c (k + 2) + c (k + 3) ≤ 58
    omega
  have a1 := h.more h0 (by omega)
  have a2 := a1.more h1 (by omega)
  have a3 := a2.more h2 (by omega)
  obtain ⟨w, all⟩ : ∃ w, Items start before m old c x (k + 4) _ _ _ _ w := ⟨_, (a3.more h3 (by omega)).flush (by omega)⟩
  obtain ⟨_, _, _, _, _, waits⟩ := (a3.more h3 (by omega)).topped
  have last := ready (out := s.out) (memory := s.memory) waits.word (show s.used + c k + c (k + 1) + c (k + 2) + c (k + 3) ≤ 64 by omega)
  have total : (s.used + s.sum_) % 2 ^ 64 = s.used + c k + c (k + 1) + c (k + 2) + c (k + 3) := by omega
  simp only [together, PutEight.run, down, h0.low, h1.low, h2.low, h3.low, total, same_place (show s.used + c k + c (k + 1) + c (k + 2) + c (k + 3) ≤ 64 by omega)]
  exact ⟨⟨w, all⟩, seven _, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, last⟩

theorem apart_adds {s : State} (fuel : Nat) (h : Items start before m old c x k s.memory s.out s.bits s.used v) (low : s.used ≤ 7) (h0 : Entry s.a_ (c k) (x k)) (h1 : Entry s.b_ (c (k + 1)) (x (k + 1)))
    (h2 : Entry s.c_ (c (k + 2)) (x (k + 2))) (h3 : Entry s.d_ (c (k + 3)) (x (k + 3))) :
    (∃ v', Items start before m old c x (k + 4) (apart fuel s).memory (apart fuel s).out (apart fuel s).bits (apart fuel s).used v') ∧ (apart fuel s).used ≤ 7 ∧ Same s (apart fuel s) ∧
      Ready (apart fuel s).memory (apart fuel s).out (apart fuel s).bits (apart fuel s).used := by
  unfold apart
  obtain ⟨⟨v1, i1⟩, l1, s1, -⟩ := one_adds fuel h low h0
  generalize one fuel s s.a_ = t1 at i1 l1 s1 ⊢
  obtain ⟨⟨v2, i2⟩, l2, s2, -⟩ := one_adds fuel i1 l1 h1
  generalize one fuel t1 s.b_ = t2 at i2 l2 s2 ⊢
  obtain ⟨⟨v3, i3⟩, l3, s3, -⟩ := one_adds fuel i2 l2 h2
  generalize one fuel t2 s.c_ = t3 at i3 l3 s3 ⊢
  obtain ⟨⟨v4, i4⟩, l4, s4, r4⟩ := one_adds fuel i3 l3 h3
  exact ⟨⟨v4, i4⟩, l4, ((s1.trans s2).trans s3).trans s4, r4⟩

/-- **`FOUR` writes four entries, together or one by one.** -/
theorem four_adds {s : State} (fuel : Nat) (h : Items start before m old c x k s.memory s.out s.bits s.used v) (low : s.used ≤ 7)
    (h0 : Entry (atOffset s.table ((s.k_ &&& 65535) % 2 ^ 32)) (c k) (x k)) (h1 : Entry (atOffset s.table (((s.k_ >>> 16) &&& 65535) % 2 ^ 32)) (c (k + 1)) (x (k + 1)))
    (h2 : Entry (atOffset s.table (((s.k_ >>> 32) &&& 65535) % 2 ^ 32)) (c (k + 2)) (x (k + 2))) (h3 : Entry (atOffset s.table ((s.k_ >>> 48) % 2 ^ 32)) (c (k + 3)) (x (k + 3))) :
    (∃ v', Items start before m old c x (k + 4) (four fuel s).memory (four fuel s).out (four fuel s).bits (four fuel s).used v') ∧ (four fuel s).used ≤ 7 ∧ Same s (four fuel s) ∧
      Ready (four fuel s).memory (four fuel s).out (four fuel s).bits (four fuel s).used := by
  have sum : (entered s).sum_ = c k + c (k + 1) + c (k + 2) + c (k + 3) := lengths_sum h0 h1 h2 h3
  have same : Same s (entered s) := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  replace h : Items start before m old c x k (entered s).memory (entered s).out (entered s).bits (entered s).used v := h
  replace low : (entered s).used ≤ 7 := low
  replace h0 : Entry (entered s).a_ (c k) (x k) := h0
  replace h1 : Entry (entered s).b_ (c (k + 1)) (x (k + 1)) := h1
  replace h2 : Entry (entered s).c_ (c (k + 2)) (x (k + 2)) := h2
  replace h3 : Entry (entered s).d_ (c (k + 3)) (x (k + 3)) := h3
  rw [apart_is]
  generalize entered s = t at *
  by_cases fits : t.sum_ ≤ 51
  · rw [if_pos (by rw [decide_eq_true fits]; rfl)]
    obtain ⟨some, low', same', ready'⟩ := together_adds fuel h low h0 h1 h2 h3 sum fits
    exact ⟨some, low', same.trans same', ready'⟩
  · rw [if_neg (by rw [decide_eq_false fits]; decide)]
    obtain ⟨some, low', same', ready'⟩ := apart_adds fuel h low h0 h1 h2 h3
    exact ⟨some, low', same.trans same', ready'⟩
end

/-- The parts of a number that has four items -/
theorem parts_is (g : Nat → Nat) : partsOf 16 4 g = g 0 % 2 ^ 16 + 2 ^ 16 * (g 1 % 2 ^ 16 + 2 ^ 16 * (g 2 % 2 ^ 16 + 2 ^ 16 * (g 3 % 2 ^ 16 + 2 ^ 16 * 0))) := rfl

theorem mask16 (y : Nat) : y &&& 65535 = y % 65536 := Nat.and_two_pow_sub_one_eq_mod y 16

theorem parts (g : Nat → Nat) : (partsOf 16 4 g &&& 65535) % 2 ^ 32 = g 0 % 2 ^ 16 ∧ ((partsOf 16 4 g >>> 16) &&& 65535) % 2 ^ 32 = g 1 % 2 ^ 16 ∧
    ((partsOf 16 4 g >>> 32) &&& 65535) % 2 ^ 32 = g 2 % 2 ^ 16 ∧ (partsOf 16 4 g >>> 48) % 2 ^ 32 = g 3 % 2 ^ 16 := by
  rw [parts_is]
  have a := Nat.mod_lt (g 0) (show 0 < 2 ^ 16 by decide); have b := Nat.mod_lt (g 1) (show 0 < 2 ^ 16 by decide)
  have c := Nat.mod_lt (g 2) (show 0 < 2 ^ 16 by decide); have d := Nat.mod_lt (g 3) (show 0 < 2 ^ 16 by decide)
  generalize g 0 % 2 ^ 16 = A at *; generalize g 1 % 2 ^ 16 = B at *; generalize g 2 % 2 ^ 16 = C at *; generalize g 3 % 2 ^ 16 = D at *
  simp only [mask16, Nat.shiftRight_eq_div_pow]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem low_or {a b i : Nat} (h : a < 2 ^ i) : a ||| b <<< i = b * 2 ^ i + a := by
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt h, Nat.shiftLeft_eq]

/-- With one to three items that are left, the others are the item without bits. -/
theorem filled_parts (g : Nat → Nat) {r : Nat} (some : 1 ≤ r) (few : r < 4) :
    (filled (partsOf 16 4 g) (someOf r) &&& 65535) % 2 ^ 32 = g 0 % 2 ^ 16 ∧ ((filled (partsOf 16 4 g) (someOf r) >>> 16) &&& 65535) % 2 ^ 32 = (if 1 < r then g 1 % 2 ^ 16 else 16904) ∧
      ((filled (partsOf 16 4 g) (someOf r) >>> 32) &&& 65535) % 2 ^ 32 = (if 2 < r then g 2 % 2 ^ 16 else 16904) ∧ (filled (partsOf 16 4 g) (someOf r) >>> 48) % 2 ^ 32 = 16904 := by
  have is : filled (partsOf 16 4 g) (someOf r) = (4758125609551938056 / 2 ^ (16 * r)) * 2 ^ (16 * r) + partsOf 16 4 g % 2 ^ (16 * r) := by
    rw [← low_or (Nat.mod_lt _ (Nat.two_pow_pos _)), ← Nat.and_two_pow_sub_one_eq_mod]
    unfold filled
    rcases (by omega : r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl
    · rw [show someOf 1 = 2 ^ (16 * 1) - 1 from by decide]; congr 1
    · rw [show someOf 2 = 2 ^ (16 * 2) - 1 from by decide]; congr 1
    · rw [show someOf 3 = 2 ^ (16 * 3) - 1 from by decide]; congr 1
  rw [is, parts_is]
  have a := Nat.mod_lt (g 0) (show 0 < 2 ^ 16 by decide); have b := Nat.mod_lt (g 1) (show 0 < 2 ^ 16 by decide)
  have c := Nat.mod_lt (g 2) (show 0 < 2 ^ 16 by decide); have d := Nat.mod_lt (g 3) (show 0 < 2 ^ 16 by decide)
  generalize g 0 % 2 ^ 16 = A at *; generalize g 1 % 2 ^ 16 = B at *; generalize g 2 % 2 ^ 16 = C at *; generalize g 3 % 2 ^ 16 = D at *
  simp only [mask16, Nat.shiftRight_eq_div_pow]
  rcases (by omega : r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl
  · rw [if_neg (by decide), if_neg (by decide)]; simp only [Nat.reduceMul, Nat.reducePow, Nat.reduceDiv]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  · rw [if_pos (by decide), if_neg (by decide)]; simp only [Nat.reduceMul, Nat.reducePow, Nat.reduceDiv]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  · rw [if_pos (by decide), if_pos (by decide)]; simp only [Nat.reduceMul, Nat.reducePow, Nat.reduceDiv]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- The output is never behind the last place if there is room for all bits. -/
theorem inside {start out : Pointer} {before memory : Memory} {m k n bits used K : Nat} {old v : Nat → Bool} {c : Nat → Nat} {x : Nat → Nat → Bool} {first : Int} {u room : Nat}
    (h : Items start before m old c x k memory out bits used v) (few : k ≤ n) (begin : first = start.place + (K : Int)) (number : m = 8 * K + u) (enough : u + sumTo c n ≤ 8 * room) :
    out.place ≤ first + (room : Int) := by
  obtain ⟨j, -, place, total, -⟩ := h.topped
  have : sumTo c k ≤ sumTo c n := sumTo_small few
  omega

/-- **write_items() writes the bits of all items, one behind the other, or returns 0.** It never does the second if there is room for them.
Item i has an entry with c i bits, and these are x i. -/
theorem written {a : State} {start : Pointer} {m fuel : Nat} {old : Nat → Bool} {c : Nat → Nat} {x : Nat → Nat → Bool}
    (h : Topped start a.memory a.to.out a.to.bits a.to.used m old) (low : a.to.used ≤ 7) (small : ∀ i < a.n, a.items i < 2 ^ 16) (entries : ∀ i < a.n, Entry (atOffset a.table (a.items i)) (c i) (x i))
    (behind : ∀ i, a.n ≤ i → c i = 0) (nothing : Entry (atOffset a.table 16904) 0 fun _ => false) (room : 40 ≤ a.room ∧ a.room < 2 ^ 32)
    (count : a.n + 4 < 2 ^ 32) (steps : a.n ≤ fuel) :
    ((run fuel a).result = 0 ∧ 8 * (a.room - 40) < a.to.used + sumTo c a.n) ∨
    ((run fuel a).result = 1 ∧ (run fuel a).to.used ≤ 7 ∧ (0 < a.n → Ready (run fuel a).memory (run fuel a).to.out (run fuel a).to.bits (run fuel a).to.used) ∧
      (run fuel a).to.out.place + 8 ≤ a.to.out.place + (a.room : Int) ∧ ∃ v, Items start a.memory m old c x a.n (run fuel a).memory (run fuel a).to.out (run fuel a).to.bits (run fuel a).to.used v) := by
  obtain ⟨K, -, first, number, -⟩ := id h
  have room' : (a.room + (2 ^ 32 - 40)) % 2 ^ 32 = a.room - 40 := by omega
  -- The entry of any item, also behind the last one
  have empty : ∀ i, a.n ≤ i → Entry (atOffset a.table 16904) (c i) (x i) := fun i hi => by rw [behind i hi]; exact nothing.empty
  have all := loop_keeps (more := more1) (step := step1 fuel)
    (fun s => s.table = a.table ∧ s.items = a.items ∧ s.n = a.n ∧ s.last = (begun a).last ∧ s.i ≤ a.n ∧ s.used ≤ 7 ∧ (s.i = 0 ∨ Ready s.memory s.out s.bits s.used) ∧ ∃ v, Items start a.memory m old c x s.i s.memory s.out s.bits s.used v)
    (fun s => a.n - s.i) (by
    rintro s ⟨t, i, n, l, less, used, -, v, now⟩ more
    simp only [more1, Bool.and_eq_true, decide_eq_true_eq, n] at more
    have fits : s.i + 4 ≤ a.n := by have := more.1; omega
    obtain ⟨p0, p1, p2, p3⟩ := parts fun j => s.items (s.i + j)
    have at' : ∀ j < 4, Entry (atOffset s.table (s.items (s.i + j) % 2 ^ 16)) (c (s.i + j)) (x (s.i + j)) := fun j hj => by
      rw [t, i, Nat.mod_eq_of_lt (small _ (by omega))]; exact entries _ (by omega)
    obtain ⟨⟨v', later⟩, used', same, ready'⟩ := four_adds (s := { s with k := next s, k_ := next s }) fuel now used (by show Entry (atOffset s.table ((next s &&& 65535) % 2 ^ 32)) _ _; unfold next; rw [p0]; exact at' 0 (by omega))
      (by show Entry (atOffset s.table (((next s >>> 16) &&& 65535) % 2 ^ 32)) _ _; unfold next; rw [p1]; exact at' 1 (by omega))
      (by show Entry (atOffset s.table (((next s >>> 32) &&& 65535) % 2 ^ 32)) _ _; unfold next; rw [p2]; exact at' 2 (by omega))
      (by show Entry (atOffset s.table ((next s >>> 48) % 2 ^ 32)) _ _; unfold next; rw [p3]; exact at' 3 (by omega))
    rw [step1_is]
    generalize four fuel { s with k := next s, k_ := next s } = f at later used' same ready' ⊢
    have fi : f.i = s.i := same.i
    have four' : (f.i + 4) % 2 ^ 32 = s.i + 4 := by omega
    simp only [four']
    exact ⟨⟨same.table.trans t, same.items.trans i, same.n.trans n, same.last.trans l, fits, used', Or.inr ready', v', later⟩, by omega⟩)
    fuel (begun a) ⟨rfl, rfl, rfl, rfl, Nat.zero_le _, low, Or.inl rfl, old, by exact h, fun _ _ => rfl, fun i hi => absurd hi (Nat.not_lt_zero _), fun _ _ _ => rfl⟩ (Nat.le_trans (Nat.sub_le _ _) steps)
  rw [run_is]
  generalize loop fuel more1 (step1 fuel) (begun a) = s at all ⊢
  obtain ⟨⟨t, i, n, l, less, used, ready', v, now⟩, stop⟩ := all
  by_cases place : s.out.place ≤ s.last.place
  case neg =>
    rw [finish_full fuel place]
    refine Or.inl ⟨rfl, Nat.lt_of_not_le fun enough => place ?_⟩
    rw [l]; show s.out.place ≤ a.to.out.place + _
    rw [room']; exact inside now less first number enough
  refine Or.inr ?_
  have lastPlace : s.last.place = a.to.out.place + ((a.room - 40 : Nat) : Int) := by
    rw [l]; show a.to.out.place + _ = _; rw [room']
  have left : (s.n + (2 ^ 32 - s.i)) % 2 ^ 32 = a.n - s.i := by rw [n]; omega
  have few : a.n - s.i < 4 := by
    simp only [more1, place, decide_true, Bool.and_true, decide_eq_false_iff_not, n] at stop
    omega
  by_cases some : s.i < a.n
  · rw [finish_some fuel left few place (by rw [n]; exact some)]
    obtain ⟨p0, p1, p2, p3⟩ := filled_parts (fun j => s.items (s.i + j)) (r := a.n - s.i) (by omega) few
    have at' : ∀ j, s.i + j < a.n → Entry (atOffset s.table (s.items (s.i + j) % 2 ^ 16)) (c (s.i + j)) (x (s.i + j)) := fun j hj => by
      rw [t, i, Nat.mod_eq_of_lt (small _ hj)]; exact entries _ hj
    have none : ∀ j, a.n ≤ s.i + j → Entry (atOffset s.table 16904) (c (s.i + j)) (x (s.i + j)) := fun j hj => by rw [t]; exact empty _ hj
    have both : ∀ j, Entry (atOffset s.table (if j < a.n - s.i then s.items (s.i + j) % 2 ^ 16 else 16904)) (c (s.i + j)) (x (s.i + j)) := fun j => by
      by_cases q : j < a.n - s.i
      · rw [if_pos q]; exact at' j (by omega)
      · rw [if_neg q]; exact none j (by omega)
    have done := four_adds (s := { s with done := 1, some := someOf (a.n - s.i), nothing := 4758125609551938056, k := next s, k_ := filled (next s) (someOf (a.n - s.i)) }) fuel now used
      (by show Entry (atOffset s.table ((filled (next s) (someOf (a.n - s.i)) &&& 65535) % 2 ^ 32)) _ _; unfold next; rw [p0]; exact at' 0 (by omega))
      (by show Entry (atOffset s.table (((filled (next s) (someOf (a.n - s.i)) >>> 16) &&& 65535) % 2 ^ 32)) _ _; unfold next; rw [p1]; exact both 1)
      (by show Entry (atOffset s.table (((filled (next s) (someOf (a.n - s.i)) >>> 32) &&& 65535) % 2 ^ 32)) _ _; unfold next; rw [p2]; exact both 2)
      (by show Entry (atOffset s.table ((filled (next s) (someOf (a.n - s.i)) >>> 48) % 2 ^ 32)) _ _; unfold next; rw [p3]; exact none 3 (by omega))
    obtain ⟨⟨v', later⟩, used', same, last⟩ := done
    have end' : (four fuel { s with done := 1, some := someOf (a.n - s.i), nothing := 4758125609551938056, k := next s, k_ := filled (next s) (someOf (a.n - s.i)) }).out.place + 8 ≤ a.to.out.place + (a.room : Int) := by
      obtain ⟨k1, -, p1, n1, -⟩ := now.topped
      obtain ⟨k2, -, p2, n2, -⟩ := later.topped
      have sum : sumTo c (s.i + 4) = sumTo c s.i + c (s.i + 0) + c (s.i + 1) + c (s.i + 2) + c (s.i + 3) := rfl
      have f0 := (both 0).few; have f1 := (both 1).few; have f2 := (both 2).few; have f3 := (both 3).few
      omega
    exact ⟨same.done, used', fun _ => last, end', v', later.less (by omega) behind⟩
  · rw [finish_none fuel (by rw [left]; exact few) place (by rw [n]; exact some)]
    have : s.i = a.n := by omega
    rw [this] at now
    exact ⟨rfl, used, fun some' => ready'.resolve_left (by omega), by show s.out.place + 8 ≤ _; omega, v, now⟩

end Kotsubu.Spec.Writer.Followed.WriteItems
